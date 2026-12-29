/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CentersPreparation

/-! # Section 10 of [Jas26b]: changing centers

Text: [Jas26b, Section 10], pp. 45-51. Bounds for the length `l(d)` of pairs (Definition 9.1) are
passed from the center of a component to the center of
an attached satellite component (Lemma 10.1), and along a whole chain with one constant
(Proposition 10.7).

| paper | Lean |
|---|---|
| Lemma 10.1 (a), (b), (c) | `L101a`, `L101b`, `L101c`, `Lemma_10_1`, `lemma_10_1` |
| Section 10.2, the ray along `c(s)` | `rays_follow` |
| Lemma 10.2 (a) | `lemma_10_2_a` (with `Gs_neg`) |
| Lemma 10.2 (b) | `RootModel` (existence of `Φ₀`), `lemma_10_2_b` (limit `Φ_s → Φ₀`) |
| Lemma 10.3 | `exists_vstar`, `Root.local_paths`, `lands_bd`, `L103_of`, `Follow` |
| Lemma 10.4 (a) | `lemma_10_4_a_neg`, `lemma_10_4_a_pos` |
| Lemma 10.4 (b) | `Pre.side`, `Follow.pre_neg`, `Follow.pre_pos`, `Follow.sides` |
| Lemma 10.5 (a), (b) | `lemma_10_5_a`, `lemma_10_5_b` |
| Lemma 10.6 | `lemma_10_6` |
| Section 10.5 | `pass` |
| Proposition 10.7 | `prop_10_7`; all together `section_10'` |

**Hypotheses.** ACCEPTED: `QSmall` (quasisymmetry), `MotionExt` (Słodkowski; Bers-Royden),
`QcDisk` (Mori), `HempelBound`, `CuspUniformization`,
`GaussBonnet`, `Ext` (Böttcher coordinate at `∞`), `HasCharts`, `CenterCoord` (coordinates of the
attracting and superattracting basins), `RaysLand`, the field
`RootRays.cycles`, the field `RootModel.hp`. NEW: `PropNineFiveB` (Proposition 9.5(b)); in
`RootFacts`: `RootRays.rays` ("the rays that land on the parabolic
cycle are fixed by `f^n`", Section 10.2), `RootModel.phases` and `RootModel.conj` (first half of
Lemma 10.2(b), the parabolic Blaschke model).

**The induction of Proposition 10.7.** `D` and `p₀` are chosen before the component, its period
and the depth: `D = (2 max(1, C₁₄))⁴` depends only on the
constant of Proposition 9.5. The loss of Lemma 10.1 is removed at every step before the next one
is taken, so nothing accumulates along the chain. -/

@[expose] public section

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

section
variable {Y : ℂ → ℂ → ℂ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ} {ϑ : ℝ}
    {x : ℝ → ℂ} {Φ₀ : ℂ → ℂ} {vs : ℝ} {ap a : ℂ → ℂ}

/-- the side `s > 0` -/
theorem Follow.pre_pos (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) (hY : Ext Y) (h11 : ψ 1 = ψp ξ)
    (hB : Charts ψ (k * nm) a B) (hn0 : 0 < k * nm) :
    ∃ u : ℝ → ℂ, ∀ d, Pre Y (fun q => ψ (rs q)) (k * nm) ϑ d s1 1 (fun q => B (rs q) 0)
        Φ₀ (fun q => (((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ))
      (fun _ => 1) u x := by
  have hq0 := s1_pos
  have hq1' := s1_lt
  have hlt : ∀ {q}, q ∈ Ioc 0 s1 → q < 1 := fun hq => hq.2.trans_lt hq1'
  have hn : ∀ {q}, q ∈ Ioc 0 s1 → ‖(rs q : ℂ)‖ = rs q := fun hq => by
    rw [norm_real, Real.norm_of_nonneg (rs_mem hq.1 (hlt hq)).1.le]
  have hμ0 : ∀ {q}, q ∈ Ioc 0 s1 → 0 < ‖(rs q : ℂ)‖ := fun hq => by rw [hn hq]; exact (rs_mem hq.1
      (hlt hq)).1
  have hμ1 : ∀ {q}, q ∈ Ioc 0 s1 → ‖(rs q : ℂ)‖ < 1 := fun hq => by rw [hn hq]; exact (rs_mem hq.1
      (hlt hq)).2
  have hmem : ∀ {q}, q ∈ Icc 0 s1 → q ∈ Icc (-1 : ℝ) 1 := fun hq => ⟨by linarith [hq.1],
      by linarith [hq.2]⟩
  have h0K : ∀ q ∈ Icc 0 s1, (0 : ℂ) ∈ intK (ψ (rs q)) := fun q hq => by
    rcases hq.1.eq_or_lt with rfl | h
    · have := root_intK F; rw [cc_pos h11 le_rfl] at this; exact this
    · exact zero_intK hB hn0 (hμ0 ⟨h, hq.2⟩) (hμ1 ⟨h, hq.2⟩) h (hlt ⟨h, hq.2⟩) (hn ⟨h, hq.2⟩)
  have hcoord : ∀ q, ∃ u : ℂ, q ∈ Ioc 0 s1 → ‖u‖ = 1 ∧ x q = B (rs q) 0 u := fun q => by
    by_cases hq : q ∈ Ioc 0 s1
    · have h1 := F.bdry q (hmem ⟨hq.1.le, hq.2⟩)
      rw [cc_pos h11 hq.1.le] at h1
      obtain ⟨u, h2⟩ := bdry_coord (hB.chart _ (hμ0 hq) (hμ1 hq) 0 hn0) (hB.img _ (hμ0 hq)
          (hμ1 hq) 0 hn0) h1
      exact ⟨u, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose u hu using hcoord
  have h104 := fun q (hq : q ∈ Ioc 0 s1) => lemma_10_4_a_pos hq.1 hq.2
  have hunit : ∀ {q}, q ∈ Ioc 0 s1 → (rs q : ℂ) / ‖(rs q : ℂ)‖ = 1 := fun hq => by
    rw [hn hq]; exact div_self (by exact_mod_cast (rs_mem hq.1 (hlt hq)).1.ne')
  have hb01 : ∀ {q}, q ∈ Ioc 0 s1 → ‖(b0 q : ℂ)‖ < 1 := fun hq => by
    have := b0_mem hq.1 (hlt hq)
    rw [norm_real, Real.norm_of_nonneg this.1.le]; linarith [hq.1]
  have hw : ∀ q ∈ Icc 0 s1, 1 / 5 ≤ (1 - q ^ 2) / (3 + q ^ 2) ∧ (1 - q ^ 2) / (3 + q ^ 2)
      ≤ 1 / 3 := fun q hq => by
    rcases hq.1.eq_or_lt with rfl | h
    · norm_num
    · exact (h104 q ⟨h, hq.2⟩).2
  refine ⟨u, fun d =>
    { q₁_pos := hq0
      q₁_lt := hq1'
      M_pos := one_pos
      chart := fun q hq => hB.chart _ (hμ0 hq) (hμ1 hq) 0 hn0
      Ψ_cont := ?_
      ray_cont := ?_
      u_norm := fun q hq => (hu q hq).1
      xu := fun q hq => (hu q hq).2
      w_cont := (continuous_ofReal.comp ((by fun_prop : Continuous fun q : ℝ => 1 - q ^ 2).div (by
          fun_prop) fun q => by positivity)).continuousOn
      w_re := fun q hq => by rw [ofReal_re]; linarith [(hw q hq).1]
      w_le := fun q hq => by rw [norm_real, Real.norm_of_nonneg (by
        linarith [(hw q hq).1])]; linarith [(hw q hq).2]
      start := fun q hq => ?_
      start0 := ?_
      e_cont := continuousOn_const
      e_norm := fun q hq => norm_one
      e_M := fun q hq => by rw [sub_self, norm_zero, one_mul]; exact hq.1.le
      e_le := fun q hq => by rw [sub_self, norm_zero]; norm_num
      e_ne := fun q hq he => ?_
      marks := fun q hq b hb hE => ?_
      ray_avoid := fun q hq t _ hE => ?_
      avoid0 := ?_
      Φ₀_cont := F.Φ_diff.continuousOn
      lim := ?_ }⟩
  · refine ContinuousOn.comp (g := fun p : ℂ × ℂ => B p.1 0 p.2) (f := fun p : ℝ × ℂ => ((rs p.1 :
      ℂ), p.2)) hB.cont ?_ fun p hp =>
      ⟨⟨hμ0 hp.1, hμ1 hp.1⟩, hp.2⟩
    exact (((continuous_ofReal.comp continuous_rs).comp continuous_fst).prodMk
        continuous_snd).continuousOn
  · have h1 := (F.cont d).mono (show Icc 0 s1 ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 ×ˢ Icc 0 1 from fun p
      hp => ⟨hmem hp.1, hp.2⟩)
    refine h1.congr fun p hp => ?_
    simp only
    rw [cc_pos h11 (show 0 ≤ p.1 from hp.1.1)]
  · -- the point `z_n`
    rw [← (h104 q hq).1]
    have h1 : ‖Qr (rs q) (b0 q)‖ < 1 := norm_Qr_lt (rs_mem hq.1 (hlt hq)).1.le (rs_mem hq.1 (hlt
        hq)).2 (hb01 hq)
    rw [chi_chi hq.1 (hlt hq).le h1.le]
    have h2 := ret hB hn0 (hμ0 hq) (hμ1 hq) (hb01 hq).le (by rw [hunit hq, hn hq, one_mul]; exact
      h1.le)
    rw [hunit hq, hn hq, one_mul, hB.crit _ q hq.1 (hlt hq) (hn hq)] at h2
    exact h2.symm
  · have := root_start F
    rw [cc_pos h11 le_rfl] at this
    convert this using 2
    norm_num
  · -- the cut
    obtain ⟨hu1, hux⟩ := hu q hq
    have h1 : u q = -1 := by
      have h2 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.1.ne'
      rw [← chi_chi hq.1 (hlt hq).le hu1.le, he, chi]; field_simp; ring
    have h2 : Qr (rs q) (-1) = -1 := by
      have : (1 : ℂ) + rs q ≠ 0 := by
        have := (rs_mem hq.1 (hlt hq)).1
        exact_mod_cast (show (1 : ℝ) + rs q ≠ 0 by positivity)
      rw [Qr, show (1 : ℂ) - rs q * -1 = 1 + rs q by ring, div_eq_iff this]; ring
    have h3 := ret hB hn0 (hμ0 hq) (hμ1 hq) (b := -1) (by simp) (by rw [hunit hq, hn hq, h2]; simp)
    rw [hunit hq, hn hq, h2, one_mul] at h3
    have h4 := (F.per q (hmem ⟨hq.1.le, hq.2⟩)).1
    rw [cc_pos h11 hq.1.le, hux, h1] at h4
    exact h4 h3
  · -- the marks
    have h1 := (marks_neg (ξ := 1) hB norm_one hq.1 (hlt hq) hn0 (k := 1)).2 b hb
    rw [mul_one, one_mul] at h1
    by_contra hcon
    refine h1 (fun hP => hcon ?_) hE
    obtain ⟨j, hj, rfl⟩ := hP
    obtain rfl : j = 0 := by omega
    exact ⟨bs_lt norm_one hq.1 (hlt hq) 0, Or.inl (chi_b0 hq.1)⟩
  · have h1 := F.bdry q (hmem hq)
    rw [cc_pos h11 hq.1] at h1
    exact ray_notMem_intK hY (interior_subset (h0K q hq)) h1 t (Es_intK (h0K q hq) _ hE)
  · intro v hv hI
    have := root_avoid F v hv hI
    rw [cc_pos h11 le_rfl] at this
    exact this
  · have ht : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (show (0 : ℝ) < q from hq).ne'
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε v hv
    obtain ⟨t, h1, h2⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 F.Φ_lim ε hε v hv
    refine ⟨t, h1, ?_⟩
    filter_upwards [ht.eventually h2, self_mem_nhdsWithin] with q h3 h4 y hy
    have h5 : (0 : ℝ) < q := h4
    have := h3 y hy
    rwa [Phs, Chs, ite_eq_right (not_lt.2 h5.le), abs_of_pos h5] at this

/-- **Lemma 10.4(b)**: the two sides, with the same path at the root -/
theorem Follow.sides (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) {cm cp : ℝ → ℂ} {n : ℕ}
    {ϑ' d q₁ q₂ M M' : ℝ} {w w' e e' u u' : ℝ → ℂ}
    (P : Pre Y cm n ϑ' d q₁ M (fun q => Bp (rs q * ξ) 0) Φ₀ w e u (fun q => x (-q)))
        (P' : Pre Y cp n ϑ' d q₂ M' (fun q => B (rs q) 0) Φ₀ w' e' u' x) :
    ∃ (δ δ' : ℝ) (ϖ ϖ' : ℝ → ℝ → ℂ), ϖ 0 = ϖ' 0 ∧
      Side Y cm n ϑ' d q₁ δ (fun q => Bp (rs q * ξ) 0) (Phq (fun q => Bp (rs q * ξ) 0) Φ₀)
          (fun q => log (w q)) (thq e u) ϖ u (fun q => x (-q)) ∧
      Side Y cp n ϑ' d q₂ δ' (fun q => B (rs q) 0) (Phq (fun q => B (rs q) 0) Φ₀)
          (fun q => log (w' q)) (thq e' u') ϖ' u' x := by
  obtain ⟨ε, hε, h1⟩ := P.side vs
  obtain ⟨ε', hε', h1'⟩ := P'.side vs
  obtain ⟨δ, ϖ, hδ, g1, g2, -, g4, g5⟩ := F.paths (min ε ε') (lt_min hε hε')
  have hm : ∀ q ∈ Ico 0 δ, q ∈ Ioo (-δ) δ := fun q hq => ⟨by linarith [hq.1], hq.2⟩
  have hm' : ∀ q ∈ Ico 0 δ, -q ∈ Ioo (-δ) δ := fun q hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have T : Tail (fun q => Bp (rs q * ξ) 0) Φ₀ (fun q => x (-q)) vs ε δ (fun q => ϖ (-q)) := by
    refine ⟨?_, fun q hq t ht => ((g2 _ (hm' q hq)).1 t ht).trans_le (min_le_left _ _),
        fun q hq => (g2 _ (hm' q hq)).2.1,
      fun q hq => (g2 _ (hm' q hq)).2.2, fun q hq => ?_, ?_⟩
    · exact g1.comp (f := fun p : ℝ × ℝ => (-p.1, p.2)) (by fun_prop) fun p hp => ⟨hm' _ hp.1, hp.2⟩
    · have := g4 (-q) (hm' q ⟨hq.1.le, hq.2⟩) (neg_neg_of_pos hq.1).ne
      rwa [Phs, Chs, ite_eq_left (neg_neg_of_pos hq.1), rs_neg, abs_neg, abs_of_pos hq.1] at this
    · have h3 := g5.comp (f := fun p : ℝ × ℝ => (-p.1, p.2)) (s := Ico 0 δ ×ˢ Icc 0 1)
        (by fun_prop) fun p hp => ⟨hm' _ hp.1, hp.2⟩
      refine h3.congr fun p hp => ?_
      simp only [Function.comp]
      by_cases h4 : p.2 < 1
      · rw [ite_eq_left h4, ite_eq_left h4]
        have h6 : 0 ≤ p.1 := hp.1.1
        rcases h6.eq_or_lt with h5 | h5
        · rw [← h5, neg_zero, ite_eq_left rfl, Phq, ite_eq_left le_rfl]
        · rw [ite_eq_right (neg_neg_of_pos h5).ne, Phq, ite_eq_right (not_le.2 h5), Phs, Chs,
            ite_eq_left (neg_neg_of_pos h5), rs_neg, abs_neg,
            abs_of_pos h5]
      · rw [ite_eq_right h4, ite_eq_right h4]
  have T' : Tail (fun q => B (rs q) 0) Φ₀ x vs ε' δ ϖ := by
    refine ⟨g1.mono fun p hp => ⟨hm _ hp.1, hp.2⟩, fun q hq t ht => ((g2 _ (hm q hq)).1 t
        ht).trans_le (min_le_right _ _),
      fun q hq => (g2 _ (hm q hq)).2.1, fun q hq => (g2 _ (hm q hq)).2.2, fun q hq => ?_, ?_⟩
    · have := g4 q (hm q ⟨hq.1.le, hq.2⟩) hq.1.ne'
      rwa [Phs, Chs, ite_eq_right (not_lt.2 hq.1.le), abs_of_pos hq.1] at this
    · have h3 := g5.mono (show Ico 0 δ ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo (-δ) δ ×ˢ Icc 0 1 from fun p hp =>
        ⟨hm _ hp.1, hp.2⟩)
      refine h3.congr fun p hp => ?_
      simp only
      by_cases h4 : p.2 < 1
      · rw [ite_eq_left h4, ite_eq_left h4]
        have h6 : 0 ≤ p.1 := hp.1.1
        rcases h6.eq_or_lt with h5 | h5
        · rw [← h5, ite_eq_left rfl, Phq, ite_eq_left le_rfl]
        · rw [ite_eq_right h5.ne', Phq, ite_eq_right (not_le.2 h5), Phs, Chs, ite_eq_right
            (not_lt.2 h5.le), abs_of_pos h5]
      · rw [ite_eq_right h4, ite_eq_right h4]
  obtain ⟨δ₁, S⟩ := h1 δ _ hδ T
  obtain ⟨δ₂, S'⟩ := h1' δ _ hδ T'
  exact ⟨δ₁, δ₂, _, _, by simp only [neg_zero], S, S'⟩
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

lemma b0_s1 : 1 / 4 ≤ b0 s1 ∧ b0 s1 ≤ 1 / 3 := by
  have h1 := s1_pos
  have h2 := s1_sq
  have h3 : 1 / 2 ≤ s1 := by nlinarith
  have h4 : s1 ≤ 3 / 5 := by nlinarith
  unfold b0
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- `log χ(z_n)` at `s₁` -/
lemma log_fifth : Complex.log (((1 - s1 ^ 2) / (3 + s1 ^ 2) : ℝ) : ℂ) = ((-Real.log 5 : ℝ) : ℂ) :=
    by
  rw [← ofReal_log (by rw [s1_sq]; norm_num), s1_sq, ← Real.log_inv]; norm_num

lemma exists_q {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ρ = rs q := by
  have h2 : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
  refine ⟨qr ρ, Real.sqrt_pos.2 h2, ?_, (rs_qr h0 h1.le).symm⟩
  rw [qr, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith

/-- **To the center of `H`** (Section 10.5): from the path `Γ_{s₁}` to the path of the pair at the
center. -/
theorem stage_E (hQ : QSmall) (hM : MotionExt) (hD : QcDisk) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ),
    Ext Y → ∀ (κ : ℝ) (ψ : ℂ → ℂ) (n : ℕ), 0 < κ →
    Comp κ ψ n → (∀ μ : ℂ, ‖μ‖ < 1 → Gr (ψ μ) 0 = 0) → (∀ μ : ℂ, ‖μ‖ < 1 → InjOn (fun i : ℕ => (f
        (ψ μ))^[i] 0) (Iio n)) → ∀ a B, Charts ψ n a B →
    ∀ B₁, Coord (ψ 0) n B₁ → ∀ (ϑ d θ : ℝ) (u u₁ : ℂ), ‖u‖ = 1 → ‖u₁‖ = 1 → Lands Y (ψ (rs s1))
        ϑ (B (rs s1) 0 u) → Lands Y (ψ 0) ϑ (B₁ 0 u₁) →
    exp (θ * Complex.I) = chi s1 u → |θ| ≤ 10 → ∀ ℓ : ℝ, 0 ≤ ℓ →
      Cls (Es (ψ (rs s1)) n)ᶜ (ed (Es (ψ (rs s1)) n))
        (gf Y (ψ (rs s1)) ϑ d (B (rs s1) 0) s1 (Complex.log (((1 - s1 ^ 2) / (3 + s1 ^ 2) : ℝ)
            : ℂ)) θ u) ℓ →
      Cls (Es (ψ 0) n)ᶜ (ed (Es (ψ 0) n)) (bf Y (ψ 0) ϑ d (B₁ 0) u₁) (C * (1 + ℓ)) := by
  obtain ⟨C, hC, h106⟩ := lemma_10_6 hQ hM hD
  refine ⟨C * 4000000, by linarith, ?_⟩
  intro Y hY κ ψ n hκ hcomp hG hinj a B hB B₁ hB₁ ϑ d θ u u₁ hu hu₁ hl hl₁ hθ hθ' ℓ hℓ hS
  have hn : 0 < n := hcomp.n_pos
  have : NeZero n := ⟨hn.ne'⟩
  have h0 := s1_pos
  have h1 := s1_lt
  have hs2 : 1 / 2 ≤ s1 := by nlinarith [s1_sq]
  obtain ⟨hr0, hr1⟩ := rs_mem h0 h1
  have hnr : ‖(rs s1 : ℂ)‖ = rs s1 := by rw [norm_real, Real.norm_of_nonneg hr0.le]
  have hμ0 : 0 < ‖(rs s1 : ℂ)‖ := by rw [hnr]; exact hr0
  have hμ1 : ‖(rs s1 : ℂ)‖ < 1 := by rw [hnr]; exact hr1
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := fun μ hμ =>
    (hcomp.analytic (by
      rw [mem_ball_zero_iff] at hμ
      linarith)).differentiableAt.differentiableWithinAt
  have hcr : B₁ 0 0 = 0 := hB₁.zero 0 hn
  -- the critical point lies in the interior of the filled Julia set
  have hK0 : ∀ μ : ℂ, ‖μ‖ < 1 → (0 : ℂ) ∈ intK (ψ μ) := fun μ hμ => by
    rcases eq_or_ne μ 0 with rfl | hne
    · have h2 : B₁ 0 0 ∈ basin (ψ 0) 0 := by
        rw [← hB₁.img 0 hn]
        exact mem_image_of_mem _ (mem_ball_self one_pos)
      rw [hcr] at h2
      exact connectedComponentIn_subset _ _ h2
    · obtain ⟨q, hq0, hq1, hq⟩ := exists_q (norm_pos_iff.2 hne) hμ
      exact zero_intK hB hn (norm_pos_iff.2 hne) hμ hq0 hq1 hq
  set c := ψ (rs s1) with hc
  have hcK := hK0 _ hμ1
  have hΨ := hB.chart _ hμ0 hμ1 0 hn
  have himg := hB.img _ hμ0 hμ1 0 hn
  have hcrit : B (rs s1) 0 (b0 s1) = 0 := hB.crit _ s1 h0 h1 hnr
  obtain ⟨hb1, hb2⟩ := b0_s1
  have hbn : ‖(b0 s1 : ℂ)‖ = b0 s1 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have hmarks : ∀ b ∈ closedBall (0 : ℂ) 1, b ∉ ({(b0 s1 : ℂ)} : Set ℂ) → B (rs s1)
      0 b ∉ Es c n := fun b hb hbP => by
    have h2 := (marks_neg (ξ := 1) hB norm_one h0 h1 hn (k := 1)).2 b hb
    rw [mul_one, one_mul] at h2
    refine h2 ?_
    rintro ⟨j, hj, rfl⟩
    obtain rfl : j = 0 := by omega
    exact hbP rfl
  have hEn : (Es c n).Nonempty := ⟨_, ⟨0, hn⟩, rfl⟩
  have hfr : B (rs s1) 0 u ∉ intK c := fun h => by
    have := mem_ball_of_intK hΨ himg (mem_closedBall_zero_iff.2 hu.le) h
    rw [mem_ball_zero_iff, hu] at this; exact lt_irrefl _ this
  have hG1 := hG _ hμ1
  have hrE : ∀ t, rpath hY hG1 hl d t ∉ Es c n := fun t he => by
    have h2 := Es_intK hcK n he
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Path.source] at h2; exact hfr h2
    · have ht' : 0 < t := lt_of_le_of_ne unitInterval.nonneg' ht.symm
      have h3 : Gr c (rpath hY hG1 hl d t) = 0 := interior_subset h2
      have h4 := Real.log_pos (one_lt_wd ϑ (d + (1 / (t : ℝ) - 1)))
      rw [rpath_ray hY hG1 hl d t ht', wt, hY.gr _ _ (one_lt_wd _ _) (by rw [hG1]; exact h4)] at h3
      linarith
  -- the two initial parts
  rw [log_fifth] at hS
  set L₀ : ℂ := ((-Real.log 5 : ℝ) : ℂ) with hL₀
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hl5' : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hLre : L₀.re ≤ 0 := by rw [hL₀, ofReal_re]; linarith
  have hLe : exp L₀ = ((1 / 5 : ℝ) : ℂ) := by rw [hL₀, ← ofReal_exp, Real.exp_neg,
      Real.exp_log (by norm_num), one_div]
  have hLn : ‖exp L₀‖ = 1 / 5 := by rw [hLe, norm_real, Real.norm_of_nonneg (by norm_num)]
  have hw : exp L₀ = chi s1 (chi s1 (exp L₀)) := (chi_chi h0 h1.le (by rw [hLn]; norm_num)).symm
  have hbq : chi s1 (exp L₀) = ((b0 s1 ^ 2 : ℝ) : ℂ) := by
    have h2 := (lemma_10_4_a_pos h0 le_rfl).1
    rw [Qr_b0 h0, s1_sq] at h2
    rw [hLe, show (1 / 5 : ℝ) = (1 - 1 / 3) / (3 + 1 / 3) by norm_num, ← h2]
    refine chi_chi h0 h1.le ?_
    rw [norm_real, Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (by linarith)
        (by linarith)
  have hbqn : ‖chi s1 (exp L₀)‖ ≤ 1 / 9 := by
    rw [hbq, norm_real, Real.norm_of_nonneg (by positivity)]
    calc b0 s1 ^ 2 ≤ (1 / 3) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have hΛ : (2 * ‖π * Complex.I - L₀‖ + 2 * |θ - π|) / s1 ≤ 80 := by
    have h2 := abs_le.1 hθ'
    have h3 : |θ - π| ≤ 14 := by rw [abs_le]; constructor <;> linarith
    have h4 : ‖π * Complex.I - L₀‖ ≤ 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hpi0.le, hL₀, norm_real,
          norm_neg, Real.norm_of_nonneg hl5.le]; linarith
    rw [div_le_iff₀ h0]; linarith
  have hκn : ∀ t : I, ‖kap s1 L₀ θ t‖ ≤ 1 := fun t => kap_norm h0 h1.le hLre t.property.1
  let κ₁ : Path (rd (1 / 2) u 0) u := ⟨⟨fun t => rd (1 / 2) u t, by unfold rd; fun_prop⟩, by simp,
      by simp [rd]⟩
  have hκ₁ : ∀ t : I, ‖κ₁ t‖ = 1 / 2 + (t : ℝ) / 2 := fun t => by
    change ‖rd (1 / 2) u t‖ = _
    have := t.property.1
    rw [rd, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; ring
  have key := swap hΨ hEn (P := {(b0 s1 : ℂ)}) hmarks κ₁ (kapP h0 h1.le hLre (by linarith : ‖chi
      s1 (exp L₀)‖ ≤ 1) hu.le hw hθ) (η := 1 / 10) (Λ := 80)
    (by norm_num) (by norm_num) (by norm_num) (fun t => mem_closedBall_zero_iff.2
        (by rw [hκ₁]; linarith [t.property.2]))
    (fun t => mem_closedBall_zero_iff.2 (hκn t))
    (by
      rintro t _ rfl
      have h2 := norm_sub_norm_le (κ₁ t) (b0 s1 : ℂ)
      rw [hκ₁, hbn] at h2; linarith [t.property.1])
    (by
      rintro t _ rfl
      change 1 / 10 ≤ ‖kap s1 L₀ θ t - _‖
      have := kap_far_zero h0 h1 hLre (δ := 1 / 5) hLn.ge (θ := θ) t.property.1
      linarith)
    (by
      have := hκ₁ 0; rw [κ₁.source] at this; rw [this]; norm_num)
    (by linarith)
    (fun s t => by
      change ‖rd (1 / 2) u s - rd (1 / 2) u t‖ ≤ _
      rw [rd, rd, ← sub_mul, norm_mul, hu, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        show 1 / 2 + (1 - 1 / 2) * (s : ℝ) - (1 / 2 + (1 - 1 / 2) * t) = 1 / 2 * ((s : ℝ) - t)
            by ring, abs_mul, abs_of_pos (by norm_num)]
      have := abs_nonneg ((s : ℝ) - t); linarith)
    (fun s t => (kap_sub h0 h1.le hLre s.property.1 t.property.1).trans (by gcongr))
    (R := rpath hY hG1 hl d) hrE hℓ (by
      refine (cls_iff (g := gf Y c ϑ d (B (rs s1) 0) s1 L₀ θ u) _ fun t => ?_).1 hS
      rw [Path.trans_apply, gf]; split_ifs <;> rfl)
  have key2 : Cls (Es c n)ᶜ (ed (Es c n)) (bf Y c ϑ d (B (rs s1) 0) u) (4000000 - 1 + ℓ) := by
    refine (cls_iff _ fun t => ?_).2 (key.mono (by norm_num))
    rw [Path.trans_apply, bf]; split_ifs <;> rfl
  -- the half-disk step
  have hEs : ∀ μ, pts (fun (i : Fin n) μ => (f (ψ μ))^[i] 0) μ = Es (ψ μ) n := fun μ => rfl
  have L2 : Lay Y (ψ (rs s1)) (pts (fun (i : Fin n) μ => (f (ψ μ))^[i] 0) (rs s1)) (wt ϑ d)
      (B (rs s1) 0) (b0 s1) u (ray Y c ϑ d) (rpath hY hG1 hl d) := by
    refine ⟨hΨ, himg, by rw [hbn]; exact hb2, by rw [hcrit]; exact ⟨0, rfl⟩, finite_range _,
        Es_intK hcK n, fun e he heb => ?_, hu,
      fun t ht => rpath_ray hY _ _ d t ht⟩
    rw [← himg] at heb
    obtain ⟨b, hb, rfl⟩ := heb
    by_contra hne
    exact hmarks b (ball_subset_closedBall hb) (fun h => hne (by rw [mem_singleton_iff.1 h])) he
  have hG0 := hG 0 (by simp)
  have L1 : Lay Y (ψ 0) (pts (fun (i : Fin n) μ => (f (ψ μ))^[i] 0) 0) (wt ϑ d) (B₁ 0)
      0 u₁ (ray Y (ψ 0) ϑ d) (rpath hY hG0 hl₁ d) := by
    refine ⟨hB₁.chart 0 hn, hB₁.img 0 hn, by norm_num, by rw [hcr]; exact ⟨0, rfl⟩,
        finite_range _, Es_intK (hK0 0 (by simp)) n, ?_, hu₁,
      fun t ht => rpath_ray hY _ _ d t ht⟩
    rintro _ ⟨i, rfl⟩ h
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, Function.iterate_zero, id, hcr]
    · exfalso
      refine disjoint_left.1 (hB₁.disj i i.isLt 0 hn hi) ?_ (by rw [hB₁.img 0 hn]; exact h)
      exact ⟨0, mem_ball_self one_pos, hB₁.zero i i.isLt⟩
  have h7 := h106 Y hY ψ hψd (fun μ hμ => hG μ (mem_ball_zero_iff.1 hμ)) 0 (rs s1) (by simp)
      (by rw [sub_zero, hnr, rs_s1]; simp) (Fin n)
    (fun (i : Fin n) μ => (f (ψ μ))^[i] 0)
    (fun i μ hμ => (iter_diff (a := fun _ => 0) (hψd.differentiableAt (isOpen_ball.mem_nhds (by
        simpa using hμ))) (differentiableAt_const _)
      i).differentiableWithinAt)
    (fun μ hμ i j hij => Fin.ext (hinj μ (by simpa using hμ) i.isLt j.isLt hij))
    (fun μ hμ i => iter_intK (hK0 μ (by simpa using hμ)) i) (wt ϑ d) (fun t _ => one_lt_wd _ _)
        (B₁ 0) (B (rs s1) 0) 0 u₁ _ (b0 s1) u _ _ _
    L1 L2 0 hcr.symm hcrit.symm (4000000 - 1 + ℓ) (by linarith)
  have h8 := (L1.S_iff hY hG0 hl₁ _).1 (h7.2 ((L2.S_iff hY hG1 hl _).2 key2))
  rw [hEs] at h8
  refine (cls_iff (g := bf Y (ψ 0) ϑ d (B₁ 0) u₁) (((hB₁.chart 0 hn).rad (q := 1 / 2)
      (by norm_num) (by norm_num) hu₁).trans (rpath hY hG0 hl₁ d))
    fun t => ?_).2 (((cls_iff _ fun t => ?_).1 h8).mono ?_)
  · rw [Path.trans_apply, bf]; split_ifs <;> rfl
  · rw [Path.trans_apply, bf]; split_ifs <;> rfl
  · nlinarith [mul_nonneg (show 0 ≤ C by linarith) hℓ]

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The final retraction to the admissible points -/

open Classical in
/-- radial retraction to the disk of radius `ρ` -/
noncomputable def cinn (ρ : ℝ) (b : ℂ) : ℂ := if ρ < ‖b‖ then rad' ρ b else b

lemma norm_cinn {ρ : ℝ} (h0 : 0 < ρ) {b : ℂ} (hb : ρ ≤ ‖b‖) : ‖cinn ρ b‖ = ρ := by
  unfold cinn
  split_ifs with h
  · exact norm_rad' h0.le (norm_pos_iff.1 (h0.trans h))
  · exact le_antisymm (not_lt.1 h) hb

lemma cinn_lip {ρ : ℝ} (h0 : 0 < ρ) {b : ℂ} (hb : ρ ≤ ‖b‖) : ∃ s ∈ 𝓝 b, LipschitzOnWith (4 *
    ρ.toNNReal / ‖b‖₊) (cinn ρ) s := by
  have hp : 0 < ‖b‖ := h0.trans_le hb
  have key : ∀ b1 b2 : ℂ, ‖b‖ / 2 < ‖b1‖ → ‖b1‖ < 2 * ρ + ‖b‖ → ‖b‖ / 2 < ‖b2‖ → ‖b2‖ ≤ ‖b1‖ →
      ‖cinn ρ b1 - cinn ρ b2‖ ≤ 4 * ρ / ‖b‖ * ‖b1 - b2‖ ∨
      ‖b2‖ ≤ ρ := by
    intro b1 b2 h2 _ h3 h4
    by_cases h5 : ‖b2‖ ≤ ρ
    · exact Or.inr h5
    · left
      have h5 := not_le.1 h5
      rw [cinn, cinn, ite_eq_left (h5.trans_le h4), ite_eq_left h5]
      refine (rad'_sub h0.le (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith))).trans ?_
      gcongr ?_ * _
      rw [div_le_div_iff₀ (by linarith) hp]; nlinarith
  have key2 : ∀ b1 b2 : ℂ, ‖b‖ / 2 < ‖b1‖ → ‖b‖ / 2 < ‖b2‖ → ‖b2‖ ≤ ‖b1‖ → ‖cinn ρ b1 - cinn ρ
      b2‖ ≤ 4 * ρ / ‖b‖ * ‖b1 - b2‖ := by
    intro b1 b2 h2 h3 h4
    by_cases h5 : ‖b2‖ ≤ ρ
    · have h6 : (2 : ℝ) ≤ 4 * ρ / ‖b‖ := by rw [le_div_iff₀ hp]; linarith
      have hn := norm_nonneg (b1 - b2)
      have e2 : cinn ρ b2 = b2 := ite_eq_right (not_lt.2 h5)
      rw [e2, cinn]
      split_ifs with h7
      · have h1 : b1 ≠ 0 := norm_pos_iff.1 (by linarith)
        have h10 : ‖rad' ρ b1 - b1‖ = ‖b1‖ - ρ := by
          have h11 : rad' ρ b1 - b1 = (((ρ - ‖b1‖) / ‖b1‖ : ℝ) : ℂ) * b1 := by
            have : (‖b1‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h1).ne'
            rw [rad']; push_cast; field_simp
          have := norm_pos_iff.2 h1
          rw [h11, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_neg (by linarith),
              abs_norm, div_mul_cancel₀ _ this.ne']; ring
        have h12 := norm_add_le (rad' ρ b1 - b1) (b1 - b2)
        rw [sub_add_sub_cancel, h10] at h12
        have h13 := norm_sub_norm_le b1 b2
        nlinarith
      · nlinarith
    · have h5 := not_le.1 h5
      rw [cinn, cinn, ite_eq_left (h5.trans_le h4), ite_eq_left h5]
      refine (rad'_sub h0.le (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith))).trans ?_
      gcongr ?_ * _
      rw [div_le_div_iff₀ (by linarith) hp]; nlinarith
  clear key
  refine ⟨{b' | ‖b‖ / 2 < ‖b'‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds (by
      simp only [mem_ofPred_eq]; linarith),
    LipschitzOnWith.of_dist_le_mul fun b1 h2 b2 h3 => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; push_cast; rw [Real.coe_toNNReal _ h0.le]
  rcases le_total ‖b2‖ ‖b1‖ with h | h
  · exact key2 b1 b2 h2 h3 h
  · rw [norm_sub_rev, norm_sub_rev b1]; exact key2 b2 b1 h3 h2 h

section
variable {Y : ℂ → ℂ → ℂ} {c : ℂ}

/-- the reciprocal of the inverse of the Böttcher coordinate at `∞` -/
noncomputable def gi (Y : ℂ → ℂ → ℂ) (c ζ : ℂ) : ℂ := if ζ = 0 then 0 else (Y ζ⁻¹ c)⁻¹

lemma one_lt_inv' {ζ : ℂ} (h : ζ ≠ 0) (h1 : ‖ζ‖ < 1) : 1 < ‖ζ⁻¹‖ := by
  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h)).2 h1

lemma Y_ne (hY : Ext Y) (h0 : Gr c 0 = 0) {w : ℂ} (hw : 1 < ‖w‖) : Y w c ≠ 0 := fun h => by
  have h2 := Real.log_pos hw
  have := hY.gr w c hw (by rw [h0]; exact h2)
  rw [h, h0] at this; linarith

lemma gi_inj (hY : Ext Y) (h0 : Gr c 0 = 0) : InjOn (gi Y c) (ball 0 1) := by
  intro ζ hζ ζ' hζ' h
  rw [mem_ball_zero_iff] at hζ hζ'
  unfold gi at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm (inv_ne_zero (Y_ne hY h0 (one_lt_inv' h2 hζ')))
  · exact absurd h (inv_ne_zero (Y_ne hY h0 (one_lt_inv' h1 hζ)))
  · have g1 := one_lt_inv' h1 hζ
    have g2 := one_lt_inv' h2 hζ'
    exact inv_injective (hY.inj _ _ c g1 (by rw [h0]; exact Real.log_pos g1)
        g2 (by rw [h0]; exact Real.log_pos g2) (inv_injective h))

lemma gi_diff (hY : Ext Y) (h0 : Gr c 0 = 0) : DifferentiableOn ℂ (gi Y c) (ball 0 1) :=
  by
  have h1 : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 1 → DifferentiableAt ℂ (gi Y c) ζ := fun ζ hζ hζ1 =>
    by
    have g1 := one_lt_inv' hζ hζ1
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ => (Y ζ⁻¹ c)⁻¹) ζ :=
      (DifferentiableAt.comp (g := fun w => Y w c) ζ
            (hY.diffw _ c g1 (by rw [h0]; exact Real.log_pos g1))
            (differentiableAt_inv hζ)).inv
        (Y_ne hY h0 g1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hζ] with ζ' h3
    exact ite_eq_right h3
  have hc : ContinuousAt (gi Y c) 0 :=
    by
    rw [ContinuousAt, show gi Y c 0 = 0 from ite_eq_left rfl]
    have h2 : Tendsto (fun ζ : ℂ => (Y ζ⁻¹ c / ζ⁻¹)⁻¹ * ζ) (𝓝[≠] 0) (𝓝 (1⁻¹ * 0)) :=
      (((hY.norm c).comp tendsto_inv₀_nhdsNE_zero).inv₀ one_ne_zero).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h2
    have h3 : Tendsto (gi Y c) (𝓝[≠] 0) (𝓝 0) :=
      by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hζ : ζ ≠ 0 := hζ
      rw [gi, ite_eq_right hζ, inv_div, div_mul_eq_mul_div, inv_mul_cancel₀ hζ, one_div]
    have h4 : ContinuousWithinAt (gi Y c) {0}ᶜ 0 := by
      rw [ContinuousWithinAt, show gi Y c 0 = 0 from ite_eq_left rfl]; exact h3
    have h5 := h4.insert
    have h6 : insert (0 : ℂ) {0}ᶜ = univ := by ext z; simp [em]
    rw [h6, continuousWithinAt_univ] at h5
    have h7 := h5.tendsto; rwa [show gi Y c 0 = 0 from ite_eq_left rfl] at h7
  refine
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1
      ⟨fun ζ hζ => ?_, hc⟩
  exact (h1 ζ hζ.2 (mem_ball_zero_iff.1 hζ.1)).differentiableWithinAt

/-- "on `|Ξ| ≥ e` distortion gives `|dz|/|z| ≥ |dΞ|/(C|Ξ|)`" (Section 10.5) -/
lemma ext_log (hY : Ext Y) (h0 : Gr c 0 = 0) {w : ℂ} (hw : Real.exp 1 ≤ ‖w‖) :
    ‖Y w c‖ ≤ 20 * ‖w‖ * ‖deriv (fun w => Y w c) w‖ :=
  by
  have he := Real.exp_one_gt_d9
  have hw1 : 1 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  set ζ := w⁻¹ with hζ
  have hζ0 : ζ ≠ 0 := inv_ne_zero hw0
  have hζn : ‖ζ‖ ≤ 37 / 100 := by
    rw [hζ, norm_inv]
    calc
      ‖w‖⁻¹ ≤ (2.71 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ ≤ _ := by norm_num
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have hd := gi_diff hY h0
  have hi := gi_inj hY h0
  have h1 := Koebe.growth hd hi hζ1
  have h2 := (Koebe.distortion hd hi hζ1).2
  have hr : 0 < ‖deriv (gi Y c) 0‖ :=
    norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self one_pos))
  set r := ‖deriv (gi Y c) 0‖
  have e0 : gi Y c 0 = 0 := ite_eq_left rfl
  have e1 : gi Y c ζ = (Y w c)⁻¹ := by rw [gi, ite_eq_right hζ0, hζ, inv_inv]
  have hYn := Y_ne hY h0 hw1
  have e2 : deriv (gi Y c) ζ = deriv (fun w => Y w c) w * w ^ 2 / (Y w c) ^ 2 :=
    by
    have h3 : HasDerivAt (fun w => Y w c) (deriv (fun w => Y w c) w) ζ⁻¹ := by
      rw [hζ, inv_inv];
      exact (hY.diffw w c hw1 (by rw [h0]; exact Real.log_pos hw1)).hasDerivAt
    have h4 :=
      (h3.comp ζ (hasDerivAt_inv hζ0)).inv
        (by simp only [Function.comp]; rw [hζ, inv_inv]; exact hYn)
    have h5 :
      HasDerivAt (gi Y c)
        (-(deriv (fun w => Y w c) w * -(ζ ^ 2)⁻¹) / (((fun w => Y w c) ∘ Inv.inv) ζ) ^ 2)
        ζ :=
      by
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hζ0] with ζ' h3
      exact ite_eq_right h3
    rw [h5.deriv]; simp only [Function.comp]; rw [hζ, inv_inv]; field_simp
  rw [e0, sub_zero, e1, norm_inv] at h1
  rw [e2, norm_div, norm_mul, norm_pow, norm_pow] at h2
  have hy : 0 < ‖Y w c‖ := norm_pos_iff.2 hYn
  have hwp : 0 < ‖w‖ := by linarith
  have h3 : ‖ζ‖ = ‖w‖⁻¹ := by
    rw [hζ, norm_inv]
      -- numerical bounds
  have h4 : r * ‖ζ‖ / (1 - ‖ζ‖) ^ 2 ≤ r * ‖ζ‖ * 3 :=
    by
    rw [div_le_iff₀ (by nlinarith)]
    have : 1 ≤ 3 * (1 - ‖ζ‖) ^ 2 := by nlinarith
    calc
      r * ‖ζ‖ = r * ‖ζ‖ * 1 := by ring
      _ ≤ r * ‖ζ‖ * (3 * (1 - ‖ζ‖) ^ 2) := by gcongr
      _ = _ := by ring
  have h5 : r * (3 / 20) ≤ r * (1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3 :=
    by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1 + ‖ζ‖) ^ 3 ≤ (137 / 100) ^ 3 := by gcongr; linarith
    nlinarith
  have h6 : r * (3 / 20) * ‖Y w c‖ ^ 2 ≤ ‖deriv (fun w => Y w c) w‖ * ‖w‖ ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact h5.trans h2
  have h7 : ‖w‖ ≤ r * 3 * ‖Y w c‖ :=
    by
    have h8 := h1.trans h4
    rw [h3, inv_le_comm₀ hy (by positivity), mul_assoc, mul_inv, mul_inv, inv_inv] at h8
    have h9 : r⁻¹ * (‖w‖ * 3⁻¹) * (r * 3) ≤ ‖Y w c‖ * (r * 3) := by gcongr
    have h10 : r⁻¹ * (‖w‖ * 3⁻¹) * (r * 3) = ‖w‖ := by field_simp
    linarith
  have h8 : ‖w‖ * ‖Y w c‖ ≤ 20 * (‖deriv (fun w => Y w c) w‖ * ‖w‖ ^ 2) := by
    calc
      ‖w‖ * ‖Y w c‖ ≤ r * 3 * ‖Y w c‖ * ‖Y w c‖ := by gcongr
      _ = 20 * (r * (3 / 20) * ‖Y w c‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_left ?_ hwp
  calc
    _ ≤ _ := h8
    _ = _ := by ring
end

section
variable {Y : ℂ → ℂ → ℂ} {c : ℂ}

open Classical in
/-- the retraction to heights at most `1` -/
noncomputable def Ro (Y : ℂ → ℂ → ℂ) (c z : ℂ) : ℂ :=
  if h : ∃ w : ℂ, Real.exp 1 < ‖w‖ ∧ Y w c = z then Y (rad' (Real.exp 1) h.choose) c else z

lemma Ro_chart (hY : Ext Y) (h0 : Gr c 0 = 0) {w : ℂ} (hw : 1 < ‖w‖) : Ro Y c (Y w c) =
    Y (cinn (Real.exp 1) w) c := by
  have he := Real.exp_one_gt_d9
  unfold Ro cinn
  split_ifs with h h' h'
  · obtain ⟨h1, h2⟩ := h.choose_spec
    have g1 : 1 < ‖h.choose‖ := by linarith
    rw [hY.inj _ _ c g1 (by rw [h0]; exact Real.log_pos g1) hw (by rw [h0]; exact Real.log_pos hw)
        h2]
  · obtain ⟨h1, h2⟩ := h.choose_spec
    have g1 : 1 < ‖h.choose‖ := by linarith
    rw [hY.inj _ _ c g1 (by rw [h0]; exact Real.log_pos g1) hw (by rw [h0]; exact Real.log_pos hw)
        h2] at h1
    exact absurd h1 h'
  · exact absurd ⟨w, h', rfl⟩ h
  · rfl

lemma Ro_id (hY : Ext Y) (h0 : Gr c 0 = 0) {z : ℂ} (hz : Gr c z ≤ 1) : Ro Y c z = z := by
  unfold Ro
  rw [dite_eq_right]
  rintro ⟨w, h1, rfl⟩
  have he := Real.exp_one_gt_d9
  have g1 : 1 < ‖w‖ := by linarith
  rw [hY.gr _ _ g1 (by rw [h0]; exact Real.log_pos g1)] at hz
  have := (Real.lt_log_iff_exp_lt (by linarith)).2 h1
  linarith

/-- the value of `Ro` at heights at least `1` -/
lemma Ro_high (hY : Ext Y) (h0 : Gr c 0 = 0) {z : ℂ} (hz : 1 ≤ Gr c z) : ∃ w : ℂ,
    Real.exp 1 ≤ ‖w‖ ∧ Y w c = z ∧ Ro Y c z = Y (cinn (Real.exp 1) w) c ∧
    Gr c (Ro Y c z) = 1 := by
  have he := Real.exp_one_gt_d9
  obtain ⟨w, hw, rfl⟩ := hY.surj c z (by rw [h0]; linarith)
  rw [hY.gr _ _ hw (by rw [h0]; exact Real.log_pos hw), Real.le_log_iff_exp_le (by linarith)] at hz
  have h2 := norm_cinn (Real.exp_pos 1) hz
  refine ⟨w, hz, rfl, Ro_chart hY h0 hw, ?_⟩
  have h3 : 1 < ‖cinn (Real.exp 1) w‖ := by rw [h2]; linarith
  rw [Ro_chart hY h0 hw, hY.gr _ _ h3 (by rw [h0]; exact Real.log_pos h3), h2, Real.log_exp]

/-- the retraction to heights at most `1` increases lengths at most by a constant factor -/
lemma Ro_local (hY : Ext Y) (h0 : Gr c 0 = 0) {W : Set ℂ} (hW : W.Finite) (hW0 : (0 : ℂ) ∈ W)
    (hWK : ∀ e ∈ W, Gr c e = 0) {z : ℂ} (hz : z ∉ W) :
    ∃ M : ℝ≥0, (∃ s ∈ 𝓝 z, LipschitzOnWith M (Ro Y c) s) ∧ M * ed W (Ro Y c z) ≤ 4000 * ed W z := by
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hed := ed_nonneg W z
  rcases lt_or_ge (Gr c z) 1 with h1 | h1
  · refine ⟨1, ⟨{z | Gr c z < 1}, (isOpen_lt (Gr_continuous c) continuous_const).mem_nhds h1,
      fun a ha b hb => ?_⟩, ?_⟩
    · rw [Ro_id hY h0 (le_of_lt ha), Ro_id hY h0 (le_of_lt hb), ENNReal.coe_one, one_mul]
    · rw [Ro_id hY h0 h1.le, NNReal.coe_one, one_mul]; linarith
  · obtain ⟨w, hw, rfl, hR, -⟩ := Ro_high hY h0 h1
    have hw1 : 1 < ‖w‖ := by linarith
    have hop : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hd : DifferentiableOn ℂ (fun w => Y w c) {w : ℂ | 1 < ‖w‖} := fun w hw =>
      (hY.diffw w c hw (by rw [h0]; exact Real.log_pos hw)).differentiableWithinAt
    have hi : InjOn (fun w => Y w c) {w : ℂ | 1 < ‖w‖} := fun w hw w' hw' h =>
      hY.inj _ _ c hw (by rw [h0]; exact Real.log_pos hw) hw' (by rw [h0]; exact Real.log_pos hw') h
    have hn := norm_cinn (Real.exp_pos 1) hw
    set w' := cinn (Real.exp 1) w with hw'
    have hw'1 : w' ∈ {w : ℂ | 1 < ‖w‖} := by change 1 < ‖w'‖; rw [hn]; linarith
    have hL := chart_lip hop hd hi (show w ∈ {w : ℂ | 1 < ‖w‖} from hw1) hw'1 (cinn_lip
        (Real.exp_pos 1) hw) (R := Ro Y c) (by
      filter_upwards [hop.mem_nhds hw1] with b hb
      exact Ro_chart hY h0 hb)
    refine ⟨_, hL, ?_⟩
    have hd1 := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn hop hd hi hw1)
    have hd2 := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn hop hd hi hw'1)
    have hwp : 0 < ‖w‖ := by linarith
    have hYp : 0 < ‖Y w c‖ := norm_pos_iff.2 (Y_ne hY h0 hw1)
    have hlog := ext_log hY h0 hw
    have hWn : W.Nonempty := ⟨0, hW0⟩
    have hz' : 0 < infDist (Y w c) W := (hW.isClosed.notMem_iff_infDist_pos hWn).1 hz
    have h2 : ‖Y w c‖⁻¹ ≤ ed W (Y w c) := by
      refine inv_anti₀ hz' ((infDist_le_dist_of_mem hW0).trans ?_)
      rw [dist_zero_right]
    have hsub : ball w' 1 ⊆ {w : ℂ | 1 < ‖w‖} := fun b hb => by
      have h3 := norm_sub_norm_le w' b
      rw [mem_ball_iff_norm, norm_sub_rev] at hb
      change 1 < ‖b‖
      rw [hn] at h3; linarith
    have h3 : ed W (Y w' c) ≤ 4 / ‖deriv (fun w => Y w c) w'‖ := by
      have h4 : ‖deriv (fun w => Y w c) w'‖ / 4 ≤ infDist (Y w' c) W := by
        rw [le_infDist hWn]
        intro e hew
        by_contra! h5
        have h50 : e ∈ ball ((fun w => Y w c) w') (1 * ‖deriv (fun w => Y w c) w'‖ / 4) :=
            by rw [mem_ball, dist_comm, one_mul]; exact h5
        obtain ⟨b, hb, h6⟩ := Cusp.quarter' one_pos (hd.mono hsub) (hi.mono hsub) h50
        have h7 := hWK e hew
        have h8 : 1 < ‖b‖ := hsub hb
        rw [← h6] at h7
        simp only at h7
        rw [hY.gr _ _ h8 (by rw [h0]; exact Real.log_pos h8)] at h7
        linarith [Real.log_pos h8]
      rw [ed, inv_le_comm₀ (lt_of_lt_of_le (by positivity) h4) (by positivity), inv_div]; exact h4
    rw [hR]
    push_cast
    rw [Real.coe_toNNReal _ (Real.exp_pos 1).le]
    set D := ‖deriv (fun w => Y w c) w‖
    set D' := ‖deriv (fun w => Y w c) w'‖
    calc 2 * D' * (4 * Real.exp 1 / ‖w‖ * (2 * D⁻¹)) * ed W (Y w' c) ≤ 2 * D' * (4 * Real.exp 1 /
        ‖w‖ * (2 * D⁻¹)) * (4 / D') := by gcongr
      _ = 64 * Real.exp 1 * (‖w‖ * D)⁻¹ := by field_simp; ring
      _ ≤ 64 * Real.exp 1 * (20 * ‖Y w c‖⁻¹) := by
        gcongr
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : ‖Y w c‖⁻¹ * ‖Y w c‖ = 1 := inv_mul_cancel₀ hYp.ne'
        calc (1 : ℝ) = ‖Y w c‖⁻¹ * ‖Y w c‖ := this.symm
          _ ≤ ‖Y w c‖⁻¹ * (20 * ‖w‖ * D) := by gcongr
          _ = _ := by ring
      _ ≤ 4000 * ‖Y w c‖⁻¹ := by
        have := inv_pos.2 hYp
        nlinarith
      _ ≤ _ := by gcongr
end

/-! ## The last step -/

/-- the **admissible** points: height at most `1`, and internal modulus at least `1/2` in the
basins of the cycle -/
def Adm (c : ℂ) (n : ℕ) (B : ℕ → ℂ → ℂ) : Set ℂ := {z | Gr c z ≤ 1 ∧ ∀ i < n, ∀ b : ℂ,
    ‖b‖ < 1 / 2 → B i b ≠ z}

/-- the hyperbolic density is at most twice the `W`-density -/
lemma lam_le_ed {W : Set ℂ} (hW : W.Finite) (hWn : W.Nonempty) {z : ℂ} (hz : z ∉ W)
    : Cusp.lam Wᶜ z ≤ 2 * ed W z := by
  have hr : 0 < infDist z W := (hW.isClosed.notMem_iff_infDist_pos hWn).1 hz
  set r := infDist z W with hr'
  have hd : ∀ t : ℂ, HasDerivAt (fun t : ℂ => z + r * t) r t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (r : ℂ)).const_add z
  refine csInf_le (Cusp.lam_bdd _ _) ⟨fun t => z + r * t, fun t _ => (hd
      t).differentiableAt.differentiableWithinAt, ?_, by simp, ?_, ?_⟩
  · intro t ht h
    have h1 : infDist z W ≤ dist z (z + r * t) := infDist_le_dist_of_mem h
    rw [dist_eq_norm, show z - (z + r * t) = -(r * t) by ring, norm_neg, norm_mul, norm_real,
        Real.norm_of_nonneg hr.le, ← hr'] at h1
    rw [mem_ball_zero_iff] at ht
    nlinarith
  · rw [(hd 0).deriv]; exact_mod_cast hr.ne'
  · rw [(hd 0).deriv, norm_real, Real.norm_of_nonneg hr.le, ed, ← hr']; rfl

lemma shortA_of_eq {U A : Set ℂ} {ρ : ℂ → ℝ} {x y x' y' : ℂ} {γ : Path x y} {γ' : Path x' y'}
    {ℓ : ℝ} (h : ∀ t, γ t = γ' t) (hs : ShortA U A ρ γ ℓ) :
    ShortA U A ρ γ' ℓ := by
  obtain rfl : x = x' := by have := h 0; rwa [γ.source, γ'.source] at this
  obtain rfl : y = y' := by have := h 1; rwa [γ.target, γ'.target] at this
  rwa [← Path.ext (funext h)]

/-- **Last retractions** (Section 10.5): "Finally we retract away from internal moduli less than
`1/2` and heights greater than `1`". The path of the
pair is fixed by them. -/
theorem finish : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (c : ℂ) (n : ℕ), 0 < n → Gr c 0 =
    0 → ∀ B, Coord c n B → ∀ (ϑ d : ℝ) (u : ℂ), 0 ≤ d → ‖u‖ = 1 →
    Lands Y c ϑ (B 0 u) → ∀ ℓ : ℝ, 0 ≤ ℓ → Cls (Sys.marks n B)ᶜ (ed (Sys.marks n B))
        (bf Y c ϑ d (B 0) u) ℓ →
      ∃ (x y : ℂ) (β : Path x y), (∀ t, β t = bf Y c ϑ d (B 0) u t) ∧ ShortA (Sys.marks n B)ᶜ (Adm
          c n B) (Cusp.lam (Sys.marks n B)ᶜ) β (C * ℓ) := by
  refine ⟨2 * (4000 * (512 / (1 / 2) ^ 4)), by norm_num, ?_⟩
  intro Y hY c n hn hG B hB ϑ d u hd hu hl ℓ hℓ hS
  have S : Sys n B := ⟨hn, fun i hi => (hB.chart i hi).diff, fun i hi => (hB.chart i hi).cont,
      fun i hi => (hB.chart i hi).inj', hB.disj⟩
  set W := Sys.marks n B with hW
  have hWf : W.Finite := by
    refine ((Finset.range n).finite_toSet.image fun i => B i 0).subset ?_
    rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by simpa using hi, rfl⟩
  have hW0 : (0 : ℂ) ∈ W := ⟨0, hn, (hB.zero 0 hn).symm⟩
  have hBK : ∀ i < n, ∀ b : ℂ, ‖b‖ < 1 → B i b ∈ intK c := fun i hi b hb => by
    have : B i b ∈ basin c i := by rw [← hB.img i hi]; exact mem_image_of_mem _ (mem_ball_zero_iff.2
      hb)
    exact connectedComponentIn_subset _ _ this
  have hWK : ∀ e ∈ W, Gr c e = 0 := by
    rintro _ ⟨i, hi, rfl⟩; exact interior_subset (hBK i hi 0 (by simp))
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hloc : ∀ z ∉ W, _ := fun z hz => S.R_local (η := 1 / 2) (by norm_num) le_rfl (E := W) ⟨0,
      hW0⟩ (by
    rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, 0, by norm_num, rfl⟩) hWf hz
  rw [hhalf] at hloc
  set A : Set ℂ := {z | ∀ i < n, ∀ b : ℂ, ‖b‖ < 1 / 2 → B i b ≠ z} with hA
  have hAW : ∀ z ∈ A, z ∉ W := by rintro z hz ⟨i, hi, rfl⟩; exact hz i hi 0 (by norm_num) rfl
  have hRA : ∀ z ∉ W, Sys.R n B (1 / 2) z ∈ A := fun z hz => (hloc z hz).2
  have hRc : ContinuousOn (Sys.R n B (1 / 2)) Wᶜ := continuousOn_of_local fun z hz => by
    obtain ⟨⟨M, h2, -⟩, -⟩ := hloc z hz; exact ⟨M, h2⟩
  have hoc : ContinuousOn (Ro Y c) Wᶜ := continuousOn_of_local fun z hz => by
    obtain ⟨M, h2, -⟩ := Ro_local hY hG hWf hW0 hWK hz; exact ⟨M, h2⟩
  have hoA : ∀ z ∈ A, z ∉ W → Ro Y c z ∈ Adm c n B := fun z hz _ => by
    rcases le_or_gt (Gr c z) 1 with h | h
    · rw [Ro_id hY hG h]; exact ⟨h, hz⟩
    · obtain ⟨w, -, -, -, h2⟩ := Ro_high hY hG h.le
      refine ⟨h2.le, fun i hi b hb h3 => ?_⟩
      have : Gr c (B i b) = 0 := interior_subset (hBK i hi b (by linarith))
      rw [h3, h2] at this; norm_num at this
  have hoW : MapsTo (Ro Y c) Wᶜ Wᶜ := fun z hz h => by
    rcases le_or_gt (Gr c z) 1 with h1 | h1
    · rw [Ro_id hY hG h1] at h; exact hz h
    · obtain ⟨w, -, -, -, h2⟩ := Ro_high hY hG h1.le
      have := hWK _ h; rw [h2] at this; norm_num at this
  obtain ⟨β, hβ, γ, g1, g2, g3⟩ := hS
  have r1 := retract (W := W) (E := W) (A := univ) (A' := A) (R := Sys.R n B (1 / 2)) (K :=
      512 / (1 / 2) ^ 4) (ρ := ed W) (ρ' := ed W) (by positivity)
    (ed_nonneg W) (fun z hz => (hloc z hz).1) (fun z hz => hAW _ (hRA z hz)) (fun z _ hz => hRA z
        hz) hRc (γ := β) (fun t => g2.left t)
    ⟨γ, g1, g2, fun _ => mem_univ _, g3⟩
  -- the path is fixed
  have hu' : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have hfr : B 0 u ∉ intK c := fun h => by
    have := mem_ball_of_intK (hB.chart 0 hn) (hB.img 0 hn) hu' h
    rw [mem_ball_zero_iff, hu] at this; exact lt_irrefl _ this
  have hray : ∀ t : ℝ, rfun Y c ϑ d (B 0 u) t ∉ intK c := fun t h => by
    unfold rfun at h
    split_ifs at h with h1
    · exact hfr h
    · have h2 : Gr c (ray Y c ϑ (d + (1 / t - 1))) = 0 := interior_subset h
      have h3 := Real.log_pos (one_lt_wd ϑ (d + (1 / t - 1)))
      rw [ray, hY.gr _ _ (one_lt_wd _ _) (by rw [hG]; exact h3)] at h2
      linarith
  have hcl : ∀ b ∈ closedBall (0 : ℂ) 1, Gr c (B 0 b) = 0 := fun b hb => by
    have h1 : closure (B 0 '' ball 0 1) ⊆ {z | Gr c z = 0} := closure_minimal
      (by rintro _ ⟨b, hb, rfl⟩; exact interior_subset (hBK 0 hn b (mem_ball_zero_iff.1 hb)))
          (isClosed_eq (Gr_continuous c) continuous_const)
    refine h1 ?_
    have : ContinuousOn (B 0) (closure (ball 0 1)) :=
      by rw [closure_ball (0 : ℂ) one_ne_zero]; exact (hB.chart 0 hn).cont
    refine this.image_closure ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_image_of_mem _ hb
  have hfixA : ∀ t : I, Sys.R n B (1 / 2) (bf Y c ϑ d (B 0) u t) = bf Y c ϑ d (B 0) u t :=
      fun t => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have e : bf Y c ϑ d (B 0) u t = B 0 (rd (1 / 2) u (2 * t)) := ite_eq_left ht
      obtain ⟨h1, h2⟩ := rd_norm (q := 1 / 2) (by norm_num) (by norm_num) hu (t := 2 * t)
          ⟨by linarith [t.property.1], by linarith⟩
      rw [e]
      rcases h2.eq_or_lt with h3 | h3
      · refine Sys.R_out fun i hi b hb h4 => ?_
        have h5 := mem_ball_of_intK (hB.chart 0 hn) (hB.img 0 hn) (mem_closedBall_zero_iff.2 h2)
            (h4 ▸ hBK i hi b (by linarith))
        rw [mem_ball_zero_iff, h3] at h5; exact lt_irrefl _ h5
      · rw [S.R_chart (by norm_num) hn h3, cout, ite_eq_right (not_lt.2 h1)]
    · have e : bf Y c ϑ d (B 0) u t = rfun Y c ϑ d (B 0 u) (2 * t - 1) := ite_eq_right ht
      rw [e]
      exact Sys.R_out fun i hi b hb h4 => hray _ (h4 ▸ hBK i hi b (by linarith))
  have hfixo : ∀ t : I, Ro Y c (bf Y c ϑ d (B 0) u t) = bf Y c ϑ d (B 0) u t := fun t => by
    refine Ro_id hY hG ?_
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have e : bf Y c ϑ d (B 0) u t = B 0 (rd (1 / 2) u (2 * t)) := ite_eq_left ht
      rw [e, hcl _ (rd_mem (by norm_num) (by norm_num) hu ⟨2 * t, by linarith [t.property.1],
          by linarith⟩)]; exact zero_le_one
    · have e : bf Y c ϑ d (B 0) u t = rfun Y c ϑ d (B 0 u) (2 * t - 1) := ite_eq_right ht
      rw [e, rfun]
      split_ifs with h1
      · rw [hcl u hu']; exact zero_le_one
      · have h3 := Real.log_pos (one_lt_wd ϑ (d + (1 / (2 * (t : ℝ) - 1) - 1)))
        rw [ray, hY.gr _ _ (one_lt_wd _ _) (by rw [hG]; exact h3), log_wd]
        refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
        have h4 : 0 < 2 * (t : ℝ) - 1 := not_le.1 h1
        have : 1 ≤ 1 / (2 * (t : ℝ) - 1) := by rw [le_div_iff₀ h4]; linarith [t.property.2]
        linarith
  have r1' : ShortA Wᶜ A (ed W) β (512 / (1 / 2) ^ 4 * ℓ) := shortA_of_eq (fun t => by
    change Sys.R n B (1 / 2) (β t) = β t; rw [hβ, hfixA]) r1
  have r2 := retract (W := W) (E := W) (A := A) (A' := Adm c n B) (R := Ro Y c) (K := 4000) (ρ :=
      ed W) (ρ' := ed W) (by norm_num) (ed_nonneg W)
    (fun z hz => Ro_local hY hG hWf hW0 hWK hz) hoW hoA hoc (γ := β) (fun t => g2.left t) r1'
  obtain ⟨γ', k1, k2, k3, k4⟩ := shortA_of_eq (γ' := β)
    (fun t => by change Ro Y c (β t) = β t; rw [hβ, hfixo]) r2
  refine ⟨_, _, β, hβ, γ', k1, k2, k3, ?_⟩
  refine (len_mono (C := 2) (by norm_num) fun t _ => lam_le_ed hWf ⟨0, hW0⟩ (extend_mem (U := Wᶜ)
      k2.right t)).trans ?_
  refine (mul_le_mul_right k4 _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The start: the main cardioid -/

/-- a path in a convex set on which the length element is bounded -/
lemma short_line {U K : Set ℂ} {ρ : ℂ → ℝ} (hK : Convex ℝ K) (hU : K ⊆ U) {M : ℝ} (hρ : ∀ z ∈ K,
    ρ z ≤ M) {x y : ℂ} {γ : Path x y}
    (hγ : ∀ t, γ t ∈ K) : Short U ρ γ (M * ‖y - x‖) := by
  let g : ℝ → ℂ := fun s => x + ((max 0 (min 1 s) : ℝ) : ℂ) * (y - x)
  have hx : x ∈ K := by have := hγ 0; rwa [γ.source] at this
  have hy : y ∈ K := by have := hγ 1; rwa [γ.target] at this
  have hg : ∀ s, g s ∈ K := fun s => by
    have h1 : 0 ≤ max 0 (min 1 s) := le_max_left _ _
    have h2 : max 0 (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have := hK hx hy (sub_nonneg.2 h2) h1 (by ring)
    convert this using 1
    simp only [g, real_smul]; push_cast; ring
  have hgL : LipschitzWith ‖y - x‖₊ g := LipschitzWith.of_dist_le_mul fun s t => by
    rw [dist_eq_norm, show g s - g t = ((max 0 (min 1 s) - max 0 (min 1 t) : ℝ) : ℂ) * (y - x)
        by simp only [g]; push_cast; ring, norm_mul,
      norm_real, Real.norm_eq_abs, Real.dist_eq, coe_nnNorm, mul_comm]
    exact mul_le_mul_of_nonneg_left (clip_sub s t) (norm_nonneg _)
  let p : Path x y := ⟨⟨fun s => g s, hgL.continuous.comp continuous_subtypeVal⟩, by simp [g],
      by simp [g]⟩
  have he : p.extend = g := by
    funext s
    change g (projIcc (0 : ℝ) 1 zero_le_one s) = g s
    have h1 : 0 ≤ max 0 (min 1 s) := le_max_left _ _
    have h2 : max 0 (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    simp only [g, coe_projIcc]
    rw [min_eq_right h2, max_eq_right h1]
  refine ⟨p, by rw [he]; exact hgL.locallyLipschitz, HomIn.of_segment fun t => (hK.segment_subset
      (hγ t) (hg t)).trans hU, ?_⟩
  rw [he]
  have hM : ENNReal.ofReal (M * ‖y - x‖) = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal M * ‖y - x‖ₑ := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
        ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm]
  rw [hM]
  unfold len
  refine setLIntegral_mono_ae' measurableSet_Icc ?_
  filter_upwards with s _
  gcongr
  · exact hρ _ (hg s)
  · rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := norm_deriv_le_of_lipschitz hgL (x₀ := s)
    simpa using this

/-- the only conformal conjugacy of `b ↦ b²` to itself at `0` is the identity -/
lemma sq_conj {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1)) (hi : InjOn g (ball 0 1))
    (h0 : g 0 = 0)
    (hs : ∀ b ∈ ball (0 : ℂ) 1, g (b ^ 2) = g b ^ 2) : ∀ b ∈ ball (0 : ℂ) 1, g b = b := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set h := dslope g 0 with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds h00)).2 hd
  have hh0 : h 0 ≠ 0 := by rw [hh, dslope_same]; exact
      Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h00
  have hg : ∀ b, g b = b * h b := fun b => by
    have := sub_smul_dslope g 0 b
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this; exact this.symm
  have hsq : ∀ b ∈ ball (0 : ℂ) 1, b ^ 2 ∈ ball (0 : ℂ) 1 := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb two_ne_zero
  have hh1 : ∀ b ∈ ball (0 : ℂ) 1, b ≠ 0 → h (b ^ 2) = h b ^ 2 := fun b hb hb0 => by
    have h1 := hs b hb
    rw [hg, hg b, mul_pow] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hb0) h1
  have hc : ContinuousAt h 0 := (hhd.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have h01 : h 0 = 1 := by
    have h1 : Tendsto (fun b : ℂ => h (b ^ 2)) (𝓝[≠] 0) (𝓝 (h 0)) := by
      have : Tendsto (fun b : ℂ => b ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have := (continuous_pow 2 : Continuous fun b : ℂ => b ^ 2).tendsto 0
        rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp this
    have h2 : Tendsto (fun b : ℂ => h b ^ 2) (𝓝[≠] 0) (𝓝 (h 0 ^ 2)) := (hc.tendsto.mono_left
        nhdsWithin_le_nhds).pow 2
    have h3 : h 0 = h 0 ^ 2 := by
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h00)]
          with b hb hb'
      exact (hh1 b hb' hb).symm
    have h4 : h 0 * (h 0 - 1) = 0 := by linear_combination -h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hh0)
  have hn1 : ∀ b ∈ ball (0 : ℂ) 1, ‖h b‖ = 1 := fun b hb => by
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [h01, norm_one]
    have hit : ∀ j : ℕ, b ^ 2 ^ j ∈ ball (0 : ℂ) 1 ∧ h (b ^ 2 ^ j) = h b ^ 2 ^ j := fun j => by
      induction j with
      | zero => simpa using hb
      | succ j ih =>
        rw [pow_succ, pow_mul]
        exact ⟨hsq _ ih.1, by rw [hh1 _ ih.1 (pow_ne_zero _ hb0), ih.2, ← pow_mul]⟩
    have h2 : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt
        one_lt_two
    have h3 : Tendsto (fun j : ℕ => h (b ^ 2 ^ j)) atTop (𝓝 1) := by
      rw [← h01]
      exact hc.tendsto.comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.1
          hb)).comp h2)
    have h4 : Tendsto (fun j : ℕ => ‖h b‖ ^ 2 ^ j) atTop (𝓝 1) := by
      have := h3.norm; rw [norm_one] at this
      exact this.congr fun j => by rw [(hit j).2, norm_pow]
    rcases lt_trichotomy ‖h b‖ 1 with h5 | h5 | h5
    · have := tendsto_nhds_unique h4 ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        h5).comp h2)
      norm_num at this
    · exact h5
    · exact absurd h4 (not_tendsto_nhds_of_tendsto_atTop ((tendsto_pow_atTop_atTop_of_one_lt
        h5).comp h2) _)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ)
      1).isPreconnected isOpen_ball hhd h00
    (fun b hb => by simp only [mem_ofPred_eq, Function.comp]; rw [hn1 b hb, hn1 0 h00])
  intro b hb
  rw [hg, hconst hb, Function.const_apply, h01, mul_one]

/-- at `c = 0` the internal coordinate and the Böttcher coordinate at `∞` are the identity -/
lemma center_zero {Y : ℂ → ℂ → ℂ} (hY : Ext Y) {B : ℕ → ℂ → ℂ} (hB : Coord 0 1 B) :
    (∀ b ∈ closedBall (0 : ℂ) 1, B 0 b = b) ∧ ∀ w : ℂ, 1 < ‖w‖ → Y w 0 = w := by
  have hG : Gr 0 0 = 0 := by rw [Gr_zero]; simp [FinOrb.Lp]
  constructor
  · have hΨ := hB.chart 0 one_pos
    have h1 := sq_conj hΨ.diff hΨ.inj' (hB.zero 0 one_pos) fun b hb => by
      have := hB.dyn 0 one_pos b (ball_subset_closedBall hb)
      simp only [f, add_zero, zero_add, Nat.mod_self, ite_true] at this
      exact this.symm
    have h2 : EqOn (B 0) id (closure (ball 0 1)) := by
      refine EqOn.of_subset_closure (s := ball 0 1) (fun b hb => h1 b hb) ?_ continuousOn_id
          subset_closure subset_rfl
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hΨ.cont
    rw [closure_ball (0 : ℂ) one_ne_zero] at h2
    exact fun b hb => h2 hb
  · intro w hw
    have h1 := sq_conj (gi_diff hY hG) (gi_inj hY hG) (ite_eq_left rfl) fun b hb => by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [gi]
      · have g1 := one_lt_inv' hb0 (mem_ball_zero_iff.1 hb)
        have := hY.dyn b⁻¹ 0 g1 (by rw [hG]; exact Real.log_pos g1)
        rw [gi, gi, ite_eq_right hb0, ite_eq_right (pow_ne_zero 2 hb0), ← inv_pow, ← this, f,
            add_zero, inv_pow]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have h2 := h1 w⁻¹ (by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw)
    rw [gi, ite_eq_right (inv_ne_zero hw0), inv_inv] at h2
    exact inv_injective h2

/-- "If `H⁻` is the main cardioid, the first segment is radial from modulus `1/2` to at most `e`
with the single mark `0`" (Section 10.5) -/
lemma start_zero {Y : ℂ → ℂ → ℂ} (hY : Ext Y) {B : ℕ → ℂ → ℂ} (hB : Coord 0 1 B) {ϑ d : ℝ}
    (hd : 0 ≤ d) {u : ℂ} (hu : ‖u‖ = 1)
    (hl : Lands Y 0 ϑ (B 0 u)) : Cls ({0} : Set ℂ)ᶜ (ed {0}) (bf Y 0 ϑ d (B 0) u) 6 := by
  obtain ⟨h1, h2⟩ := center_zero hY hB
  have hG : Gr 0 0 = 0 := by rw [Gr_zero]; simp [FinOrb.Lp]
  have hu' : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have h3 : ∀ d, ray Y 0 ϑ d = wd ϑ d := fun d => h2 _ (one_lt_wd ϑ d)
  have huc : uc ϑ = u := by
    have h4 : Tendsto (wd ϑ) atTop (𝓝 (uc ϑ)) := by
      have h5 : Tendsto (fun d : ℝ => (2 : ℝ) ^ (-d)) atTop (𝓝 0) := by
        have := tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)
        refine this.congr fun d => ?_
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]
      have h6 := ((continuous_ofReal.comp Real.continuous_exp).tendsto 0).comp h5
      simp only [Function.comp, Real.exp_zero, ofReal_one] at h6
      have := h6.mul_const (uc ϑ)
      rwa [one_mul] at this
    refine tendsto_nhds_unique h4 ?_
    rw [Lands, h1 u hu'] at hl
    exact hl.congr h3
  -- all points lie on the segment
  let K : Set ℂ := (fun r : ℝ => (r : ℂ) * u) '' Icc (1 / 2) 3
  have hK : Convex ℝ K := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ a b ha hb hab
    refine ⟨a * r + b * r', (convex_Icc (1 / 2 : ℝ) 3) hr hr' ha hb hab, ?_⟩
    simp only [real_smul]; push_cast; ring
  have hKn : ∀ z ∈ K, 1 / 2 ≤ ‖z‖ := by
    rintro _ ⟨r, hr, rfl⟩
    rw [norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith [hr.1])]; exact hr.1
  have hr1 : ∀ t : ℝ, 0 < t → t ≤ 1 → Real.exp ((2 : ℝ) ^ (-(d + (1 / t - 1)))) ∈ Icc (1 / 2 : ℝ)
      3 := fun t h0 h1 => by
    have h4 : (2 : ℝ) ^ (-(d + (1 / t - 1))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ h0]; linarith
      linarith
    constructor
    · have := Real.one_le_exp (Real.rpow_pos_of_pos two_pos (-(d + (1 / t - 1)))).le; linarith
    · have := Real.exp_le_exp.2 h4; have := Real.exp_one_lt_d9; linarith
  let β : Path (B 0 ((1 / 2 : ℝ) * u)) (ray Y 0 ϑ d) := ((hB.chart 0 one_pos).rad (q := 1 / 2)
      (by norm_num) (by norm_num) hu).trans (rpath hY hG hl d)
  have hβ : ∀ t, β t = bf Y 0 ϑ d (B 0) u t := fun t => by
    change ((((hB.chart 0 one_pos).rad (q := 1 / 2) (by norm_num) (by norm_num) hu).trans (rpath
        hY hG hl d) : Path _ _) : I → ℂ) t = _
    rw [Path.trans_apply, bf]; split_ifs <;> rfl
  have hβK : ∀ t, β t ∈ K := fun t => by
    rw [hβ, bf]
    split_ifs with ht
    · rw [h1 _ (rd_mem (by norm_num) (by norm_num) hu ⟨2 * t, by linarith [t.property.1],
          by linarith⟩),
        rd]
      exact ⟨_, ⟨by nlinarith [t.property.1], by linarith⟩, rfl⟩
    · have ht' := not_le.1 ht
      rw [rfun, ite_eq_right (by linarith), h3, wd, huc]
      exact ⟨_, hr1 _ (by linarith) (by linarith [t.property.2]), rfl⟩
  refine (cls_iff β hβ).2 ((short_line (U := ({0} : Set ℂ)ᶜ) (ρ := ed {0}) hK (fun z hz h => ?_)
      (M := 2) (fun z hz => ?_) hβK).mono ?_)
  · have := hKn z hz; rw [mem_singleton_iff.1 h, norm_zero] at this; norm_num at this
  · have := hKn z hz
    rw [ed, infDist_singleton, dist_zero_right, inv_le_comm₀ (by linarith) two_pos]; linarith
  · have hx := hβK 0; have hy := hβK 1
    rw [β.source] at hx; rw [β.target] at hy
    obtain ⟨r, hr, hr'⟩ := hx
    obtain ⟨s, hs, hs'⟩ := hy
    simp only at hr' hs'
    rw [← hr', ← hs', ← sub_mul, norm_mul, hu, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have : |s - r| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hs.1, hs.2]
    linarith

/-! ## The start: satellite components -/

lemma marks_finite (n : ℕ) (B : ℕ → ℂ → ℂ) : (Sys.marks n B).Finite := by
  refine ((Finset.range n).finite_toSet.image fun i => B i 0).subset ?_
  rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by simpa using hi, rfl⟩

lemma CenterCoord.basins (h : CenterCoord) : CenterBasins := fun c n hc => by
  obtain ⟨B, hB⟩ := h c n hc
  exact ⟨B, fun i hi => ⟨⟨(hB.chart i hi).diff, (hB.chart i hi).inj', hB.img i hi, hB.zero i hi⟩,
      fun z hz => hB.dyn i hi z (ball_subset_closedBall hz)⟩⟩

/-- **At the center of `H⁻`** (Section 10.5): from the admissible length to the `W⁻`-length -/
lemma start_sat (hH : Cusp.HempelBound) (hco : CenterCoord) {c : ℂ} {n : ℕ} (hc : IsCycle c n 0 0)
    (ht : ∃ i, 0 < i ∧ i < n ∧ (closure (basin c 0) ∩ closure (basin c i)).Nonempty)
        {B : ℕ → ℂ → ℂ} (hB : Coord c n B) {Y : ℂ → ℂ → ℂ} {ϑ d : ℝ}
    {u : ℂ} (hu : ‖u‖ = 1) {x y : ℂ} {β : Path x y} (hβ : ∀ t, β t = bf Y c ϑ d (B 0) u t) {K : ℝ}
        (hK : 0 ≤ K)
    (h : ShortA (Sys.marks n B)ᶜ (Adm c n B) (Cusp.lam (Sys.marks n B)ᶜ) β K) :
    Cls (Sys.marks n B)ᶜ (ed (Sys.marks n B)) (bf Y c ϑ d (B 0) u) ((A0 + 8) * Real.exp (2 * K))
        := by
  have hn := hc.pos
  obtain ⟨γ, h1, h2, -, h3⟩ := h
  have hW0 : B 0 0 ∈ Sys.marks n B := ⟨0, hn, rfl⟩
  have H0 : RiemannMap (B 0) (basin c 0) 0 := ⟨(hB.chart 0 hn).diff, (hB.chart 0 hn).inj',
      hB.img 0 hn, hB.zero 0 hn⟩
  have hst : St (Sys.marks n B) 8 (γ.extend 0) := by
    have e : γ.extend 0 = B 0 (((1 / 2 : ℝ) : ℂ) * u) := by
      rw [γ.extend_zero, ← β.source, hβ, bf, ite_eq_left (by norm_num), Icc.coe_zero, mul_zero,
          rd_zero]
    rw [e]
    refine start_bound (hB.chart 0 hn).diff (hB.chart 0 hn).inj' hW0 ?_ ?_ (by
        rw [norm_mul, hu, norm_real]; norm_num)
    · rintro m hm ⟨i, hi, h4⟩
      by_cases hi0 : i = 0
      · subst hi0; exact (hB.chart 0 hn).inj' hm (mem_ball_self one_pos) h4
      · exact absurd ⟨0, mem_ball_self one_pos, h4.symm⟩ (disjoint_left.1 (hB.disj 0 hn i hi
          (Ne.symm hi0)) ⟨m, hm, rfl⟩)
    · obtain ⟨i, hi0, hin, h4⟩ := lemma_6_1a hco.basins hc ht
      rw [H0.rad_eq] at h4
      refine ⟨B i 0, ⟨i, hin, rfl⟩, fun h5 => ?_, by rw [hB.zero 0 hn,
          Function.iterate_zero, id, sub_zero, hB.zero i hin]; exact h4.le⟩
      exact disjoint_left.1 (hB.disj i hin 0 hn (by omega)) ⟨0, mem_ball_self one_pos, rfl⟩ ⟨0,
          mem_ball_self one_pos, h5.symm⟩
  exact (cls_iff β hβ).2 ⟨γ, h1, h2, W_length hH (marks_finite n B) ⟨_, hW0⟩ (by norm_num)
      h1 (fun t => extend_mem (U := (Sys.marks n B)ᶜ) h2.right t)
    hst hK h3⟩

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The passage from the center of `H⁻` to the center of `H`, for a pair in the basin of `0` -/

/-- number of half-disk steps: `J` with `2^{-J} ≤ 1/X` and `C^{J+1}` polynomial in `X` -/
lemma step_count (C : ℝ) (hC : 1 ≤ C) :
    ∃ (K : ℝ) (E : ℕ),
      1 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → ∃ J : ℕ, 1 / 2 ^ J ≤ 1 / X ∧ C ^ (J + 1) ≤ K * X ^ E :=
  by
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  have h2E : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  refine ⟨C * 2 ^ E, E, by nlinarith, fun X hX => ?_⟩
  have hex : ∃ j : ℕ, X ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt X (one_lt_two (α := ℝ)); exact ⟨j, hj.le⟩
  classical
  set J := Nat.find hex with hJ
  have h1 : X ≤ 2 ^ J := Nat.find_spec hex
  have h2 : (2 : ℝ) ^ J ≤ 2 * X :=
    by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, pow_zero]; linarith
    · have h3 := Nat.find_min hex (m := J - 1) (by omega)
      have h4 : (2 : ℝ) ^ J = 2 * 2 ^ (J - 1) := by rw [← pow_succ']; congr 1; omega
      rw [h4]; linarith [not_le.1 h3]
  refine ⟨J, one_div_le_one_div_of_le (by linarith) h1, ?_⟩
  calc
    C ^ (J + 1) = C * C ^ J := by ring
    _ ≤ C * (2 ^ E) ^ J := by gcongr
    _ = C * (2 ^ J) ^ E := by rw [← pow_mul, ← pow_mul, mul_comm E J]
    _ ≤ C * (2 * X) ^ E := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- composition of bounds that are polynomial in `N` -/
lemma poly_comp {a b N ℓ ℓ' ℓ'' : ℝ} {m m' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 1 ≤ N)
    (hℓ : 0 ≤ ℓ) (h1 : ℓ' ≤ a * N ^ m * (1 + ℓ))
    (h2 : ℓ'' ≤ b * N ^ m' * (1 + ℓ')) : ℓ'' ≤ (2 * a * b) * N ^ (m + m') * (1 + ℓ) := by
  have hm : 1 ≤ N ^ m := one_le_pow₀ hN
  have hm' : 1 ≤ N ^ m' := one_le_pow₀ hN
  have h3 : 1 ≤ a * N ^ m * (1 + ℓ) := by
    have h4 : 1 ≤ a * N ^ m := by nlinarith
    nlinarith
  calc ℓ'' ≤ b * N ^ m' * (1 + ℓ') := h2
    _ ≤ b * N ^ m' * (2 * (a * N ^ m * (1 + ℓ))) := by gcongr; linarith
    _ = _ := by rw [pow_add]; ring

/-- `0` is not in the basin of `∞` over the open disk -/
lemma G_zero {κ εF : ℝ} (hε : 0 < εF) (h41 : L41 κ εF) {ψ : ℂ → ℂ} {n : ℕ} (h : Comp κ ψ n)
    {μ : ℂ} (hμ : ‖μ‖ < 1) : Gr (ψ μ) 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (Gr_nonneg _ _)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  have h0 : 0 < εF / ((j + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have h1 := (h41 ψ n h (j + 2) μ (by omega) (by linarith)).1
  have h2 : ((2 : ℝ) ^ ((j + 2) * n))⁻¹ ≤ (1 / 2) ^ j := by
    rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
    have := h.n_pos; nlinarith
  linarith

lemma inj_disk {κ εF : ℝ} (hε : 0 < εF) (h41 : L41 κ εF) {ψ : ℂ → ℂ} {n : ℕ} (h : Comp κ ψ n)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    InjOn (fun i : ℕ => (f (ψ μ))^[i] 0) (Iio n) := by
  rcases eq_or_ne μ 0 with rfl | h0
  · have h1 := center_cycle h
    have h2 := Function.iterate_injOn_Iio_minimalPeriod (f := f (ψ 0)) (x := 0)
    rwa [h1.per] at h2
  · have h1 : 0 < εF / ((2 : ℕ) : ℝ) ^ 2 := by positivity
    refine ((h41 ψ n h 2 μ le_rfl (by linarith)).2 h0).mono fun i hi => ?_
    have := mem_Iio.1 hi; exact mem_Iic.2 (by omega)

lemma qr_nonneg (ρ : ℝ) : 0 ≤ qr ρ := Real.sqrt_nonneg _
lemma qr_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) : qr ρ ≤ 1 := by
  rw [qr]; exact Real.sqrt_le_one.2 (by rw [div_le_one (by linarith)]; linarith)

lemma marks_eq {c : ℂ} {n : ℕ} {B : ℕ → ℂ → ℂ} (hB : Coord c n B) : Sys.marks n B = Es c n := by
  ext z; constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, (hB.zero i hi).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, i.isLt, (hB.zero i i.isLt).symm⟩

/-- the constants of `pass` -/
lemma consts {CB CC CD CE CF KB KD εF N k ℓ ℓ₁ ℓ₃ : ℝ} {EB ED JB JD : ℕ} (hCB : 1 ≤ CB)
    (hCC : 1 ≤ CC) (_hCD : 1 ≤ CD) (hCE : 1 ≤ CE) (hCF : 1 ≤ CF) (hKB : 1 ≤ KB)
    (hKD : 1 ≤ KD) (_hε0 : 0 < εF) (hε1' : 1 ≤ (1 / εF) ^ ED) (hN1 : 1 ≤ N) (hk0 : 2 ≤ k)
    (hkN : k ≤ N) (hℓ : 0 ≤ ℓ) (h10 : 0 ≤ ℓ₁) (_h30 : 0 ≤ ℓ₃)
    (h11' : ℓ₁ ≤ (2 * CB) ^ JB * (1 + ℓ))
    (h31 : ℓ₃ ≤ CD ^ (JD + 1) * (1 + CC / (1 / (100 * k ^ 2)) ^ 4 * (1 + ℓ₁)))
    (hJB' : (2 * CB) ^ (JB + 1) ≤ KB * (10000 * N ^ 4) ^ EB)
    (hJD' : CD ^ (JD + 1) ≤ KD * (N ^ 2 / εF) ^ ED) :
    CF * (CE * (1 + ℓ₃)) ≤
      CF *
            (2 *
                (2 * (2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4))) *
                  (KD * (1 / εF) ^ ED)) *
              CE) *
          N ^ (4 * EB + 8 + 2 * ED + 0) *
        (1 + ℓ) :=
  by
  have b1 : ℓ₁ ≤ (KB * 10000 ^ EB) * N ^ (4 * EB) * (1 + ℓ) :=
    by
    refine h11'.trans ?_
    have h1 : (2 * CB) ^ JB ≤ (2 * CB) ^ (JB + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (10000 * N ^ 4) ^ EB = 10000 ^ EB * N ^ (4 * EB) := by rw [mul_pow, ← pow_mul]
    rw [h2] at hJB'
    have h3 := h1.trans hJB'
    calc
      _ ≤ KB * (10000 ^ EB * N ^ (4 * EB)) * (1 + ℓ) := by gcongr
      _ = _ := by ring
  have b2 :
    CC / (1 / (100 * k ^ 2)) ^ 4 * (1 + ℓ₁) ≤ (1 * (CC * 100 ^ 4)) * N ^ 8 * (1 + ℓ₁) :=
    by
    have h1 : CC / (1 / (100 * k ^ 2)) ^ 4 = CC * 100 ^ 4 * k ^ 8 := by field_simp
    rw [h1, one_mul]; gcongr
  have b3 :
    ℓ₃ ≤
      (KD * (1 / εF) ^ ED) * N ^ (2 * ED) * (1 + CC / (1 / (100 * k ^ 2)) ^ 4 * (1 + ℓ₁)) :=
    by
    refine h31.trans ?_
    have h2 : (N ^ 2 / εF) ^ ED = (1 / εF) ^ ED * N ^ (2 * ED) := by
      rw [div_eq_mul_one_div, mul_pow, ← pow_mul]; ring
    rw [h2] at hJD'
    calc
      _ ≤
          KD * ((1 / εF) ^ ED * N ^ (2 * ED)) *
            (1 + CC / (1 / (100 * k ^ 2)) ^ 4 * (1 + ℓ₁)) :=
        by gcongr
      _ = _ := by ring
  have b4 : CE * (1 + ℓ₃) ≤ CE * N ^ 0 * (1 + ℓ₃) := by rw [pow_zero, mul_one]
  have a1 : (1 : ℝ) ≤ KB * 10000 ^ EB := by
    have h1 : (1 : ℝ) ≤ 10000 ^ EB := one_le_pow₀ (by norm_num); nlinarith
  have a2 : (1 : ℝ) ≤ 1 * (CC * 100 ^ 4) := by nlinarith
  have a3 : (1 : ℝ) ≤ KD * (1 / εF) ^ ED := by nlinarith
  have e1 := poly_comp a1 a2 hN1 hℓ b1 b2
  have a4 : (1 : ℝ) ≤ 2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4)) := by nlinarith
  have e2 := poly_comp a4 a3 hN1 hℓ e1 b3
  have a5 :
    (1 : ℝ) ≤ 2 * (2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4))) * (KD * (1 / εF) ^ ED) :=
    by nlinarith
  have e3 := poly_comp a5 hCE hN1 hℓ e2 b4
  calc
    _ ≤
        CF *
          (2 * (2 * (2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4))) * (KD * (1 / εF) ^ ED)) *
                CE *
              N ^ (4 * EB + 8 + 2 * ED + 0) *
            (1 + ℓ)) :=
      mul_le_mul_of_nonneg_left e3 (by linarith)
    _ = _ := by ring
private lemma rs_half_le_of_small {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 400) :
    1 / 2 ≤ rs q := by
  have hq2 : q ^ 2 ≤ (1 / 400 : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq1 _
  rw [rs, div_le_div_iff₀ two_pos (by positivity)]
  nlinarith only [hq2]

private lemma parent_boundary_coordinate {ψp ψ a : ℂ → ℂ} {nm : ℕ} {ξ : ℂ}
    {Bp : ℂ → ℕ → ℂ → ℂ} {x : ℝ → ℂ} {q : ℝ}
    (hBp : Charts ψp nm a Bp)
    (hbdry : ∀ s ∈ Icc (-1 : ℝ) 1, x s ∈ frontier (basin (cc ψp ψ ξ s) 0))
    (hnm : 0 < nm) (hξ1 : ‖ξ‖ = 1) (hr1 : rs q < 1) (ρ : ℝ) :
    ∃ v : ℂ, 0 < ρ → ρ ≤ rs q → ‖v‖ = 1 ∧ x (-qr ρ) = Bp (ρ * ξ) 0 v := by
  by_cases h : 0 < ρ ∧ ρ ≤ rs q
  · obtain ⟨h1, h2⟩ := h
    have h3 : ρ < 1 := h2.trans_lt hr1
    have hn' : ‖(ρ : ℂ) * ξ‖ = ρ := by
      rw [norm_mul, hξ1, mul_one, norm_real, Real.norm_of_nonneg h1.le]
    have h4 := qr_le_one h1.le
    have h5 := hbdry (-qr ρ) ⟨by linarith only [h4], by linarith only [qr_nonneg ρ]⟩
    rw [cc_neg (qr_nonneg _), rs_qr h1 h3.le] at h5
    have hpos : 0 < ‖(ρ : ℂ) * ξ‖ := by rw [hn']; exact h1
    have hlt : ‖(ρ : ℂ) * ξ‖ < 1 := by rw [hn']; exact h3
    obtain ⟨v, hv⟩ := bdry_coord (hBp.chart _ hpos hlt 0 hnm) (hBp.img _ hpos hlt 0 hnm) h5
    exact ⟨v, fun _ _ => hv⟩
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

private lemma parent_marks_eq {ψp a : ℂ → ℂ} {nm : ℕ} {Bp : ℂ → ℕ → ℂ → ℂ}
    {B₀ : ℕ → ℂ → ℂ} (hBp : Charts ψp nm a Bp) (hB₀ : Coord (ψp 0) nm B₀) :
    Sys.marks nm B₀ = pts (cy ψp a nm) 0 := by
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp only [cy, hBp.a_zero]; exact (hB₀.zero i hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, by simp only [cy, hBp.a_zero]; exact (hB₀.zero i i.isLt).symm⟩

private lemma parent_step_gap {k N q : ℝ} (hk : 2 ≤ k) (hkN : k ≤ N)
    (hq : q = 1 / (100 * k ^ 2)) : 1 / (10000 * N ^ 4) ≤ 1 - rs q := by
  have hk0 : 0 < k := zero_lt_two.trans_le hk
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_iff₀ (by positivity)]
    have hsq : (2 : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ zero_le_two hk _
    nlinarith only [hsq]
  have h1 : 1 / (10000 * N ^ 4) ≤ q ^ 2 := by
    rw [hq, div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have : k ^ 4 ≤ N ^ 4 := pow_le_pow_left₀ (by positivity) hkN _
    nlinarith only [this]
  have h2 : 1 - rs q = 2 * q ^ 2 / (1 + q ^ 2) := by rw [rs]; field_simp; ring
  refine h1.trans ?_
  rw [h2, le_div_iff₀ (by positivity)]
  have hsq : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg q)]

private lemma scale_depth_bound {k n : ℕ} {d g : ℝ}
    (hdepth : (k : ℝ) + d ≤ n) (hg : g < ((2 : ℝ) ^ n)⁻¹) :
    2 ^ k * g < (2 : ℝ) ^ (-d) := by
  refine (mul_lt_mul_of_pos_left hg (by positivity)).trans_le ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hdepth])

/-- **Section 10.5 for a pair in the basin of `0`**: a bound `ℓ₀` for the `W⁻`-length at the
center of `H⁻` gives a bound at the center of `H` that is
polynomial in `N_* = k + ⌈d/n₋⌉ + 3`. The constants `K`, `E` depend only on `κ` and `ε_F` of Lemma
4.1. -/
theorem pass (hQ : QSmall) (hM : MotionExt) (hD : QcDisk) {κ εF : ℝ} (hκ : 0 < κ) (hε0 : 0 < εF)
    (hεκ : εF ≤ κ) (hε1 : εF ≤ 1 / 2) (h41 : L41 κ εF) :
    ∃ (K : ℝ) (E : ℕ), 1 ≤ K ∧ ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ),
        2 ≤ k → Comp κ ψp nm → Comp κ ψ (k * nm) →
    IsPrimitiveRoot ξ k → ψ 1 = ψp ξ → ∀ ap Bp a B, Charts ψp nm ap Bp → Charts ψ (k * nm)
        a B → ∀ B₀, Coord (ψp 0) nm B₀ → ∀ B₁, Coord (ψ 0) (k * nm) B₁ →
    ∀ (ϑ : ℝ) (x : ℝ → ℂ) (Φ₀ : ℂ → ℂ) (vs : ℝ), Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs → ∀ (d : ℝ)
        (u₀ u₁ : ℂ), 0 ≤ d → ‖u₀‖ = 1 → ‖u₁‖ = 1 →
    Lands Y (ψp 0) ϑ (B₀ 0 u₀) → Lands Y (ψ 0) ϑ (B₁ 0 u₁) → ∀ ℓ : ℝ, 0 ≤ ℓ →
      Cls (Sys.marks nm B₀)ᶜ (ed (Sys.marks nm B₀)) (bf Y (ψp 0) ϑ d (B₀ 0) u₀) ℓ →
      ∃ (y y' : ℂ) (β : Path y y'), (∀ t, β t = bf Y (ψ 0) ϑ d (B₁ 0) u₁ t) ∧
        ShortA (Sys.marks (k * nm) B₁)ᶜ (Adm (ψ 0) (k * nm) B₁) (Cusp.lam (Sys.marks (k * nm)
            B₁)ᶜ) β
          (K * ((k + ⌈d / nm⌉₊ + 3 : ℕ) : ℝ) ^ E * (1 + ℓ)) := by
  obtain ⟨CB, hCB, sB⟩ := stage_B hQ hM hD
  obtain ⟨CC, hCC, sC⟩ := stage_C
  obtain ⟨CD, hCD, sD⟩ := stage_D hQ hM
  obtain ⟨CE, hCE, sE⟩ := stage_E hQ hM hD
  obtain ⟨CF, hCF, sF⟩ := finish
  obtain ⟨KB, EB, hKB, cB⟩ := step_count (2 * CB) (by linarith)
  obtain ⟨KD, ED, hKD, cD⟩ := step_count CD hCD
  have hε1' : 1 ≤ (1 / εF) ^ ED := one_le_pow₀ (by rw [le_div_iff₀ hε0]; linarith)
  refine ⟨CF * (2 * (2 * (2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4))) * (KD * (1 / εF) ^ ED))
      * CE), 4 * EB + 8 + 2 * ED + 0, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 10000 ^ EB := one_le_pow₀ (by norm_num)
    have h2 : 1 ≤ KB * 10000 ^ EB := by nlinarith
    have h3 : 1 ≤ CC * 100 ^ 4 := by nlinarith
    have h4 : 1 ≤ KD * (1 / εF) ^ ED := by nlinarith
    have h5 : 1 ≤ 2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4)) := by nlinarith
    have h6 : 1 ≤ 2 * (2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4))) * (KD * (1 / εF) ^ ED) :=
        by nlinarith
    have h7 : 1 ≤ 2 * (2 * (2 * (KB * 10000 ^ EB) * (1 * (CC * 100 ^ 4))) * (KD * (1 / εF) ^ ED))
        * CE := by nlinarith
    nlinarith
  intro Y hY ψp ψ nm k ξ hk hcp hcs hξ h11 ap Bp a B hBp hB B₀ hB₀ B₁ hB₁ ϑ x Φ₀ vs F d u₀ u₁ hd
      hu₀ hu₁ hl₀ hl₁ ℓ hℓ hS
  have hnm : 0 < nm := hcp.n_pos
  have hn : 0 < k * nm := by positivity
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnm0 : (0 : ℝ) < nm := by exact_mod_cast hnm
  set N : ℕ := k + ⌈d / nm⌉₊ + 3 with hN
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hGp : ∀ μ : ℂ, ‖μ‖ < 1 → Gr (ψp μ) 0 = 0 := fun μ hμ => G_zero hε0 h41 hcp hμ
  have hGs : ∀ μ : ℂ, ‖μ‖ < 1 → Gr (ψ μ) 0 = 0 := fun μ hμ => G_zero hε0 h41 hcs hμ
  set q : ℝ := 1 / (100 * (k : ℝ) ^ 2) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 400 := by rw [hq]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hq1' : q < 1 := by linarith
  have hqI : q ∈ Ioc 0 q := ⟨hq0, le_rfl⟩
  have hs1I : s1 ∈ Ioc 0 s1 := ⟨s1_pos, le_rfl⟩
  obtain ⟨hr0, hr1⟩ := rs_mem hq0 hq1'
  obtain ⟨w, u, hw0, hwq, P⟩ := F.pre_neg hY hBp hnm hk hξ
  obtain ⟨u', P'⟩ := F.pre_pos hY h11 hB hn
  have P := P d
  have P' := P' d
  -- to the parameter `-s₀`
  choose uB huB using fun ρ => parent_boundary_coordinate hBp F.bdry hnm hξ1 hr1 ρ
  have hW0 := parent_marks_eq hBp hB₀
  rw [hW0] at hS
  obtain ⟨JB, hJB, hJB'⟩ := cB (10000 * (N : ℝ) ^ 4)
    (by have : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1; linarith)
  have hJ1 : 1 / 2 ^ JB ≤ 1 - rs q := hJB.trans (parent_step_gap hk0 hkN hq)
  obtain ⟨ℓ₁, h10, h11', h12⟩ := sB Y hY κ ψp nm hκ hcp hGp ap Bp hBp B₀ hB₀ ξ hξ1 (rs q)
      ϑ d uB u₀ hr0 hr1 hu₀ hl₀ (fun ρ h1 h2 => by
    obtain ⟨h3, h4⟩ := huB ρ h1 h2
    refine ⟨h3, ?_⟩
    have h5 : qr ρ ≤ 1 := qr_le_one h1.le
    have h6 : 0 ≤ qr ρ := qr_nonneg _
    have h7 := F.land (-qr ρ) ⟨by linarith, by linarith⟩
    rwa [cc_neg h6, rs_qr h1 (by linarith), h4] at h7) JB hJ1 ℓ hℓ hS
  -- the coordinate of the landing point
  have huq : uB (rs q) = u q := by
    obtain ⟨h1, h2⟩ := huB (rs q) hr0 le_rfl
    rw [qr_rs hq0.le] at h2
    exact (P.chart q hqI).inj (mem_closedBall_zero_iff.2 h1.le) (mem_closedBall_zero_iff.2
        (P.u_norm q hqI).le) (h2.symm.trans (P.xu q hqI))
  rw [huq] at h12
  have hlq : Lands Y (ψp (rs q * ξ)) ϑ (Bp (rs q * ξ) 0 (u q)) := by
    have h7 := F.land (-q) ⟨by linarith, by linarith⟩
    have h8 : x (-q) = Bp (rs q * ξ) 0 (u q) := P.xu q hqI
    rwa [cc_neg hq0.le, h8] at h7
  obtain ⟨hL1, hL2, hL3⟩ := P.log_w (q := q) ⟨hq0.le, le_rfl⟩
  have h13 := sC Y hY ψp nm ap Bp hnm hBp k ξ q hk hξ hq0 le_rfl (hGp _ (by
    rw [norm_mul, hξ1, mul_one, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1))
    ϑ d (u q) (Complex.log (w q)) (thq (fun q => chi q ξ⁻¹) u q) (P.u_norm q hqI) hlq (by rw [hL1,
        hwq q hqI]) hL3 (P.exp_thq hqI) (P.thq_abs hqI) ℓ₁ h10 h12
  -- through the root
  obtain ⟨δ, δ', ϖ, ϖ', hϖ, S, S'⟩ := F.sides P P'
  have hNN : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  set ε : ℝ := εF / (N : ℝ) ^ 2 with hε
  have hεp : 0 < ε := by positivity
  have hεF : ε ≤ εF := div_le_self hε0.le hNN
  obtain ⟨JD, hJD, hJD'⟩ := cD ((N : ℝ) ^ 2 / εF) (by rw [le_div_iff₀ hε0]; linarith)
  have hJ2 : 1 / 2 ^ JD ≤ ε := by rw [one_div_div] at hJD; exact hJD
  have hNn : ((k * nm : ℕ) : ℝ) + d ≤ ((N * nm : ℕ) : ℝ) := by
    have h1 : d / nm ≤ ⌈d / nm⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hnm0] at h1
    rw [hN]; push_cast; nlinarith
  have hheight := fun g hg => scale_depth_bound hNn (g := g) hg
  have hkn : k ≤ N := Nat.cast_le.1 hkN
  have hN2 : 2 ≤ N := hk.trans hkn
  have hkN' : k * nm ≤ N * nm := Nat.mul_le_mul_right _ hkn
  have hkN'' : N * nm ≤ N * (k * nm) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (zero_lt_two.trans_le hk))
  have hrsq : 1 / 2 ≤ rs q := rs_half_le_of_small hq0.le hq1
  have hxi : ∀ μ : ℂ, ‖μ * ξ‖ = ‖μ‖ := fun μ => by rw [norm_mul, hξ1, mul_one]
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξ1]; exact one_pos)
  have hΦ : Phq (fun q => Bp (rs q * ξ) 0) Φ₀ 0 = Phq (fun q => B (rs q) 0) Φ₀ 0 := by
    funext v; rw [Phq, Phq, ite_eq_left le_rfl, ite_eq_left le_rfl]
  have hL0 : (fun q => Complex.log (w q)) 0 = (fun q : ℝ => Complex.log (((1 - q ^ 2)
      / (3 + q ^ 2) : ℝ) : ℂ)) 0 := by
    change Complex.log (w 0) = Complex.log (((1 - (0 : ℝ) ^ 2) / (3 + (0 : ℝ) ^ 2) : ℝ) : ℂ)
    rw [hw0]; congr 1; push_cast; norm_num
  have hx0 : (fun q => x (-q)) 0 = x 0 := by change x (-0) = x 0; rw [neg_zero]
  obtain ⟨ℓ₃, h30, h31, h32⟩ := sD Y hY (fun μ => ψp (μ * ξ)) ψ ε (k * nm) ϑ d hn hεp (hεF.trans
      hε1) (by show ψp (1 * ξ) = ψ 1; rw [one_mul, h11])
    (fun μ hμ => ⟨DifferentiableAt.comp (g := ψp) (f := fun μ => μ * ξ) μ (hcp.analytic (by
        rw [hxi]; linarith)).differentiableAt (by fun_prop),
      (hcs.analytic (by linarith)).differentiableAt⟩)
    (fun μ h0 hμ => by
      have g1 := h41 ψp nm hcp N (μ * ξ) hN2 (by rw [hxi]; exact hμ)
      have g2 := h41 ψ (k * nm) hcs N μ hN2 hμ
      refine ⟨(g1.2 (mul_ne_zero h0 hξ0)).mono (Iic_subset_Iic.2 hkN'), (g2.2 h0).mono
          (Iic_subset_Iic.2 (hkN'.trans hkN'')), hheight _ g1.1,
        hheight _ (g2.1.trans_le (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hkN'')))⟩)
    q s1 δ δ' (fun q => Bp (rs q * ξ) 0) (Phq (fun q => Bp (rs q * ξ) 0) Φ₀) (fun q => B (rs q) 0)
        (Phq (fun q => B (rs q) 0) Φ₀)
    (fun q => Complex.log (w q)) (fun q => Complex.log (((1 - q ^ 2) / (3 + q ^ 2) : ℝ) : ℂ))
        (thq (fun q => chi q ξ⁻¹) u) (thq (fun _ => 1) u') ϖ ϖ' u
    (fun q => x (-q)) u' x hrsq (by rw [rs_s1]) S S' hΦ hL0 hϖ hx0 JD hJ2 _
    (by positivity) h13
  -- to the center of `H`
  have hls : Lands Y (ψ (rs s1)) ϑ (B (rs s1) 0 (u' s1)) := by
    have h7 := F.land s1 ⟨by linarith [s1_pos], s1_lt.le⟩
    have h8 : x s1 = B (rs s1) 0 (u' s1) := P'.xu s1 hs1I
    rwa [cc_pos h11 s1_pos.le, h8] at h7
  have h41' := sE Y hY κ ψ (k * nm) hκ hcs hGs (fun μ hμ => inj_disk hε0 h41 hcs hμ)
      a B hB B₁ hB₁ ϑ d (thq (fun _ => 1) u' s1) (u' s1) u₁
    (P'.u_norm s1 hs1I) hu₁ hls hl₁ (P'.exp_thq hs1I) (P'.thq_abs hs1I) ℓ₃ h30 h32
  rw [← marks_eq hB₁] at h41'
  obtain ⟨y, y', β, hβ, h5⟩ := sF Y hY (ψ 0) (k * nm) hn (hGs 0 (by simp)) B₁ hB₁ ϑ d u₁ hd hu₁
      hl₁ _ (by positivity) h41'
  refine ⟨y, y', β, hβ, ?_⟩
  obtain ⟨γ, k1, k2, k3, k4⟩ := h5
  refine ⟨γ, k1, k2, k3, k4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  -- the constants
  exact consts hCB hCC hCD hCE hCF hKB hKD hε0 hε1' hN1 hk0 hkN hℓ h10 h30 h11' h31 hJB' hJD'

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## "Homotopies lift, admissibility pulls back" (Section 10.1): one backward step -/

/-- the density of `X` at `z` is at most the pulled back density, if `f⁻¹(X) ⊆ X` and the critical
value is not in `X` -/
lemma lam_pull {X : Set ℂ} (hX : IsOpen X) {c : ℂ} (hc : c ∉ X) (hsub : ∀ w, f c w ∈ X → w ∈ X)
    {z : ℂ} (hz : f c z ∈ X) :
    Cusp.lam X z ≤ 2 * ‖z‖ * Cusp.lam X (f c z) := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hc (by simpa [f] using hz)
  have hzp : 0 < 2 * ‖z‖ := by have := norm_pos_iff.2 hz0; positivity
  rw [← div_le_iff₀' hzp]
  refine le_csInf (Cusp.lam_nonempty hX hz) ?_
  rintro _ ⟨h, h1, h2, h3, h4, rfl⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ t ∈ ball (0 : ℂ) 1, h t - c ≠ 0 := fun t ht h5 => hc
    (by rw [← sub_eq_zero.1 h5]; exact h2 ht)
  obtain ⟨l, hl0, hl, hle⟩ := Koebe.exists_log (h1.sub_const c) hne
  -- the square root with the value `z` at `0`
  set k : ℂ → ℂ := fun t => z * exp (l t / 2) with hk
  have hld : DifferentiableOn ℂ l (ball 0 1) := fun t ht => (hl t
      ht).differentiableAt.differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (hld.div_const 2).cexp.const_mul z
  have hk00 : k 0 = z := by simp only [hk, hl0, zero_div, Complex.exp_zero, mul_one]
  have hz2 : h 0 - c = z ^ 2 := by rw [h3, f]; ring
  have hks : ∀ t ∈ ball (0 : ℂ) 1, f c (k t) = h t := fun t ht => by
    have e1 : exp (l t / 2) ^ 2 = exp (l t) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [f]; simp only [hk]
    rw [mul_pow, e1, hle t ht, hz2, mul_div_cancel₀ _ (pow_ne_zero 2 hz0)]; ring
  have hder : 2 * z * deriv k 0 = deriv h 0 := by
    have g1 : HasDerivAt k (deriv k 0) 0 := (hkd.differentiableAt (isOpen_ball.mem_nhds
        h00)).hasDerivAt
    have g2 := (g1.pow 2).add_const c
    have g3 : HasDerivAt h (((2 : ℕ) : ℂ) * (k 0) ^ (2 - 1) * deriv k 0) 0 := by
      refine g2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h00] with t ht
      exact (hks t ht).symm
    rw [g3.deriv, hk00]; norm_num
  have hk0 : deriv k 0 ≠ 0 := fun h5 => h4 (by rw [← hder, h5, mul_zero])
  have h5 : Cusp.lam X z ≤ 2 / ‖deriv k 0‖ :=
    csInf_le (Cusp.lam_bdd _ _) ⟨_, hkd, fun t ht => hsub _ (by rw [hks t ht]; exact h2 ht), hk00,
        hk0, rfl⟩
  rw [div_le_iff₀' hzp]
  refine h5.trans (le_of_eq ?_)
  rw [← hder, norm_mul, norm_mul, Complex.norm_two]
  have := norm_pos_iff.2 hk0; have := norm_pos_iff.2 hz0
  field_simp

/-- lifting of a homotopy under `f` -/
lemma lift_hom {X : Set ℂ} {c : ℂ} (hc : c ∉ X) (hsub : ∀ w, f c w ∈ X → w ∈ X) {x y x' y' : ℂ}
    {γ : Path x y} {γ' δ' : Path x' y'}
    (h : ∀ t, γ' t = f c (γ t)) (hH : HomIn X γ' δ') : ∃ δ : Path x y, (∀ t, f c (δ t) = δ' t)
        ∧ HomIn X γ δ := by
  obtain ⟨F, hF⟩ := hH
  have cov := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  have hne : ∀ p, F p - c ≠ 0 := fun p h5 => hc (by rw [← sub_eq_zero.1 h5]; exact hF p)
  have hγ0 : ∀ t, γ t ≠ 0 := fun t h5 => by
    have h6 := hne (0, t)
    rw [F.apply_zero] at h6
    refine h6 ?_
    change γ' t - c = 0
    rw [h, h5, f]; ring
  let H : C(I × I, {x : ℂ // x ≠ 0}) := ⟨fun p => ⟨F p - c, hne p⟩, by fun_prop⟩
  let g : C(I, {x : ℂ // x ≠ 0}) := ⟨fun t => ⟨γ t, hγ0 t⟩, by fun_prop⟩
  have H0 : ∀ a, H (0, a) = (fun x : {x : ℂ // x ≠ 0} => (⟨x ^ 2, pow_ne_zero 2 x.property⟩
      : {x : ℂ // x ≠ 0})) (g a) := fun a => by
    ext; change F (0, a) - c = γ a ^ 2
    rw [F.apply_zero]; change γ' a - c = _; rw [h, f]; ring
  let G := cov.liftHomotopy H g H0
  have hG : ∀ p, ((G p : {x : ℂ // x ≠ 0}) : ℂ) ^ 2 = F p - c := fun p => by
    have := congrFun (cov.liftHomotopy_lifts H g H0) p
    exact congrArg Subtype.val this
  have hG0 : ∀ a, ((G (0, a) : {x : ℂ // x ≠ 0}) : ℂ) = γ a := fun a => congrArg Subtype.val
      (cov.liftHomotopy_zero H g H0 a)
  have hend : ∀ a : I, (∀ s, F (s, a) = F (0, a)) → ∀ s, ((G (s, a) : {x : ℂ // x ≠ 0}) : ℂ) =
      γ a := fun a ha s => by
    have h1 : Continuous fun s : I => G (s, a) := G.continuous.comp (by fun_prop)
    have h2 := cov.const_of_comp h1 (fun s s' => by
      ext; change ((G (s, a) : {x : ℂ // x ≠ 0}) : ℂ) ^ 2 = ((G (s', a) : {x : ℂ // x ≠ 0}) : ℂ) ^ 2
      rw [hG, hG, ha s, ha s']) s 0
    rw [h2]; exact hG0 a
  have e0 : ∀ s, ((G (s, 0) : {x : ℂ // x ≠ 0}) : ℂ) = x := fun s => by rw [hend 0 (fun s => by rw
      [F.source, F.source]) s, γ.source]
  have e1 : ∀ s, ((G (s, 1) : {x : ℂ // x ≠ 0}) : ℂ) = y := fun s => by rw [hend 1 (fun s => by rw
      [F.target, F.target]) s, γ.target]
  have hfG : ∀ p, f c (G p : {x : ℂ // x ≠ 0}) = F p := fun p => by rw [f, hG]; ring
  refine ⟨⟨⟨fun t => ((G (1, t) : {x : ℂ // x ≠ 0}) : ℂ), by fun_prop⟩, e0 1, e1 1⟩, fun t => ?_,
      ?_⟩
  · change f c (G (1, t) : {x : ℂ // x ≠ 0}) = _
    rw [hfG, F.apply_one]; rfl
  · exact HomIn.of_family (fun p => ((G p : {x : ℂ // x ≠ 0}) : ℂ)) (by fun_prop)
      hG0 (fun t => rfl) e0 e1 fun p => hsub _ (by rw [hfG]; exact hF p)

/-- **one backward step**: a short admissible representative lifts -/
lemma pull_step {X A A' : Set ℂ} (hX : IsOpen X) {c : ℂ} (hc : c ∉ X)
    (hsub : ∀ w, f c w ∈ X → w ∈ X) (hA : ∀ w, f c w ∈ A' → w ∈ A) {x y x' y' : ℂ}
    {γ : Path x y} {γ' : Path x' y'} (h : ∀ t, γ' t = f c (γ t)) {ℓ : ℝ}
    (hs : ShortA X A' (Cusp.lam X) γ' ℓ) : ShortA X A (Cusp.lam X) γ ℓ :=
  by
  obtain ⟨δ', h1, h2, h3, h4⟩ := hs
  obtain ⟨δ, hδ, hH⟩ := lift_hom hc hsub h h2
  have hfd : ∀ w, HasStrictDerivAt (f c) (2 * w) w := fun w =>
    by
    have h5 := ((hasStrictDerivAt_id w).pow 2).add_const c
    have h6 : ((2 : ℕ) : ℂ) * id w ^ (2 - 1) * 1 = 2 * w := by simp
    rw [h6] at h5; exact h5
  have he : ∀ t, f c (δ.extend t) = δ'.extend t := fun t => hδ _
  have hX' : ∀ t, δ'.extend t ∈ X := fun t => extend_mem (U := X) h2.right t
  have hd0 : ∀ t, δ.extend t ≠ 0 := fun t h5 =>
    hc (by have := hX' t; rw [← he, h5] at this; simpa [f] using this)
  have hl : LocallyLipschitz δ.extend := fun t =>
    by
    have h5 : (2 : ℂ) * δ.extend t ≠ 0 := mul_ne_zero two_ne_zero (hd0 t)
    have hst := hfd (δ.extend t)
    set g := hst.localInverse (f c) _ _ h5
    have hg := hst.to_localInverse h5
    obtain ⟨K, s, hs, hL⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
    obtain ⟨K', s', hs', hL'⟩ := h1 t
    have hinv : ∀ᶠ w in 𝓝 (δ.extend t), g (f c w) = w :=
      (hst.hasStrictFDerivAt_equiv h5).eventually_left_inverse
    refine
      ⟨K * K', s' ∩ δ'.extend ⁻¹' s ∩ δ.extend ⁻¹' {w | g (f c w) = w},
        inter_mem
          (inter_mem hs'
            (h1.continuous.continuousAt.preimage_mem_nhds (by rw [← he]; exact hs)))
          (δ.continuous_extend.continuousAt.preimage_mem_nhds hinv),
        ?_⟩
    have h6 :
      LipschitzOnWith (K * K') (g ∘ δ'.extend)
        (s' ∩ δ'.extend ⁻¹' s ∩ δ.extend ⁻¹' {w | g (f c w) = w}) :=
      hL.comp (hL'.mono fun r hr => hr.1.1) fun r hr => hr.1.2
    have h7 :
      ∀ r ∈ s' ∩ δ'.extend ⁻¹' s ∩ δ.extend ⁻¹' {w | g (f c w) = w},
        δ.extend r = (g ∘ δ'.extend) r :=
      fun r hr => by
      have : g (f c (δ.extend r)) = δ.extend r := hr.2
      rw [Function.comp, ← he, this]
    intro r hr r' hr'
    rw [h7 r hr, h7 r' hr']; exact h6 hr hr'
  refine ⟨δ, hl, hH, fun t => hA _ (by rw [hδ]; exact h3 t), le_trans ?_ h4⟩
  unfold len
  refine setLIntegral_mono_ae' measurableSet_Icc ?_
  filter_upwards [ae_diff hl] with t ht _
  have h5 : HasDerivAt δ'.extend (deriv δ.extend t • (2 * δ.extend t)) t :=
    by
    have h6 := (hfd (δ.extend t)).hasDerivAt.scomp t ht.hasDerivAt
    have h7 : f c ∘ δ.extend = δ'.extend := funext he
    rwa [h7] at h6
  have h6 := lam_pull hX hc hsub (z := δ.extend t) (by rw [he]; exact hX' t)
  rw [he] at h6
  rw [h5.deriv, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Cusp.lam_nonneg _ _), ←
    ENNReal.ofReal_mul (Cusp.lam_nonneg _ _), norm_smul, norm_mul, Complex.norm_two]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ 2 * ‖δ.extend t‖ * Cusp.lam X (δ'.extend t) * ‖deriv δ.extend t‖ := by gcongr
    _ = _ := by ring

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## Pairs and their lengths at a center (Definition 9.1) -/

/-- `(i, φ, ϑ)` is a **pair** (Definition 9.1): `φ ≠ 0` (modulo 1) is periodic under doubling, and
the internal ray of angle `φ` in `D_i`
and the external ray of angle `ϑ` land at the same point; the internal ray lands at
`B_i(e^{2πiφ})`. -/
structure IsPair (Y : ℂ → ℂ → ℂ) (c : ℂ) (n : ℕ) (B : ℕ → ℂ → ℂ) (i : ℕ) (φ ϑ : ℝ) : Prop where
  lt : i < n
  ne : ∀ m : ℤ, φ ≠ m
  per : ∃ l : ℕ, 0 < l ∧ ∃ m : ℤ, 2 ^ l * φ - φ = m
  land : Lands Y c ϑ (B i (uc φ))

/-- **the pair `(i, φ, ϑ)` has length at most `K` at depth `d`**, `l(d) ≤ K` (Definition 9.1):
`l(d)` is the infimum of the hyperbolic
lengths in `X = ℂ \ W` of the admissible paths that are homotopic in `X`, with fixed endpoints, to
the path `bf` of the pair (the internal ray
from internal modulus `1/2`, then the external ray to depth `d`). The paths are locally Lipschitz,
which does not change the infimum. -/
def LenLE (Y : ℂ → ℂ → ℂ) (c : ℂ) (n : ℕ) (B : ℕ → ℂ → ℂ) (i : ℕ) (φ ϑ d K : ℝ) : Prop :=
  ∀ K' > K, ∃ (x y : ℂ) (β : Path x y), (∀ t, β t = bf Y c ϑ d (B i) (uc φ) t) ∧
    ShortA (Sys.marks n B)ᶜ (Adm c n B) (Cusp.lam (Sys.marks n B)ᶜ) β K'

lemma LenLE.mono {Y : ℂ → ℂ → ℂ} {c : ℂ} {n : ℕ} {B : ℕ → ℂ → ℂ} {i : ℕ} {φ ϑ d K K' : ℝ}
    (h : LenLE Y c n B i φ ϑ d K) (hK : K ≤ K') :
    LenLE Y c n B i φ ϑ d K' := fun K'' h' => h K'' (hK.trans_lt h')

/-- at the center `c` every pair has length at most `K` at depth `d` -/
def Bound (Y : ℂ → ℂ → ℂ) (c : ℂ) (n : ℕ) (d K : ℝ) : Prop := ∀ B, Coord c n B → ∀ i φ ϑ,
    IsPair Y c n B i φ ϑ → LenLE Y c n B i φ ϑ d K

lemma Bound.mono {Y : ℂ → ℂ → ℂ} {c : ℂ} {n : ℕ} {d K K' : ℝ} (h : Bound Y c n d K) (hK : K ≤ K')
    : Bound Y c n d K' :=
  fun B hc i φ ϑ hp => (h B hc i φ ϑ hp).mono hK

/-- the number of steps `j` of Lemma 10.1 from phase `i` to phase `0` -/
def js (n i : ℕ) : ℕ := if i = 0 then 0 else n - i

/-! ## The forward steps -/

lemma uc_double (ϑ : ℝ) : uc ϑ ^ 2 = uc (2 * ϑ) := by
  rw [uc, uc, ← exp_natCast_mul]; congr 1; push_cast; ring

lemma wd_sq (ϑ d : ℝ) : wd ϑ d ^ 2 = wd (2 * ϑ) (d - 1) := by
  rw [wd, wd, mul_pow, uc_double, ← ofReal_pow, ← Real.exp_natCast_mul]
  congr 4
  rw [show -(d - 1) = -d + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]; push_cast; ring

variable {Y : ℂ → ℂ → ℂ} {c : ℂ} {n : ℕ} {B : ℕ → ℂ → ℂ}

lemma f_ray (hY : Ext Y) (h0 : Gr c 0 = 0) (ϑ d : ℝ) : f c (ray Y c ϑ d) = ray Y c (2 * ϑ) (d - 1)
    := by
  rw [ray, hY.dyn _ _ (one_lt_wd ϑ d) (by rw [h0]; exact Real.log_pos (one_lt_wd ϑ d)), wd_sq, ray]

lemma Lands.f (hY : Ext Y) (h0 : Gr c 0 = 0) {ϑ : ℝ} {x : ℂ} (h : Lands Y c ϑ x) : Lands Y c (2 *
    ϑ) (f c x) := by
  have h1 := ((differentiable_f c).continuous.tendsto x).comp h
  have h2 : Tendsto (fun d : ℝ => d + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine (h1.comp h2).congr fun d => ?_
  simp only [Function.comp]
  rw [f_ray hY h0]; congr 1; ring

/-- `f` on the path of a pair, away from the step of degree two -/
lemma f_bf (hY : Ext Y) (h0 : Gr c 0 = 0) (hB : Coord c n B) {i : ℕ} (hi : i < n) (hi0 : i ≠ 0)
    (ϑ d : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (t : I) :
    f c (bf Y c ϑ d (B i) u t) = bf Y c (2 * ϑ) (d - 1) (B ((i + 1) % n)) u t := by
  have hd : ∀ b ∈ closedBall (0 : ℂ) 1, f c (B i b) = B ((i + 1) % n) b := fun b hb => by rw
      [hB.dyn i hi b hb, ite_eq_right hi0]
  rw [bf, bf]
  split_ifs with ht
  · exact hd _ (rd_mem (by norm_num) (by norm_num) hu ⟨2 * t, by linarith [t.property.1],
        by linarith⟩)
  · rw [rfun, rfun]
    split_ifs with ht'
    · exact hd _ (mem_closedBall_zero_iff.2 hu.le)
    · rw [f_ray hY h0]; congr 1; ring

lemma c_mem_marks (hB : Coord c n B) (hc : IsCycle c n 0 0) : c ∈ Sys.marks n B := by
  have hn := hc.pos
  refine ⟨1 % n, Nat.mod_lt _ hn, ?_⟩
  rw [hB.zero _ (Nat.mod_lt _ hn)]
  have h1 : (f c)^[1] 0 = c := by simp [f]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h, h1]
  · have hn1 : n = 1 := by omega
    subst hn1
    have := hc.fix
    rw [h1] at this
    rw [Nat.mod_self, Function.iterate_zero, id, this]

lemma f_marks (hB : Coord c n B) {z : ℂ} (hz : z ∈ Sys.marks n B) : f c z ∈ Sys.marks n B := by
  obtain ⟨i, hi, rfl⟩ := hz
  have hn : 0 < n := by omega
  refine ⟨(i + 1) % n, Nat.mod_lt _ hn, ?_⟩
  rw [hB.dyn i hi 0 (by simp)]
  split_ifs <;> simp

lemma f_adm (hB : Coord c n B) {z : ℂ} (hz : f c z ∈ Adm c n B) : z ∈ Adm c n B := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, fun i hi b hb he => ?_⟩
  · rw [Gr_f] at h1; linarith [Gr_nonneg c z]
  · have hn : 0 < n := by omega
    have h3 := hB.dyn i hi b (mem_closedBall_zero_iff.2 (by linarith))
    rw [he] at h3
    refine h2 _ (Nat.mod_lt _ hn) _ ?_ h3.symm
    split_ifs
    · rw [norm_pow]; nlinarith [norm_nonneg b]
    · exact hb

/-- "A bound for the image at depth `d'` pulls back unchanged to the pair at depth `d`": one step -/
lemma LenLE.step (hY : Ext Y) (h0 : Gr c 0 = 0) (hc : IsCycle c n 0 0) (hB : Coord c n B) {i : ℕ}
    (hi : i < n) (hi0 : i ≠ 0) {φ ϑ d K : ℝ}
    (hl : Lands Y c ϑ (B i (uc φ))) (h : LenLE Y c n B ((i + 1) % n) φ (2 * ϑ) (d - 1) K)
        : LenLE Y c n B i φ ϑ d K := by
  intro K' hK'
  obtain ⟨x', y', β', h1, h2⟩ := h K' hK'
  let β : Path (B i ((1 / 2 : ℝ) * uc φ)) (ray Y c ϑ d) := ((hB.chart i hi).rad (q := 1 / 2)
      (by norm_num) (by norm_num) (norm_uc φ)).trans (rpath hY h0 hl d)
  have hβ : ∀ t, β t = bf Y c ϑ d (B i) (uc φ) t := fun t => by
    change ((((hB.chart i hi).rad (q := 1 / 2) (by norm_num) (by norm_num) (norm_uc φ)).trans
        (rpath hY h0 hl d) : Path _ _) : I → ℂ) t = _
    rw [Path.trans_apply, bf]; split_ifs <;> rfl
  refine ⟨_, _, β, hβ, ?_⟩
  exact pull_step (marks_finite n B).isClosed.isOpen_compl (fun h => h (c_mem_marks hB hc))
      (fun w hw h => hw (f_marks hB h)) (fun w hw => f_adm hB hw)
    (fun t => by rw [h1, hβ, f_bf hY h0 hB hi hi0 ϑ d (norm_uc φ)]) h2

/-- **the reduction to the basin of `0`** (Section 10.1): `f^j` takes the pair `(i, φ, ϑ)` to the
pair `(0, φ, 2^j ϑ)`, and a bound for the image at
depth `d - j` pulls back unchanged -/
lemma to_zero (hY : Ext Y) (h0 : Gr c 0 = 0) (hc : IsCycle c n 0 0) (hB : Coord c n B)
    : ∀ (j i : ℕ) (φ ϑ : ℝ), i < n → j = js n i →
    IsPair Y c n B i φ ϑ → IsPair Y c n B 0 φ (2 ^ j * ϑ) ∧ ∀ d K, LenLE Y c n B 0 φ (2 ^ j * ϑ)
        (d - j) K → LenLE Y c n B i φ ϑ d K := by
  intro j
  induction j with
  | zero =>
    intro i φ ϑ hi hj hp
    have : i = 0 := by unfold js at hj; split_ifs at hj <;> omega
    subst this
    rw [pow_zero, one_mul]
    exact ⟨hp, fun d K h => by simpa using h⟩
  | succ j ih =>
    intro i φ ϑ hi hj hp
    have hi0 : i ≠ 0 := by rintro rfl; simp [js] at hj
    rw [js, ite_eq_right hi0] at hj
    have hm : (i + 1) % n < n := Nat.mod_lt _ (by omega)
    have hj' : j = js n ((i + 1) % n) := by
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · rw [Nat.mod_eq_of_lt h, js, ite_eq_right (by omega)]; omega
      · have : i + 1 = n := by omega
        rw [this, Nat.mod_self, js, ite_eq_left rfl]; omega
    have hl := hp.land.f hY h0
    rw [hB.dyn i hi _ (mem_closedBall_zero_iff.2 (norm_uc φ).le), ite_eq_right hi0] at hl
    obtain ⟨h1, h2⟩ := ih _ φ (2 * ϑ) hm hj' ⟨hm, hp.ne, hp.per, hl⟩
    have e : (2 : ℝ) ^ j * (2 * ϑ) = 2 ^ (j + 1) * ϑ := by rw [pow_succ]; ring
    rw [e] at h1 h2
    refine ⟨h1, fun d K h => LenLE.step hY h0 hc hB hi hi0 hp.land (h2 (d - 1) K ?_)⟩
    convert h using 1; push_cast; ring

/-! ## Lemma 10.1 -/

/-- **[Jas26b, Section 10.2 with Lemma 10.2 and Lemma 10.3]**, proved below (`L103_of`) from
`RaysLand` and `RootFacts`: the external ray of a pair of `H` in the basin of `0` can be followed
from the center of
`H⁻` through the root to the center of `H`; see the structure `Follow` for the list of facts. -/
def L103 (κ C₁ : ℝ) : Prop := ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (p : ℕ) (ψp ψ : ℂ → ℂ) (nm k : ℕ),
    Chain κ C₁ p ψp nm → Sat κ C₁ ψp ψ nm k → k ≤ p →
  ∀ ξ : ℂ, IsPrimitiveRoot ξ k → ψ 1 = ψp ξ → ∀ ap Bp a B, Charts ψp nm ap Bp → Charts ψ (k * nm)
      a B → ∀ B₁, Coord (ψ 0) (k * nm) B₁ →
  ∀ φ ϑ, IsPair Y (ψ 0) (k * nm) B₁ 0 φ ϑ → ∃ x Φ₀ vs, Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs

/-- **[Jas26b, Lemma 10.1(a)]** for one component `H` (chart `ψ`, period `k nm`) and its parent
`H⁻` (chart `ψp`, period `nm`) -/
def L101a (Y : ℂ → ℂ → ℂ) (ψp ψ : ℂ → ℂ) (nm k : ℕ) : Prop := ∀ B B', Coord (ψ 0) (k * nm)
    B → Coord (ψp 0) nm B' →
  ∀ i φ ϑ, IsPair Y (ψ 0) (k * nm) B i φ ϑ → ∃ φ', IsPair Y (ψp 0) nm B' 0 φ' (2 ^ js (k * nm)
      i * ϑ)

/-- **[Jas26b, Lemma 10.1(b)]** for one component `H` and its parent `H⁻` -/
def L101b (Y : ℂ → ℂ → ℂ) (C₁₅ : ℝ) (ψp ψ : ℂ → ℂ) (nm k : ℕ) : Prop := ∀ B B', Coord (ψ 0)
    (k * nm) B → Coord (ψp 0) nm B' →
  ∀ i φ ϑ φ', IsPair Y (ψ 0) (k * nm) B i φ ϑ → IsPair Y (ψp 0) nm B' 0 φ' (2 ^ js (k * nm) i * ϑ) →
    ∀ d K : ℝ, ((k * nm : ℕ) : ℝ) ≤ d → 0 ≤ K → LenLE Y (ψp 0) nm B' 0 φ' (2 ^ js (k * nm) i * ϑ)
        (d - js (k * nm) i) K →
      LenLE Y (ψ 0) (k * nm) B i φ ϑ d (C₁₅ * (2 + k + d / nm) ^ C₁₅ * Real.exp (C₁₅ * K))

/-- **[Jas26b, Lemma 10.1(c)]** for one component `H` whose parent is the main cardioid -/
def L101c (Y : ℂ → ℂ → ℂ) (C₁₅ : ℝ) (ψ : ℂ → ℂ) (k : ℕ) : Prop := ∀ B, Coord (ψ 0) (k * 1) B →
  ∀ i φ ϑ, IsPair Y (ψ 0) (k * 1) B i φ ϑ → ∀ d : ℝ, ((k * 1 : ℕ) : ℝ) ≤ d →
    LenLE Y (ψ 0) (k * 1) B i φ ϑ d (C₁₅ * (2 + k + d) ^ C₁₅)

/-- **[Jas26b, Lemma 10.1]**: the parts (a), (b), (c) with a constant `C₁₅` for all satellite
components in a chain, whatever its length and
its denominators. -/
def Lemma_10_1 (κ C₁ C₁₅ : ℝ) : Prop := ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (p : ℕ) (ψp ψ : ℂ → ℂ)
    (nm k : ℕ), Chain κ C₁ p ψp nm → Sat κ C₁ ψp ψ nm k → k ≤ p →
  (1 < nm → L101a Y ψp ψ nm k ∧ L101b Y C₁₅ ψp ψ nm k) ∧ (nm = 1 → L101c Y C₁₅ ψ k)

lemma js_lt {n i : ℕ} (hn : 0 < n) (hi : i < n) : js n i < n := by unfold js; split_ifs <;> omega

lemma exists_uc {u : ℂ} (hu : ‖u‖ = 1) : ∃ φ : ℝ, uc φ = u := by
  refine ⟨arg u / (2 * π), ?_⟩
  have h1 := norm_mul_exp_arg_mul_I u
  rw [hu, ofReal_one, one_mul] at h1
  rw [uc, ← h1]; congr 1
  have := Real.pi_pos.ne'
  rw [h1]; push_cast; field_simp

lemma uc_eq_one {φ : ℝ} {m : ℤ} (h : φ = m) : uc φ = 1 := by
  rw [uc, h, exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩

lemma uc_pow (φ : ℝ) (e : ℕ) : uc φ ^ e = uc (e * φ) := by
  rw [uc, uc, ← exp_natCast_mul]; congr 1; push_cast; ring

lemma uc_eq {a b : ℝ} (h : uc a = uc b) : ∃ m : ℤ, a - b = m := by
  rw [uc, uc, exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hp : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : (2 * π * Complex.I : ℂ) * (a - b - m) = 0 := by linear_combination hm
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  have h3 : ((a - b - m : ℝ) : ℂ) = 0 := by push_cast; exact h2
  have := ofReal_eq_zero.1 h3
  linarith

/-- the return map at a center: `fⁿ(B_0(b)) = B_0(b²)` -/
lemma center_ret (hB : Coord c n B) (hn : 0 < n) {b : ℂ} (hb : ‖b‖ ≤ 1) (l : ℕ) : (f c)^[l * n]
    (B 0 b) = B 0 (b ^ 2 ^ l) := by
  have hb2 : ∀ b : ℂ, ‖b‖ ≤ 1 → ‖b ^ 2‖ ≤ 1 :=
    fun b hb => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
  have h1 : ∀ b : ℂ, ‖b‖ ≤ 1 → (f c)^[n] (B 0 b) = B 0 (b ^ 2) := fun b hb => by
    have key : ∀ i < n, (f c)^[i + 1] (B 0 b) = B ((i + 1) % n) (b ^ 2) := by
      intro i
      induction i with
      | zero => intro _; simpa using hB.dyn 0 hn b (mem_closedBall_zero_iff.2 hb)
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega), Nat.mod_eq_of_lt hi, hB.dyn _ hi _
            (mem_closedBall_zero_iff.2 (hb2 b hb)), ite_eq_right (by omega)]
    have := key (n - 1) (by omega)
    rwa [Nat.sub_add_cancel hn, Nat.mod_self] at this
  induction l generalizing b with
  | zero => simp
  | succ l ih => rw [Nat.succ_mul, Function.iterate_add_apply, h1 b hb, ih (hb2 b hb), ← pow_mul,
      ← pow_succ']

/-- the pair of `H⁻`, from the landing point at `s = -1` -/
lemma Follow.pair {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ} {ϑ : ℝ} {x : ℝ → ℂ}
    {Φ₀ : ℂ → ℂ} {vs : ℝ}
    (F : Follow Y ψp ψ nm k ξ Bp B ϑ x Φ₀ vs) (hnm : 0 < nm) (hk : 0 < k) {B' : ℕ → ℂ → ℂ}
        (hB' : Coord (ψp 0) nm B') :
    ∃ φ', IsPair Y (ψp 0) nm B' 0 φ' ϑ := by
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hcc : cc ψp ψ ξ (-1) = ψp 0 := by
    rw [cc_neg zero_le_one, show rs 1 = 0 by simp [rs], ofReal_zero, zero_mul]
  have h1 := F.bdry _ hm
  obtain ⟨h2, l, hl, h3⟩ := F.per _ hm
  have h4 := F.land _ hm
  rw [hcc] at h1 h2 h3 h4
  obtain ⟨u, hu, hxu⟩ := bdry_coord (hB'.chart 0 hnm) (hB'.img 0 hnm) h1
  obtain ⟨φ, rfl⟩ := exists_uc hu
  rw [hxu] at h2 h3 h4
  have hpow : ∀ e : ℕ, uc φ ^ e ∈ closedBall (0 : ℂ) 1 := fun e => by rw [mem_closedBall_zero_iff,
      norm_pow, hu, one_pow]
  refine ⟨φ, hnm, fun m hmφ => h2 ?_, ⟨l * k, by positivity, ?_⟩, h4⟩
  · rw [center_ret hB' hnm hu.le, uc_eq_one hmφ, one_pow]
  · rw [← mul_assoc, center_ret hB' hnm hu.le] at h3
    have h5 := (hB'.chart 0 hnm).inj (hpow _) (by simpa using hpow 1) h3
    rw [uc_pow] at h5
    obtain ⟨m, h6⟩ := uc_eq h5
    exact ⟨m, by rw [← h6]; push_cast; ring⟩

lemma chain_pos {κ C₁ : ℝ} {p : ℕ} {ψ : ℂ → ℂ} {n : ℕ} (h : Chain κ C₁ p ψ n) : 0 < n :=
    h.comp.n_pos

lemma chain_one {κ C₁ : ℝ} {p : ℕ} {ψ : ℂ → ℂ} {n : ℕ} (h : Chain κ C₁ p ψ n) (hn : n = 1) : ψ =
    Chart.cardioid := by
  cases h with
  | cardioid => rfl
  | @sat ψp _ nm k h1 S _ => have := S.lt; omega

lemma chain_touch {κ C₁ : ℝ} {p : ℕ} {ψ : ℂ → ℂ} {n : ℕ} (h : Chain κ C₁ p ψ n) (hn : 1 < n) :
    ∃ i, 0 < i ∧ i < n ∧ (closure (basin (ψ 0) 0) ∩ closure (basin (ψ 0) i)).Nonempty := by
  cases h with
  | cardioid => omega
  | sat _ S _ => exact S.touch

/-- the constant of (10.1) -/
lemma final_const {K₀ A X K N : ℝ} {E : ℕ} (hK₀ : 1 ≤ K₀) (hA : 0 ≤ A) (hX : 1 ≤ X) (hK : 0 ≤ K)
    (hN0 : 0 ≤ N) (hN : N ≤ 2 * X) {C : ℝ}
    (hC : K₀ * 2 ^ E * (1 + A * Real.exp 2) + E + 2 ≤ C) : K₀ * N ^ E * (1 + A * Real.exp (2 * (K
        + 1))) ≤ C * X ^ C * Real.exp (C * K) := by
  have h0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have h1 : 0 ≤ K₀ * 2 ^ E * (1 + A * Real.exp 2) := by positivity
  have h2 : (N : ℝ) ^ E ≤ 2 ^ E * X ^ C := by
    calc N ^ E ≤ (2 * X) ^ E := by gcongr
      _ = 2 ^ E * X ^ (E : ℝ) := by rw [mul_pow, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
          (by positivity)
  have h3 : 1 + A * Real.exp (2 * (K + 1)) ≤ (1 + A * Real.exp 2) * Real.exp (C * K) := by
    have e1 : Real.exp (2 * (K + 1)) = Real.exp 2 * Real.exp (2 * K) :=
        by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * K) ≤ Real.exp (C * K) := Real.exp_le_exp.2 (by nlinarith)
    have e3 : 1 ≤ Real.exp (C * K) := Real.one_le_exp (by nlinarith)
    have e4 : A * Real.exp 2 * Real.exp (2 * K) ≤ A * Real.exp 2 * Real.exp (C * K) := by gcongr
    rw [e1]; nlinarith
  have hXp : 0 ≤ X ^ C := Real.rpow_nonneg (by linarith) _
  calc _ ≤ K₀ * (2 ^ E * X ^ C) * ((1 + A * Real.exp 2) * Real.exp (C * K)) := by gcongr
    _ = (K₀ * 2 ^ E * (1 + A * Real.exp 2)) * X ^ C * Real.exp (C * K) := by ring
    _ ≤ _ := by gcongr; linarith
/-- **Lemma 10.1.** The constant depends only on `κ`, `ε_F` (Lemma 4.1) and the constants of the
accepted facts, and not on the component, on the
chain, on `k`, `n`, `n₋`, `p`, or on the pair and the depth. -/
theorem lemma_10_1 (hQ : QSmall) (hM : MotionExt) (hD : QcDisk) (hH : Cusp.HempelBound)
    (hcc : HasCharts) (hco : CenterCoord)
    {κ C₁ εF : ℝ} (hκ : 0 < κ) (hε0 : 0 < εF) (hεκ : εF ≤ κ) (hε1 : εF ≤ 1 / 2) (h41 : L41 κ εF)
        (h103 : L103 κ C₁) :
    ∃ C₁₅ : ℝ, 2 ≤ C₁₅ ∧ Lemma_10_1 κ C₁ C₁₅ := by
  obtain ⟨K₀, E, hK₀, hpass⟩ := pass hQ hM hD hκ hε0 hεκ hε1 h41
  have hA0 := A0_pos
  set A : ℝ := A0 + 8 with hA
  have hAp : 0 ≤ A := by linarith
  set C : ℝ := K₀ * 2 ^ E * (1 + A * Real.exp 2) + E + 2 with hC
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hCp : 0 ≤ K₀ * 2 ^ E * (1 + A * Real.exp 2) := by positivity
  refine ⟨C, by linarith, fun Y hY p ψp ψ nm k hch S hkp => ?_⟩
  obtain ⟨ξ, Z, m, W, At⟩ := S.att
  have hk := S.two_le
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnm : 0 < nm := S.lt.1
  have hnm0 : (0 : ℝ) < nm := by exact_mod_cast hnm
  have hn : 0 < k * nm := by positivity
  obtain ⟨ap, Bp, hBp⟩ := hcc κ ψp nm hκ S.par
  obtain ⟨a, Bs, hBs⟩ := hcc κ ψ (k * nm) hκ S.comp
  have hcy := center_cycle S.comp
  have hG : Gr (ψ 0) 0 = 0 := G_zero hε0 h41 S.comp (by simp)
  -- the passage for a pair of phase `i`, given a bound at the center of `H⁻`
  have main : ∀ B₁, Coord (ψ 0) (k * nm) B₁ → ∀ B₀, Coord (ψp 0) nm B₀ → ∀ i φ ϑ, IsPair Y (ψ 0)
      (k * nm) B₁ i φ ϑ → ∀ d : ℝ, ((k * nm : ℕ) : ℝ) ≤ d →
      ∀ u₀ : ℂ, ‖u₀‖ = 1 → Lands Y (ψp 0) (2 ^ js (k * nm) i * ϑ) (B₀ 0 u₀) → ∀ ℓ : ℝ, 0 ≤ ℓ →
      Cls (Sys.marks nm B₀)ᶜ (ed (Sys.marks nm B₀)) (bf Y (ψp 0) (2 ^ js (k * nm) i * ϑ)
          (d - js (k * nm) i) (B₀ 0) u₀) ℓ →
      ∃ N : ℝ, 0 ≤ N ∧ N ≤ 2 * (2 + k + d / nm) ∧ LenLE Y (ψ 0) (k * nm) B₁ i φ ϑ d (K₀ * N ^ E *
          (1 + ℓ)) := by
    intro B₁ hB₁ B₀ hB₀ i φ ϑ hp d hd u₀ hu₀ hl₀ ℓ hℓ hS
    obtain ⟨hp0, hback⟩ := to_zero hY hG hcy hB₁ _ i φ ϑ hp.lt rfl hp
    set j := js (k * nm) i with hj
    have hj' : (j : ℝ) < ((k * nm : ℕ) : ℝ) := by exact_mod_cast js_lt hn hp.lt
    have hd' : 0 ≤ d - j := by linarith
    obtain ⟨x, Φ₀, vs, F⟩ := h103 Y hY p ψp ψ nm k hch S hkp ξ At.prim At.root ap Bp a Bs hBp hBs
        B₁ hB₁ φ _ hp0
    obtain ⟨y, y', β, h1, h2⟩ := hpass Y hY ψp ψ nm k ξ hk S.par S.comp At.prim At.root ap Bp a Bs
        hBp hBs B₀ hB₀ B₁ hB₁ _ x Φ₀ vs F (d - j) u₀ (uc φ) hd'
      hu₀ (norm_uc φ) hl₀ hp0.land ℓ hℓ hS
    refine ⟨((k + ⌈(d - j) / nm⌉₊ + 3 : ℕ) : ℝ), by positivity, ?_, hback d _ fun K' hK' => ?_⟩
    · have h3 : (⌈(d - j) / nm⌉₊ : ℝ) < (d - j) / nm + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4 : (d - j) / nm ≤ d / nm := by gcongr; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h5 : 0 ≤ d / nm := div_nonneg (by linarith) hnm0.le
      push_cast; linarith
    · obtain ⟨γ, k1, k2, k3, k4⟩ := h2
      exact ⟨y, y', β, h1, γ, k1, k2, k3, k4.trans (ENNReal.ofReal_le_ofReal hK'.le)⟩
  refine ⟨fun hnm1 => ⟨?_, ?_⟩, fun hnm1 => ?_⟩
  · -- (a)
    intro B₁ B₀ hB₁ hB₀ i φ ϑ hp
    obtain ⟨hp0, -⟩ := to_zero hY hG hcy hB₁ _ i φ ϑ hp.lt rfl hp
    obtain ⟨x, Φ₀, vs, F⟩ := h103 Y hY p ψp ψ nm k hch S hkp ξ At.prim At.root ap Bp a Bs hBp hBs
        B₁ hB₁ φ _ hp0
    exact F.pair hnm (by omega) hB₀
  · -- (b)
    intro B₁ B₀ hB₁ hB₀ i φ ϑ φ' hp hp' d K hd hK h
    obtain ⟨x, y, β, h1, h2⟩ := h (K + 1) (by linarith)
    have h3 := start_sat hH hco (center_cycle S.par) (chain_touch hch hnm1) hB₀ (norm_uc φ')
        h1 (by linarith) h2
    obtain ⟨N, hN0, hN, h4⟩ := main B₁ hB₁ B₀ hB₀ i φ ϑ hp d hd (uc φ') (norm_uc φ')
        hp'.land _ (by positivity) h3
    have hdn : 0 ≤ d / nm := div_nonneg ((Nat.cast_nonneg _).trans hd) hnm0.le
    exact h4.mono (final_const hK₀ hAp (by linarith) hK hN0 hN le_rfl)
  · -- (c)
    subst hnm1
    intro B₁ hB₁ i φ ϑ hp d hd
    obtain rfl := chain_one hch rfl
    have hc0 : Chart.cardioid 0 = 0 := by simp [Chart.cardioid]
    obtain ⟨B₀, hB₀⟩ := hco _ _ (center_cycle S.par)
    obtain ⟨hp0, -⟩ := to_zero hY hG hcy hB₁ _ i φ ϑ hp.lt rfl hp
    obtain ⟨x, Φ₀, vs, F⟩ := h103 Y hY p _ ψ 1 k hch S hkp ξ At.prim At.root ap Bp a Bs hBp hBs B₁
        hB₁ φ _ hp0
    obtain ⟨φ', hp'⟩ := F.pair hnm (by omega) hB₀
    have hj' : (js (k * 1) i : ℝ) < ((k * 1 : ℕ) : ℝ) := by exact_mod_cast js_lt hn hp.lt
    have h3 : Cls (Sys.marks 1 B₀)ᶜ (ed (Sys.marks 1 B₀)) (bf Y (Chart.cardioid 0) (2 ^ js (k * 1)
        i * ϑ) (d - js (k * 1) i) (B₀ 0) (uc φ')) 6 := by
      have hl := hp'.land
      have hm : Sys.marks 1 B₀ = {0} := by
        ext z; constructor
        · rintro ⟨i, hi, rfl⟩
          obtain rfl : i = 0 := by omega
          exact hB₀.zero 0 one_pos
        · rintro h; exact ⟨0, one_pos, (mem_singleton_iff.1 h).trans (hB₀.zero 0 one_pos).symm⟩
      rw [hm]
      rw [hc0] at hB₀ hl ⊢
      exact start_zero hY hB₀ (by linarith) (norm_uc φ') hl
    obtain ⟨N, hN0, hN, h4⟩ := main B₁ hB₁ B₀ hB₀ i φ ϑ hp d hd (uc φ') (norm_uc φ')
        hp'.land 6 (by norm_num) h3
    rw [Nat.cast_one, div_one] at hN
    have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans hd
    have hfc := final_const (E := E) (C := C) hK₀ hAp (X := 2 + k + d) (by linarith)
        le_rfl hN0 hN le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at hfc
    refine h4.mono (le_trans ?_ hfc)
    gcongr
    have h8 : 8 ≤ A := by linarith
    have : 1 ≤ Real.exp (2 * (0 + 1)) := Real.one_le_exp (by norm_num)
    nlinarith

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Cusp MLC.Delay MLC.FinOrb

/-! ## Proposition 10.7 -/

/-- **NEW, PROVED where used (`ArmTen.prop_9_5_b`): [Jas26b, Proposition 9.5(b)]**, with the
constant `B₀ ≥ 2` of Lemma 9.4 and `C₁₄` for charts with the constants `κ`, `C₁`. `H` is a
satellite component in a chain with denominators at most `p`, and `L = log (10p)`. -/
def PropNineFiveB (κ C₁ B₀ C₁₄ : ℝ) : Prop := ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (p : ℕ) (ψ : ℂ → ℂ)
    (n : ℕ), 1 < n → Chain κ C₁ p ψ n →
  ∀ K x₁ x₂ : ℝ, 2 ≤ K → 0 ≤ x₁ → x₁ < x₂ → (∀ d : ℝ, n * x₁ ≤ d → d ≤ n * x₂ → Bound Y (ψ 0)
      n d K) →
    ∀ d : ℝ, n * (x₁ + 2 * tau B₀ (LL p) K + 1) ≤ d → d ≤ n * x₂ → Bound Y (ψ 0) n d (C₁₄ * (LL p
        + √K))

/-- the first bound of the proof: `C₁₅ (2 + k + kx)^{C₁₅} e^{C₁₅ D L} ≤ (10p(2+x))^{E₁}` with `E₁
= C₁₅ (D + 2)` -/
lemma first_bound {C D : ℝ} (hC : 2 ≤ C) (hD : 0 ≤ D) {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p)
    {x u : ℝ} (hx : 0 ≤ x) (hu0 : 0 ≤ u)
    (hu : u ≤ k * x) : C * (2 + k + u) ^ C * Real.exp (C * (D * LL p)) ≤ Real.exp (C * (D + 2)
        * (LL p + Real.log (2 + x))) := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hlx : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + k + u) ≤ LL p + Real.log (2 + x) := by
    rw [LL, ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h2 : C ≤ Real.exp (C * (LL p + Real.log (2 + x))) := by
    have h3 : 1 ≤ LL p := by
      have := Real.exp_one_lt_d9
      rw [LL, Real.le_log_iff_exp_le (by linarith)]; linarith
    have h4 := Real.add_one_le_exp (C * (LL p + Real.log (2 + x)))
    nlinarith
  have h5 : (2 + k + u) ^ C = Real.exp (C * Real.log (2 + k + u)) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [h5]
  calc _ ≤ Real.exp (C * (LL p + Real.log (2 + x))) * Real.exp (C * (LL p + Real.log (2 + x)))
      * Real.exp (C * (D * LL p)) := by
        gcongr
    _ = Real.exp (C * (2 * (LL p + Real.log (2 + x)) + D * LL p)) :=
        by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hD hlx])

/-- **Proposition 10.7**, deduced from Lemma 10.1 and Proposition 9.5(b). There are absolute
constants `D_⋆` and `p_⋆`, which depend only on
the constants of these two results, such that for `p ≥ p_⋆` and every satellite component in a
chain with denominators at most `p`, of
any length, every pair has length at most `D_⋆ L` at every real depth `d ≥ n L²`. -/
theorem prop_10_7 (hco : CenterCoord) {κ C₁ B₀ C₁₄ C₁₅ : ℝ} (hB₀ : 2 ≤ B₀) (h95 : PropNineFiveB κ C₁
    B₀ C₁₄) (hC₁₅ : 2 ≤ C₁₅)
    (h101 : Lemma_10_1 κ C₁ C₁₅) : ∃ (D : ℝ) (p₀ : ℕ), ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ p : ℕ,
        p₀ ≤ p → ∀ (ψ : ℂ → ℂ) (n : ℕ), 1 < n → Chain κ C₁ p ψ n →
      ∀ d : ℝ, n * LL p ^ 2 ≤ d → Bound Y (ψ 0) n d (D * LL p) := by
  set C := max 1 C₁₄ with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  set D := (2 * C) ^ 4 with hD
  have hD0 : 0 ≤ D := by positivity
  set A := 4 * (6 * B₀ + 5) * (C₁₅ * (D + 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨L₀, hL₀, hsurv⟩ := survives A hA0
  refine ⟨D, max 2 ⌈Real.exp L₀⌉₊, fun Y hY p hp ψ n hn hch => ?_⟩
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hL : L₀ ≤ LL p := by
    have h1 : Real.exp L₀ ≤ p := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right _ _).trans hp)
    rw [LL, Real.le_log_iff_exp_le (by linarith)]; linarith
  have hL1 : 1 ≤ LL p := hL₀.trans hL
  clear hp
  induction hch with
  | cardioid => omega
  | @sat ψp ψ nm k hch S hkp ih =>
    intro d hd
    have hnm : 0 < nm := chain_pos hch
    have hk := S.two_le
    have hn' : 0 < k * nm := by positivity
    have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hnm0 : (0 : ℝ) < nm := by exact_mod_cast hnm
    have hnn : ((k * nm : ℕ) : ℝ) = k * nm := by push_cast; ring
    have hn0 : (0 : ℝ) < ((k * nm : ℕ) : ℝ) := by exact_mod_cast hn'
    set x := d / ((k * nm : ℕ) : ℝ) with hx
    have hdx : d = ((k * nm : ℕ) : ℝ) * x := by rw [hx]; field_simp
    have hxL : LL p ^ 2 ≤ x := by rw [hx, le_div_iff₀ hn0]; linarith
    have hx0 : 0 ≤ x := (sq_nonneg _).trans hxL
    set E := C₁₅ * (D + 2) * (LL p + Real.log (2 + x)) with hE
    have hlx : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
    have hE0 : 0 ≤ E := by positivity
    have hsx := hsurv (LL p) x hL hxL
    -- the first bound, on `[1 + L²/k, x]`
    have hfirst : ∀ d' : ℝ, ((k * nm : ℕ) : ℝ) * (1 + LL p ^ 2 / k) ≤ d' → d' ≤ ((k * nm : ℕ) : ℝ)
        * x →
        Bound Y (ψ 0) (k * nm) d' (Real.exp E) := by
      intro d' h1 h2 B hBr i φ ϑ hpair
      have h3 : ((k * nm : ℕ) : ℝ) + nm * LL p ^ 2 ≤ d' := by
        refine le_trans (le_of_eq ?_) h1
        rw [hnn]; field_simp
      have h4 : ((k * nm : ℕ) : ℝ) ≤ d' := by have : 0 ≤ (nm : ℝ) * LL p ^ 2 := by positivity
                                              linarith
      have h5 : d' / nm ≤ k * x := by rw [div_le_iff₀ hnm0]; rw [hnn] at h2; linarith
      have h50 : 0 ≤ d' / nm := div_nonneg (hn0.le.trans h4) hnm0.le
      have hj : (js (k * nm) i : ℝ) < ((k * nm : ℕ) : ℝ) := by exact_mod_cast js_lt hn' hpair.lt
      obtain ⟨hab, hcc⟩ := h101 Y hY p ψp ψ nm k hch S hkp
      rcases Nat.lt_or_ge 1 nm with hnm1 | hnm1
      · obtain ⟨ha, hb⟩ := hab hnm1
        obtain ⟨B', hBr'⟩ := hco (ψp 0) nm (center_cycle hch.comp)
        obtain ⟨φ', hφ'⟩ := ha B B' hBr hBr' i φ ϑ hpair
        have h6 := ih hnm1 (d' - js (k * nm) i) (by linarith) B' hBr' 0 φ' _ hφ'
        exact (hb B B' hBr hBr' i φ ϑ φ' hpair hφ' d' _ h4 (by positivity) h6).mono
          (first_bound hC₁₅ hD0 hk hkp hx0 h50 h5)
      · obtain rfl : nm = 1 := by omega
        have h6 := hcc rfl B hBr i φ ϑ hpair d' h4
        have h7 := first_bound hC₁₅ hD0 hk hkp hx0 h50 h5
        rw [Nat.cast_one, div_one] at h7
        have h8 : 0 ≤ C₁₅ * (2 + k + d') ^ C₁₅ := by
          have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 + k + d' by linarith) C₁₅; positivity
        exact h6.mono ((le_mul_of_one_le_right h8 (Real.one_le_exp (by positivity))).trans h7)
    -- the iteration
    set Bd : ℝ → ℝ → Prop := fun K x₁ => ∀ d' : ℝ, ((k * nm : ℕ) : ℝ) * x₁ ≤ d' → d' ≤ ((k * nm :
        ℕ) : ℝ) * x →
      Bound Y (ψ 0) (k * nm) d' K with hBd
    have hx1 : (0 : ℝ) ≤ 1 + LL p ^ 2 / k := by positivity
    have hx1' : 1 + LL p ^ 2 / k ≤ 1 + LL p ^ 2 / 2 := by gcongr
    have h1n : 1 < k * nm := by nlinarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, E ≤ (4 / 3) ^ m * Real.log 2 := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (E / Real.log 2) (show (1 : ℝ) < 4 / 3 by norm_num)
      exact ⟨m, by rw [← div_le_iff₀ (Real.log_pos one_lt_two)]; exact hm.le⟩
    have hdis : 4 * (6 * B₀ + 5) * E = A * (LL p + Real.log (2 + x)) := by rw [hA, hE]; ring
    obtain ⟨x₂, -, h2, h3⟩ := iterate (C := C) (B₀ := B₀) (L := LL p) (x := x) hC1 (by linarith)
        hL1 (Bd := Bd)
      (fun K x₁ hK h0 hlt h => fun d' h1 h2 => (h95 Y hY p ψ _ h1n (Chain.sat hch S hkp)
          K x₁ x hK h0 hlt h d' h1 h2).mono (by
        have := Real.sqrt_nonneg K
        gcongr; exact le_max_right _ _))
      (fun K K' x₁ hK h => fun d' h1 h2 => (h d' h1 h2).mono hK) m (Real.exp E) (1 + LL p ^ 2 / k)
          (Real.exp_pos _) hx1 hfirst
      (by rw [Real.log_exp]; exact hm) (by rw [Real.log_exp, max_eq_right hE0, hdis]; linarith)
    rw [Real.log_exp, max_eq_right hE0, hdis] at h2
    exact h3 d (by rw [hdx]; gcongr; linarith) hdx.le

/-- **Section 10, assembled**: Lemma 10.1 and Proposition 10.7 from accepted facts and two NEW
inputs, `L103` (Section 10.2, Lemma 10.2(b), Lemma 10.3) and
Proposition 9.5(b). Lemma 4.1 is taken from the project (`Delay.exists_L41`). -/
theorem section_10 (hQ : QSmall) (hM : MotionExt) (hD : QcDisk) (hH : HempelBound)
    (hcc : HasCharts) (hco : CenterCoord) (hU : CuspUniformization)
    (hGB : GaussBonnet) {κ C₁ B₀ C₁₄ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (h103 : L103 κ C₁)
        (hB₀ : 2 ≤ B₀) (h95 : PropNineFiveB κ C₁ B₀ C₁₄) :
    (∃ C₁₅ : ℝ, 2 ≤ C₁₅ ∧ Lemma_10_1 κ C₁ C₁₅) ∧
    ∃ (D : ℝ) (p₀ : ℕ), ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ p : ℕ, p₀ ≤ p → ∀ (ψ : ℂ → ℂ) (n : ℕ),
        1 < n → Chain κ C₁ p ψ n →
      ∀ d : ℝ, n * LL p ^ 2 ≤ d → Bound Y (ψ 0) n d (D * LL p) := by
  obtain ⟨εF, h1, h2, h3⟩ := exists_L41 hU hGB hκ
  obtain ⟨C₁₅, h4, h5⟩ := lemma_10_1 hQ hM hD hH hcc hco hκ.1 h1 (by linarith [hκ.1])
      (by linarith [hκ.2]) h3 h103
  exact ⟨⟨C₁₅, h4, h5⟩, prop_10_7 hco hB₀ h95 h4 h5⟩

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## Invariant curves that land at a repelling point (Section 10.2)

"Near each parameter a contracting local inverse branch of the iterate that fixes the ray contains
two consecutive deep fundamental arcs
of the ray, by continuity at positive heights, and uniqueness of lifts and contraction give all
the following arcs uniformly." We use that the
iterate expands near the point, which gives the same estimates without lifts. -/

lemma continuous_iter (N : ℕ) : Continuous fun q : ℂ × ℂ => (f q.1)^[N] q.2 := by
  induction N with
  | zero => exact continuous_snd
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    change Continuous fun q : ℂ × ℂ => ((f q.1)^[N] q.2) ^ 2 + q.1
    fun_prop

lemma continuous_iter_deriv (N : ℕ) : Continuous fun q : ℂ × ℂ => deriv (f q.1)^[N] q.2 := by
  have : (fun q : ℂ × ℂ => deriv (f q.1)^[N] q.2) = fun q => ∏ j ∈ Finset.range N, 2 * (f q.1)^[j]
      q.2 := by
    funext q; exact (iter_deriv _ _ N).deriv
  rw [this]
  exact continuous_finsetProd _ fun j _ => continuous_const.mul (continuous_iter j)

/-- near a repelling periodic point the iterate is close to its linear part, for all nearby
parameters -/
lemma near_linear {c₀ p : ℂ} {N : ℕ} {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ c : ℂ, ‖c - c₀‖ < ρ → ∀ u ∈
    ball p ρ, ∀ w ∈ ball p ρ,
    ‖(f c)^[N] u - (f c)^[N] w - deriv (f c₀)^[N] p * (u - w)‖ ≤ η * ‖u - w‖ := by
  have h1 := (Metric.continuous_iff.1 (continuous_iter_deriv N)) (c₀, p) η hη
  obtain ⟨ρ, hρ, h2⟩ := h1
  refine ⟨ρ, hρ, fun c hc u hu w hw => ?_⟩
  set M := deriv (f c₀)^[N] p
  have h3 : ∀ z ∈ ball p ρ, HasDerivWithinAt (fun z => (f c)^[N] z - M * z) (deriv (f c)^[N]
      z - M) (ball p ρ) z := fun z _ => by
    have h4 : HasDerivAt (f c)^[N] (deriv (f c)^[N] z) z := by have := iter_deriv c z N; rwa [←
        this.deriv] at this
    have h5 : HasDerivAt (fun z => M * z) M z := by simpa using (hasDerivAt_id z).const_mul M
    exact (h4.sub h5).hasDerivWithinAt
  have h5 := (convex_ball p ρ).norm_image_sub_le_of_norm_hasDerivWithin_le h3 (fun z hz => by
    have := h2 (c, z) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rwa [dist_eq_norm], hz⟩)
    rw [dist_eq_norm] at this; exact this.le) hw hu
  convert h5 using 2; ring

/-- the repelling point persists, and the iterate expands near it -/
lemma repel {c₀ p : ℂ} {N : ℕ} (hp : (f c₀)^[N] p = p) (hM : 1 < ‖deriv (f c₀)^[N] p‖) : ∃ ρ > 0,
    ∃ lam > 1,
    (∀ c : ℂ, ‖c - c₀‖ < ρ → ∀ u ∈ ball p ρ, ∀ w ∈ ball p ρ, lam * ‖u - w‖ ≤ ‖(f c)^[N]
        u - (f c)^[N] w‖) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ c : ℂ, ‖c - c₀‖ < δ → ∃ z ∈ ball p ε, (f c)^[N] z = z := by
  set M := deriv (f c₀)^[N] p with hMd
  have hη : 0 < (‖M‖ - 1) / 2 := by linarith
  obtain ⟨ρ, hρ, h1⟩ := near_linear (c₀ := c₀) (p := p) (N := N) hη
  refine ⟨ρ, hρ, (‖M‖ + 1) / 2, by linarith, fun c hc u hu w hw => ?_, fun ε hε => ?_⟩
  · have h2 := h1 c hc u hu w hw
    have h3 := norm_sub_norm_le (M * (u - w)) (M * (u - w) - ((f c)^[N] u - (f c)^[N] w))
    rw [sub_sub_cancel, norm_mul, norm_sub_rev (M * (u - w))] at h3
    linarith
  · -- the fixed point, by contraction
    have hM1 : 0 < ‖M - 1‖ := by have := norm_sub_norm_le M 1; rw [norm_one] at this; linarith
    have hM10 : M - 1 ≠ 0 := norm_pos_iff.1 hM1
    have hMM : ‖M‖ - 1 ≤ ‖M - 1‖ := by have := norm_sub_norm_le M 1; rwa [norm_one] at this
    set r := min (ρ / 2) (ε / 2) with hr
    have hr0 : 0 < r := by positivity
    have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
    have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨δ, hδ, h2⟩ := (Metric.continuous_iff.1 (continuous_iter N)) (c₀, p) (r / 2 * ‖M - 1‖)
        (by positivity)
    refine ⟨min δ ρ, lt_min hδ hρ, fun c hc => ?_⟩
    have hcρ := hc.trans_le (min_le_right _ _)
    let Φ : ℂ → ℂ := fun u => u - ((f c)^[N] u - u) / (M - 1)
    have hball : closedBall p r ⊆ ball p ρ := closedBall_subset_ball hrρ
    have hΦ : ∀ u ∈ closedBall p r, ∀ w ∈ closedBall p r, ‖Φ u - Φ w‖ ≤ 1 / 2 * ‖u - w‖ :=
        fun u hu w hw => by
      have h3 := h1 c hcρ u (hball hu) w (hball hw)
      have h4 : Φ u - Φ w = -(((f c)^[N] u - (f c)^[N] w - M * (u - w)) / (M - 1)) :=
          by simp only [Φ]; field_simp; ring
      rw [h4, norm_neg, norm_div, div_le_iff₀ hM1]
      refine h3.trans ?_
      have := norm_nonneg (u - w)
      nlinarith
    have hpm : p ∈ closedBall p r := mem_closedBall_self hr0.le
    have hΦp : ‖Φ p - p‖ ≤ r / 2 := by
      have h3 := h2 (c, p) (by rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨by
          rw [dist_eq_norm]; exact hc.trans_le (min_le_left _ _), hδ⟩)
      simp only [hp, dist_eq_norm] at h3
      rw [show Φ p - p = -(((f c)^[N] p - p) / (M - 1)) by simp only [Φ]; ring, norm_neg,
          norm_div, div_le_iff₀ hM1]; exact h3.le
    have hmaps : MapsTo Φ (closedBall p r) (closedBall p r) := fun u hu => by
      rw [mem_closedBall_iff_norm] at hu ⊢
      have h3 := norm_add_le (Φ u - Φ p) (Φ p - p)
      rw [sub_add_sub_cancel] at h3
      have h4 := hΦ u (mem_closedBall_iff_norm.2 hu) p hpm
      linarith
    have hcon : ContractingWith (1 / 2) (hmaps.restrict Φ _ _) :=
      ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u w => by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
            dist_eq_norm]; simpa using hΦ u u.property w
            w.property⟩
    obtain ⟨z, hz, hzf, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hpm
        (edist_ne_top _ _)
    refine ⟨z, mem_ball_iff_norm.2 ((mem_closedBall_iff_norm.1 hz).trans_lt hrε), ?_⟩
    have h3 : z - ((f c)^[N] z - z) / (M - 1) = z := hzf
    have h4 : ((f c)^[N] z - z) / (M - 1) = 0 := by linear_combination -h3
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h4).resolve_right hM10)

/-- **Tails.** `γ s` is a curve with `F_s(γ s (τ+1)) = γ s τ`, `F_s = f_{c(s)}^N`, jointly
continuous, and at `s₀` it lands at a repelling fixed point
`p` of `F_{s₀}`. Then for `s` near `s₀` it lands at a fixed point of `F_s` near `p`, uniformly in
`s`. -/
theorem tails {A : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ A) {c : ℝ → ℂ} (hc : ContinuousWithinAt c A
    s₀) {p : ℂ} {N : ℕ} (hp : (f (c s₀))^[N] p = p)
    (hM : 1 < ‖deriv (f (c s₀))^[N] p‖) {γ : ℝ → ℝ → ℂ} {T₀ : ℝ} (hγ : ContinuousOn (fun q
        : ℝ × ℝ => γ q.1 q.2) (A ×ˢ Ici T₀))
    (hF : ∀ s ∈ A, ∀ τ, T₀ ≤ τ → (f (c s))^[N] (γ s (τ + 1)) = γ s τ) (h0 : Tendsto (γ s₀)
        atTop (𝓝 p)) :
    ∀ ε > 0, ∃ δ > 0, ∃ T, T₀ ≤ T ∧ ∀ s ∈ A, |s - s₀| < δ → ∃ z ∈ ball p ε, (f (c s))^[N]
        z = z ∧ Tendsto (γ s) atTop (𝓝 z) ∧
      ∀ τ, T ≤ τ → γ s τ ∈ ball p ε := by
  obtain ⟨ρ, hρ, lam, hlam, hex, hfix⟩ := repel hp hM
  intro ε hε
  set r := min (ρ / 4) (ε / 4) with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r ≤ ρ / 4 := min_le_left _ _
  have hrε : r ≤ ε / 4 := min_le_right _ _
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 h0) (r / 2) (by positivity)
  set T := max T₀ T₁ with hT
  obtain ⟨δ₁, hδ₁, h1⟩ := hfix (r / 4) (by positivity)
  -- closeness on one fundamental interval
  have h2 : ∀ᶠ s in 𝓝[A] s₀, ∀ τ ∈ Icc T (T + 1), dist (γ s τ) p < r / 2 := by
    rw [eventually_nhdsWithin_iff]
    have := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := s₀) (K := Icc T (T + 1))
      (P := fun s τ => s ∈ A → τ ∈ Icc T (T + 1) → dist (γ s τ) p < r / 2) (fun τ hτ => by
        have h3 := hγ (s₀, τ) ⟨hs₀, (le_max_left _ _).trans hτ.1⟩
        have h4 : dist (γ s₀ τ) p < r / 2 := hT₁ τ ((le_max_right _ _).trans hτ.1)
        have h5 := (h3.dist (continuousWithinAt_const (b := p))).eventually (gt_mem_nhds h4)
        rw [eventually_nhdsWithin_iff] at h5
        filter_upwards [h5] with q hq hqA hqτ
        exact hq ⟨hqA, (le_max_left _ _).trans hqτ.1⟩)
    filter_upwards [this] with s hs hsA τ hτ using hs τ hτ hsA hτ
  have h3 : ∀ᶠ s in 𝓝[A] s₀, ‖c s - c s₀‖ < min δ₁ ρ := by
    have := (Metric.tendsto_nhds.1 hc) (min δ₁ ρ) (lt_min hδ₁ hρ)
    simpa only [dist_eq_norm] using this
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h2.and h3)
  refine ⟨δ, hδ, T, le_max_left _ _, fun s hs hsδ => ?_⟩
  obtain ⟨h5, h6⟩ := h4 ⟨by rwa [mem_ball, Real.dist_eq], hs⟩
  obtain ⟨z, hz, hzf⟩ := h1 (c s) (h6.trans_le (min_le_left _ _))
  have h7 := hex (c s) (h6.trans_le (min_le_right _ _))
  rw [mem_ball_iff_norm] at hz
  have hzρ : z ∈ ball p ρ := mem_ball_iff_norm.2 (by linarith)
  have hcont : ContinuousOn (γ s) (Ici T₀) := hγ.comp (f := fun τ => (s, τ)) (by fun_prop)
      fun τ hτ => ⟨hs, hτ⟩
  -- one step of the contraction
  have hst : ∀ τ, T ≤ τ → ‖γ s (τ + 1) - z‖ ≤ r → ‖γ s (τ + 1) - z‖ ≤ lam⁻¹ * ‖γ s τ - z‖
      := fun τ hτ h8 => by
    have h9 : γ s (τ + 1) ∈ ball p ρ := mem_ball_iff_norm.2 (by
      have := norm_add_le (γ s (τ + 1) - z) (z - p); rw [sub_add_sub_cancel] at this; linarith)
    have h10 := h7 _ h9 z hzρ
    rw [hF s hs τ ((le_max_left _ _).trans hτ), hzf] at h10
    rw [le_inv_mul_iff₀ (by linarith)]; exact h10
  have hli : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hli0 : 0 < lam⁻¹ := inv_pos.2 (by linarith)
  have hinit : ∀ τ ∈ Icc T (T + 1), ‖γ s τ - z‖ < r := fun τ hτ => by
    have h8 := h5 τ hτ
    rw [dist_eq_norm] at h8
    have := norm_sub_le (γ s τ - p) (z - p); rw [sub_sub_sub_cancel_right] at this; linarith
  -- the curve does not leave the disk
  have hstay : ∀ τ, T ≤ τ → ‖γ s τ - z‖ < r := by
    by_contra! hcon
    obtain ⟨τ₁, hτ₁, h8⟩ := hcon
    set E : Set ℝ := {τ | τ ∈ Icc T τ₁ ∧ r ≤ ‖γ s τ - z‖} with hE
    have hEc : IsClosed E := by
      have : ContinuousOn (fun τ => ‖γ s τ - z‖) (Icc T τ₁) :=
        ((hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (le_max_left T₀
            T₁)))).sub continuousOn_const).norm
      exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hEb : BddBelow E := ⟨T, fun τ hτ => hτ.1.1⟩
    have hEm := hEc.csInf_mem ⟨τ₁, ⟨hτ₁, le_rfl⟩, h8⟩ hEb
    set τ₂ := sInf E
    have h9 : ∀ τ, T ≤ τ → τ < τ₂ → ‖γ s τ - z‖ < r := fun τ h10 h11 => by
      by_contra! h12
      exact absurd (csInf_le hEb ⟨⟨h10, h11.le.trans hEm.1.2⟩, h12⟩) (not_le.2 h11)
    have h10 : T + 1 < τ₂ := by
      by_contra! h11
      exact absurd hEm.2 (not_le.2 (hinit τ₂ ⟨hEm.1.1, h11⟩))
    -- at the first exit the distance is exactly `r`
    have h11 : ‖γ s τ₂ - z‖ ≤ r := by
      have h12 : Tendsto (fun τ => ‖γ s τ - z‖) (𝓝[<] τ₂) (𝓝 ‖γ s τ₂ - z‖) := by
        have h13 := (hcont τ₂ ((le_max_left _ _).trans hEm.1.1))
        have h14 : Tendsto (γ s) (𝓝[<] τ₂) (𝓝 (γ s τ₂)) := h13.mono_left (by
          rw [nhdsWithin_le_iff]
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show T₀ < τ₂ by
              linarith [le_max_left T₀ T₁]))] with τ hτ using (mem_Ioi.1 hτ).le)
        exact (h14.sub tendsto_const_nhds).norm
      refine le_of_tendsto h12 ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show
          T < τ₂ by linarith))] with τ h13 h14
      exact (h9 τ (le_of_lt h14) h13).le
    have h12 := hst (τ₂ - 1) (by linarith) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h12
    have h13 := h9 (τ₂ - 1) (by linarith) (by linarith)
    have h14 := hEm.2
    have h15 := norm_nonneg (γ s (τ₂ - 1) - z)
    nlinarith
  have hdec : ∀ j : ℕ, ∀ τ, T + j ≤ τ → ‖γ s τ - z‖ ≤ lam⁻¹ ^ j * r := fun j => by
    induction j with
    | zero => intro τ hτ; rw [pow_zero, one_mul]; exact (hstay τ (by simpa using hτ)).le
    | succ j ih =>
      intro τ hτ
      push_cast at hτ
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h8 := hst (τ - 1) (by linarith) (by rw [sub_add_cancel]; exact (hstay τ (by
          linarith)).le)
      rw [sub_add_cancel] at h8
      have h9 := ih (τ - 1) (by linarith)
      calc _ ≤ lam⁻¹ * (lam⁻¹ ^ j * r) := h8.trans (by gcongr)
        _ = _ := by ring
  refine ⟨z, mem_ball_iff_norm.2 (by linarith), hzf, ?_, fun τ hτ => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro e he
    have h8 : Tendsto (fun j : ℕ => lam⁻¹ ^ j * r) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hli0.le hli).mul_const r; rwa
          [zero_mul] at this
    obtain ⟨j, hj⟩ := (h8.eventually (gt_mem_nhds he)).exists
    exact ⟨T + j, fun τ hτ => by rw [dist_eq_norm]; exact (hdec j τ hτ).trans_lt hj⟩
  · have h8 := hstay τ hτ
    have := norm_add_le (γ s τ - z) (z - p); rw [sub_add_sub_cancel] at this
    exact mem_ball_iff_norm.2 (by linarith)

/-- two fixed points of the iterate near a repelling point are equal -/
lemma repel_unique {c₀ p : ℂ} {N : ℕ} (hp : (f c₀)^[N] p = p) (hM : 1 < ‖deriv (f c₀)^[N] p‖)
    : ∃ ρ > 0, ∀ c : ℂ, ‖c - c₀‖ < ρ →
    ∀ u ∈ ball p ρ, ∀ w ∈ ball p ρ, (f c)^[N] u = u → (f c)^[N] w = w → u = w := by
  obtain ⟨ρ, hρ, lam, hlam, hex, -⟩ := repel hp hM
  refine ⟨ρ, hρ, fun c hc u hu w hw h1 h2 => ?_⟩
  have h3 := hex c hc u hu w hw
  rw [h1, h2] at h3
  by_contra h4
  have := norm_pos_iff.2 (sub_ne_zero.2 h4)
  nlinarith

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The ray and its landing point along the path (Section 10.2, first part) -/

/-- **PROVED** (`RayL.raysLand`; [Mil90, Theorem 18.10, Theorem 18.11 and Lemma 18.12];
Douady-Hubbard, Sullivan). For a connected Julia set, a periodic external ray lands
at a repelling or parabolic periodic point; and a ray that lands at a repelling or parabolic
periodic point is periodic. -/
def RaysLand : Prop := ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ c : ℂ, Gr c 0 = 0 → ∀ ϑ : ℝ,
  (∀ m : ℕ, 0 < m → (∃ a : ℤ, 2 ^ m * ϑ - ϑ = a) → ∃ x, Lands Y c ϑ x ∧ (f c)^[m] x = x ∧
    (1 < ‖deriv (f c)^[m] x‖ ∨ ∃ q : ℕ, 0 < q ∧ deriv (f c)^[m] x ^ q = 1)) ∧
  ∀ (x : ℂ) (l : ℕ), 0 < l → (f c)^[l] x = x → (1 < ‖deriv (f c)^[l] x‖ ∨ ∃ q : ℕ,
      0 < q ∧ deriv (f c)^[l] x ^ q = 1) → Lands Y c ϑ x →
    ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ, 2 ^ m * ϑ - ϑ = a

/-- The dynamics at the root `ψ(1)` of a satellite component of period `n`, for the cycles and the
rays. -/
structure RootRays (Y : ℂ → ℂ → ℂ) (c : ℂ) (n : ℕ) : Prop where
  /-- **ACCEPTED** ([Mil00b, 6.1 and its proof]; Fatou): every cycle other than the parabolic one
  repels; the parabolic cycle has period `n₋ ∣ n` -/
  cycles : ∀ (x : ℂ) (l : ℕ), 0 < l → (f c)^[l] x = x → 1 < ‖deriv (f c)^[l] x‖ ∨ (f c)^[n] x = x
  /-- **NEW** ([Jas26b, Section 10.2], from [Mil90, 7.2 and 7.10]; compare [Mil00b, Section 4]):
  "the rays that land on the parabolic cycle are fixed by `fⁿ`" -/
  rays : ∀ (ϑ : ℝ) (x : ℂ) (l : ℕ), 0 < l → (f c)^[l] x = x → Lands Y c ϑ x → (∃ q : ℕ,
      0 < q ∧ deriv (f c)^[l] x ^ q = 1) →
    ∃ a : ℤ, 2 ^ n * ϑ - ϑ = a

section
variable {Y : ℂ → ℂ → ℂ} {c : ℂ}

lemma uc_add_int (ϑ : ℝ) (a : ℤ) : uc (ϑ + a) = uc ϑ := by
  rw [uc, uc, exp_eq_exp_iff_exists_int]; exact ⟨a, by push_cast; ring⟩

lemma ray_add_int (ϑ : ℝ) (a : ℤ) (d : ℝ) : ray Y c (ϑ + a) d = ray Y c ϑ d := by rw [ray, ray,
    wd, wd, uc_add_int]

lemma iter_ray (hY : Ext Y) (h0 : Gr c 0 = 0) (ϑ d : ℝ) (m : ℕ) : (f c)^[m] (ray Y c ϑ d) =
    ray Y c (2 ^ m * ϑ) (d - m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, f_ray hY h0]; congr 1 <;> push_cast <;> ring

lemma iter_ray_per (hY : Ext Y) (h0 : Gr c 0 = 0) {ϑ : ℝ} {m : ℕ} (h : ∃ a : ℤ, 2 ^ m * ϑ - ϑ = a)
    (d : ℝ) :
    (f c)^[m] (ray Y c ϑ d) = ray Y c ϑ (d - m) := by
  obtain ⟨a, ha⟩ := h
  rw [iter_ray hY h0, show (2 : ℝ) ^ m * ϑ = ϑ + a by linarith, ray_add_int]

/-- a ray that is fixed by `f^m` lands at a fixed point of `f^m` -/
lemma lands_fix (hY : Ext Y) (h0 : Gr c 0 = 0) {ϑ : ℝ} {m : ℕ} (h : ∃ a : ℤ, 2 ^ m * ϑ - ϑ = a)
    {x : ℂ} (hx : Lands Y c ϑ x) : (f c)^[m] x = x := by
  have h1 := (((differentiable_f c).iterate m).continuous.tendsto x).comp hx
  have h2 : Tendsto (fun d : ℝ => d + m) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_nhds_unique (h1.comp h2) (hx.congr fun d => ?_)
  simp only [Function.comp]
  rw [iter_ray_per hY h0 h, add_sub_cancel_right]

end

/-- the multiplier of an iterate at a point of an attracting cycle -/
lemma att_mult {c z μ x : ℂ} {n l i : ℕ} (h : IsCycle c n z μ) (hμ : ‖μ‖ < 1) (hx : (f c)^[i] z =
    x) (hl : 0 < l) (hfix : (f c)^[l] x = x) :
    ‖deriv (f c)^[l] x‖ < 1 := by
  have hmem : x ∈ cyc c n z := hx ▸ h.mem i
  have hfn := h.fix_of_mem hmem
  obtain ⟨μ', hμ', h1⟩ : ∃ μ' : ℂ, ‖μ'‖ < 1 ∧ HasDerivAt (f c)^[n] μ' x := by
    by_cases h0 : μ = 0
    · refine ⟨0, by simp, ?_⟩
      have h2 := iter_deriv c x n
      have h3 : (0 : ℂ) ∈ cyc c n z := h.mult_eq_zero.1 h0
      -- `0` is on the orbit of `x`
      obtain ⟨j, hj⟩ := IsCycle.exists_of_mem h3
      obtain ⟨e, he⟩ : ∃ e : ℕ, (f c)^[e] x = 0 := by
        refine ⟨j + (n * i - i), ?_⟩
        have hin : i ≤ n * i := Nat.le_mul_of_pos_left _ h.pos
        rw [← hx, ← Function.iterate_add_apply, show j + (n * i - i) + i = j + n * i by omega,
            Function.iterate_add_apply, Function.iterate_mul]
        have : Function.IsFixedPt (f c)^[n] z := h.fix
        rw [(this.iterate i).eq, hj]
      have he' : (f c)^[e % n] x = 0 := by
        have h4 : (f c)^[e % n + n * (e / n)] x = 0 := by rwa [Nat.mod_add_div]
        rw [Function.iterate_add_apply, Function.iterate_mul] at h4
        have : Function.IsFixedPt (f c)^[n] x := hfn
        rwa [(this.iterate _).eq] at h4
      rwa [Finset.prod_eq_zero (Finset.mem_range.2 (Nat.mod_lt e h.pos)) (by rw [he', mul_zero])]
          at h2
    · exact ⟨μ, hμ, h.hasDerivAt h0 hmem⟩
  have h2 : HasDerivAt (f c)^[l] (deriv (f c)^[l] x) x := ((differentiable_f c).iterate l
      x).hasDerivAt
  have h3 := HasDerivAt.iterate x h1 hfn l
  have h4 := HasDerivAt.iterate x h2 hfix n
  rw [← Function.iterate_mul] at h3 h4
  rw [mul_comm l n] at h4
  have h5 := h3.unique h4
  by_contra! h6
  have h7 : 1 ≤ ‖deriv (f c)^[l] x ^ n‖ := by rw [norm_pow]; exact one_le_pow₀ h6
  have h8 : ‖μ' ^ l‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hμ' hl.ne'
  rw [h5] at h8; linarith

/-- `c(s)` lies in the Mandelbrot set also for `|μ| = 1` -/
lemma G_zero' {κ εF : ℝ} (hε : 0 < εF) (h41 : L41 κ εF) {ψ : ℂ → ℂ} {n : ℕ} (h : Comp κ ψ n)
    {μ : ℂ} (hμ : ‖μ‖ ≤ 1) : Gr (ψ μ) 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (Gr_nonneg _ _)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  have h0 : 0 < εF / ((j + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have h1 := (h41 ψ n h (j + 2) μ (by omega) (by linarith)).1
  have h2 : ((2 : ℝ) ^ ((j + 2) * n))⁻¹ ≤ (1 / 2) ^ j := by
    rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
    have := h.n_pos; nlinarith
  linarith

section
variable {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {κ : ℝ}

lemma rs_mem' {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : 0 ≤ rs s ∧ rs s ≤ 1 :=
  by
  unfold rs
  have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  exact
    ⟨div_nonneg (by linarith) (by positivity), by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg s]⟩

lemma rs_lt' {s : ℝ} (h0 : s ≠ 0) : rs s < 1 := by
  unfold rs; rw [div_lt_one (by positivity)]; have := sq_pos_of_ne_zero h0; linarith

/-- every parameter of the path is `ψ_{H⁻}(μ)` or `ψ_H(μ)` with `|μ| = r` -/
lemma cc_cases (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : ∃ μ : ℂ, ‖μ‖ = rs s ∧ (cc ψp ψ ξ
    s = ψp μ ∨ cc ψp ψ ξ s = ψ μ) := by
  have hr := (rs_mem' hs).1
  unfold cc
  split_ifs
  · exact ⟨rs s * ξ, by rw [norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg hr], Or.inl rfl⟩
  · exact ⟨rs s, by rw [norm_real, Real.norm_of_nonneg hr], Or.inr rfl⟩

lemma cc_cont (hκ : 0 < κ) (hcp : Comp κ ψp nm) (hcs : Comp κ ψ (k * nm)) (hξ : ‖ξ‖ = 1)
    (h11 : ψ 1 = ψp ξ) :
    ContinuousOn (cc ψp ψ ξ) (Icc (-1) 1) := by
  have h1 : ContinuousOn (fun s : ℝ => ψp (rs s * ξ)) (Icc (-1) 1) := fun s hs => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := ψp) (f := fun s : ℝ => (rs s :
        ℂ) * ξ) ?_ ?_)
    · refine (hcp.analytic ?_).continuousAt
      rw [norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg (rs_mem' hs).1]; linarith
          [(rs_mem' hs).2]
    · exact ((continuous_ofReal.comp continuous_rs).mul continuous_const).continuousAt
  have h2 : ContinuousOn (fun s : ℝ => ψ (rs s)) (Icc (-1) 1) := fun s hs => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := ψ) (f := fun s : ℝ => (rs s :
        ℂ)) ?_ ?_)
    · refine (hcs.analytic ?_).continuousAt
      rw [norm_real, Real.norm_of_nonneg (rs_mem' hs).1]; linarith [(rs_mem' hs).2]
    · exact (continuous_ofReal.comp continuous_rs).continuousAt
  unfold cc
  refine ContinuousOn.if (fun s hs => ?_) (h1.mono inter_subset_left) (h2.mono inter_subset_left)
  have h3 : frontier {s : ℝ | s ≤ 0} = {0} := frontier_Iic
  rw [h3] at hs
  rw [mem_singleton_iff.1 hs.2, rs_zero, ofReal_one, one_mul, h11]

lemma cc_G {εF : ℝ} (hε : 0 < εF) (h41 : L41 κ εF) (hcp : Comp κ ψp nm) (hcs : Comp κ ψ (k * nm))
    (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    Gr (cc ψp ψ ξ s) 0 = 0 := by
  obtain ⟨μ, h1, h2 | h2⟩ := cc_cases (ψp := ψp) (ψ := ψ) hξ hs <;> rw [h2]
  · exact G_zero' hε h41 hcp (by rw [h1]; exact (rs_mem' hs).2)
  · exact G_zero' hε h41 hcs (by rw [h1]; exact (rs_mem' hs).2)

/-- **Section 10.2, first part**: "The landing point stays repelling, also at the root. … The ray,
with its landing point, depends continuously on `s`, and the
landing point keeps the exact period." Here `ϑ` is periodic under doubling, and not fixed by `2ⁿ`.
-/
theorem rays_follow (hκ : 0 < κ) {εF : ℝ} (hε : 0 < εF) (h41 : L41 κ εF) (hcp : Comp κ ψp nm)
    (hcs : Comp κ ψ (k * nm)) (hξ : ‖ξ‖ = 1) (h11 : ψ 1 = ψp ξ)
    (hRL : RaysLand) {Y : ℂ → ℂ → ℂ} (hY : Ext Y) (hR : RootRays Y (ψ 1) (k * nm)) {ϑ : ℝ} {m : ℕ}
        (hm : 0 < m) (hϑ : ∃ a : ℤ, 2 ^ m * ϑ - ϑ = a)
    (hϑn : ¬ ∃ a : ℤ, 2 ^ (k * nm) * ϑ - ϑ = a) (h1 : ∀ x, Lands Y (cc ψp ψ ξ 1) ϑ x → (f (cc ψp ψ
        ξ 1))^[k * nm] x ≠ x) :
    ∃ x : ℝ → ℂ, (∀ s ∈ Icc (-1 : ℝ) 1, Lands Y (cc ψp ψ ξ s) ϑ (x s)) ∧ ContinuousOn x (Icc (-1)
        1) ∧
      (∀ d : ℝ, ContinuousOn (fun p : ℝ × ℝ => rfun Y (cc ψp ψ ξ p.1) ϑ d (x p.1) p.2) (Icc (-1)
          1 ×ˢ Icc 0 1)) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, (f (cc ψp ψ ξ s))^[m] (x s) = x s ∧ 1 < ‖deriv (f (cc ψp ψ ξ s))^[m]
          (x s)‖ ∧ (f (cc ψp ψ ξ s))^[k * nm] (x s) ≠ x s) := by
  have hG : ∀ s ∈ Icc (-1 : ℝ) 1, Gr (cc ψp ψ ξ s) 0 = 0 := fun s hs => cc_G hε h41 hcp hcs hξ hs
  have hcc := cc_cont hκ hcp hcs hξ h11
  -- the ray lands at a repelling point
  have hland : ∀ s : ℝ, ∃ x : ℂ, s ∈ Icc (-1 : ℝ) 1 → Lands Y (cc ψp ψ ξ s) ϑ x ∧ (f (cc ψp ψ ξ
      s))^[m] x = x ∧ 1 < ‖deriv (f (cc ψp ψ ξ s))^[m] x‖ := by
    intro s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    swap; · exact ⟨0, fun h => absurd h hs⟩
    obtain ⟨x, h2, h3, h4⟩ := (hRL Y hY _ (hG s hs) ϑ).1 m hm hϑ
    refine ⟨x, fun _ => ⟨h2, h3, h4.resolve_right fun h5 => ?_⟩⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · have hc0 : cc ψp ψ ξ 0 = ψ 1 := by rw [cc, ite_eq_left le_rfl, rs_zero, ofReal_one, one_mul,
        h11]
      rw [hc0] at h2 h3 h5
      exact hϑn (hR.rays ϑ x m hm h3 h2 h5)
    · have hr : rs s < 1 := rs_lt' hs0
      obtain ⟨q, hq, h6⟩ := h5
      have h7 : ‖deriv (f (cc ψp ψ ξ s))^[m] x‖ = 1 := by
        have : ‖deriv (f (cc ψp ψ ξ s))^[m] x‖ ^ q = 1 := by rw [← norm_pow, h6, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').1 this
      obtain ⟨n', w, μ, hw, hμ⟩ : ∃ (n' : ℕ) (w μ : ℂ), IsCycle (cc ψp ψ ξ s) n' w μ ∧ ‖μ‖ < 1 := by
        obtain ⟨μ, h8, h9 | h9⟩ := cc_cases (ψp := ψp) (ψ := ψ) hξ hs
        · obtain ⟨w, hw⟩ := hcp.att μ (by rwa [h8]); exact ⟨_, w, μ, h9 ▸ hw, by rwa [h8]⟩
        · obtain ⟨w, hw⟩ := hcs.att μ (by rwa [h8]); exact ⟨_, w, μ, h9 ▸ hw, by rwa [h8]⟩
      have h8 : 1 < ‖deriv (f (cc ψp ψ ξ s))^[m] x‖ := AMap.repelling (c := cc ψp ψ ξ s) (w := w)
          (n := n') hw.pos hm hw.fix
        (by change ‖deriv (f (cc ψp ψ ξ s))^[n'] w‖ < 1; rwa [hw.mult]) h3 fun i hi => by
          have := att_mult hw hμ (i := i) hi hm h3
          linarith
      linarith
  choose x hx using hland
  have hr2 : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1 : ℝ) 1 → ContinuousWithinAt (fun p : ℝ × ℝ => ray Y (cc ψp
      ψ ξ p.1) ϑ p.2) (Icc (-1) 1 ×ˢ univ) p := fun p hp => by
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => (wd ϑ p.2, cc ψp ψ ξ p.1)) (Icc (-1) 1 ×ˢ univ)
        p := by
      refine ContinuousWithinAt.prodMk ((continuous_wd ϑ).comp continuous_snd).continuousWithinAt ?_
      exact (hcc p.1 hp).comp continuousWithinAt_fst fun q hq => hq.1
    refine ContinuousWithinAt.comp (g := fun q : ℂ × ℂ => Y q.1 q.2) (f := fun p : ℝ × ℝ => (wd ϑ
        p.2, cc ψp ψ ξ p.1))
      (hY.cont _ ⟨one_lt_wd ϑ p.2, ?_⟩) h2 fun q hq => ⟨one_lt_wd ϑ q.2, ?_⟩
    · simp only [hG _ hp]; exact Real.log_pos (one_lt_wd ϑ _)
    · simp only [hG _ hq.1]; exact Real.log_pos (one_lt_wd ϑ _)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- the tails of the ray
  have htail : ∀ s₀ ∈ Icc (-1 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∃ T : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1,
      |s - s₀| < δ → x s ∈ ball (x s₀) ε ∧
      ∀ d, T ≤ d → ray Y (cc ψp ψ ξ s) ϑ d ∈ ball (x s₀) ε := by
    intro s₀ hs₀ ε hε
    obtain ⟨h2, h3, h4⟩ := hx s₀ hs₀
    have hmt : Tendsto (fun τ : ℝ => (m : ℝ) * τ) atTop atTop := tendsto_id.const_mul_atTop hm0
    obtain ⟨δ, hδ, T, -, h5⟩ := tails hs₀ (hcc s₀ hs₀) h3 h4 (γ := fun s τ => ray Y (cc ψp ψ ξ s)
        ϑ (m * τ)) (T₀ := 0) (fun p hp => by
        refine ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => ray Y (cc ψp ψ ξ p.1) ϑ p.2) (f :=
            fun p : ℝ × ℝ => (p.1, m * p.2)) (hr2 _ hp.1)
          (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩)
      (fun s hs τ _ => by rw [iter_ray_per hY (hG s hs) hϑ]; congr 1; ring) (h2.comp hmt) ε hε
    refine ⟨δ, hδ, m * T, fun s hs hsδ => ?_⟩
    obtain ⟨z, hz, -, h6, h7⟩ := h5 s hs hsδ
    have h8 : z = x s := tendsto_nhds_unique h6 ((hx s hs).1.comp hmt)
    refine ⟨h8 ▸ hz, fun d hd => ?_⟩
    have h9 := h7 (d / m) (by rw [le_div_iff₀ hm0]; linarith)
    rwa [mul_div_cancel₀ _ hm0.ne'] at h9
  have hxc : ContinuousOn x (Icc (-1) 1) := fun s₀ hs₀ => by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, _, h2⟩ := htail s₀ hs₀ ε hε
    exact ⟨δ, hδ, fun s hs h => (h2 s hs (by rwa [Real.dist_eq] at h)).1⟩
  refine ⟨x, fun s hs => (hx s hs).1, hxc, fun d => ?_, ?_⟩
  · -- joint continuity up to the landing point
    rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
    rcases (show (0 : ℝ) ≤ t₀ from ht₀.1).eq_or_lt with h0 | h0
    · subst h0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, T, h2⟩ := htail s₀ hs₀ ε hε
      have h3 : 0 < 1 / (|T - d| + 1) := by positivity
      refine ⟨min δ (1 / (|T - d| + 1)), lt_min hδ h3, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht⟩ hst
      rw [Prod.dist_eq, max_lt_iff] at hst
      simp only [Real.dist_eq, sub_zero] at hst
      obtain ⟨h4, h5⟩ := h2 s hs (hst.1.trans_le (min_le_left _ _))
      have e0 : rfun Y (cc ψp ψ ξ s₀) ϑ d (x s₀) 0 = x s₀ := by simp [rfun]
      simp only [e0]
      rw [rfun]; split_ifs with h6
      · exact h4
      · have h6 := not_le.1 h6
        refine h5 _ ?_
        have h7 : t < 1 / (|T - d| + 1) := by have := hst.2.trans_le (min_le_right _ _); rwa
            [abs_of_pos h6] at this
        have h8 : |T - d| + 1 < 1 / t := by rw [lt_div_iff₀ h6]; rw
            [lt_div_iff₀ (by positivity)] at h7; linarith
        have := le_abs_self (T - d)
        linarith
    · have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => ray Y (cc ψp ψ ξ p.1) ϑ (d + (1 / p.2 - 1)))
        (Icc (-1) 1 ×ˢ Icc 0 1) (s₀, t₀) := by
        refine ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => ray Y (cc ψp ψ ξ p.1) ϑ p.2) (f :=
            fun p : ℝ × ℝ => (p.1, d + (1 / p.2 - 1))) (hr2 _ hs₀)
          ?_ fun q hq => ⟨hq.1, mem_univ _⟩
        refine ContinuousAt.continuousWithinAt (continuousAt_fst.prodMk ?_)
        exact continuousAt_const.add ((continuousAt_const.div continuousAt_snd h0.ne').sub
            continuousAt_const)
      refine h2.congr_of_eventuallyEq ?_ (by rw [rfun, ite_eq_right (not_le.2 h0)])
      have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, t₀), 0 < p.2 := continuousAt_snd.eventually (lt_mem_nhds h0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3] with p hp
      rw [rfun, ite_eq_right (not_le.2 hp)]
  · -- the exact period
    set A : Set ℝ := Icc (-1) 1
    have hpre : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    set g : A → ℂ := fun s => (f (cc ψp ψ ξ s))^[k * nm] (x s) with hg
    have hxA : Continuous fun s : A => x s := continuousOn_iff_continuous_domRestrict.1 hxc
    have hcA : Continuous fun s : A => cc ψp ψ ξ s := continuousOn_iff_continuous_domRestrict.1 hcc
    have hgc : Continuous g := (continuous_iter (k * nm)).comp (hcA.prodMk hxA)
    have hcl : IsClopen {s : A | g s = x s} := by
      refine ⟨isClosed_eq hgc hxA, isOpen_iff_mem_nhds.2 fun s₀ h2 => ?_⟩
      obtain ⟨-, h3, h4⟩ := hx s₀ s₀.property
      obtain ⟨ρ, hρ, h5⟩ := repel_unique h3 h4
      filter_upwards [(Metric.tendsto_nhds.1 (hcA.tendsto s₀)) ρ hρ, (Metric.tendsto_nhds.1
          (hxA.tendsto s₀)) ρ hρ,
        (Metric.tendsto_nhds.1 (hgc.tendsto s₀)) ρ hρ] with s h6 h7 h8
      have h9 : g s₀ = x s₀ := h2
      rw [h9] at h8
      refine h5 _ (by rwa [dist_eq_norm] at h6) _ h8 _ h7 ?_ (hx s s.property).2.1
      simp only [hg]
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, (hx s s.property).2.1]
    have h1m : (1 : ℝ) ∈ A := by constructor <;> norm_num
    intro s hs
    obtain ⟨-, h3, h4⟩ := hx s hs
    refine ⟨h3, h4, fun h5 => ?_⟩
    rcases isClopen_iff.1 hcl with h6 | h6
    · have : (⟨s, hs⟩ : A) ∈ ({s : A | g s = x s} : Set A) := h5
      rw [h6] at this; exact this
    · have : (⟨1, h1m⟩ : A) ∈ ({s : A | g s = x s} : Set A) := by rw [h6]; trivial
      exact h1 (x 1) (hx 1 h1m).1 this
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The return in the half-plane coordinate: Lemma 10.2(a) -/

/-- `b` as a function of `v = i(1-b)/(q(1+b))` -/
noncomputable def bt (q : ℝ) (v : ℂ) : ℂ := (1 + Complex.I * q * v) / (1 - Complex.I * q * v)

/-- `v = i(1-b)/(q(1+b))` -/
noncomputable def vt (q : ℝ) (b : ℂ) : ℂ := Complex.I * (1 - b) / (q * (1 + b))

/-- `g(v) = v - 1/v` -/
noncomputable def gg (v : ℂ) : ℂ := v - 1 / v

lemma vt_bt {q : ℝ} (hq : q ≠ 0) {v : ℂ} (h : 1 - Complex.I * q * v ≠ 0) : vt q (bt q v) = v := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have e1 : 1 - bt q v = -(2 * Complex.I * q * v) / (1 - Complex.I * q * v) :=
      by rw [bt]; field_simp; ring
  have e2 : 1 + bt q v = 2 / (1 - Complex.I * q * v) := by rw [bt]; field_simp; ring
  rw [vt, e1, e2]
  field_simp
  linear_combination (-v) * I_sq

lemma bt_vt {q : ℝ} (hq : q ≠ 0) {b : ℂ} (h : 1 + b ≠ 0) : bt q (vt q b) = b := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have e : Complex.I * q * vt q b = -((1 - b) / (1 + b)) := by
    rw [vt]; field_simp; linear_combination (1 - b) * I_sq
  rw [bt, e]
  have e1 : 1 + -((1 - b) / (1 + b)) = 2 * b / (1 + b) := by field_simp; ring
  have e2 : 1 - -((1 - b) / (1 + b)) = 2 / (1 + b) := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ h]; ring

lemma den_ne {q : ℝ} (hq : 0 ≤ q) {v : ℂ} (hv : 0 ≤ v.im) : 1 - Complex.I * q * v ≠ 0 := fun h => by
  have := congrArg re h
  simp at this
  nlinarith [mul_nonneg hq hv]

/-- the coordinate `chi` of the earlier sections -/
lemma chi_cay {q : ℝ} (hq : 0 ≤ q) {v : ℂ} (hv : 0 ≤ v.im) : chi q (cay v) = bt q v := by
  have h1 := add_I_ne hv
  have h2 := den_ne hq hv
  have h3 : (Complex.I + q * v) ≠ 0 := fun h => h2 (by linear_combination (-Complex.I)
      * h + (1 : ℂ) * I_sq)
  have e1 : 1 - cay v = 2 * Complex.I / (v + Complex.I) := by rw [cay]; field_simp; ring
  have e2 : 1 + cay v = 2 * v / (v + Complex.I) := by rw [cay]; field_simp; ring
  have e3 : (1 - cay v) - q * (1 + cay v) = 2 * (Complex.I - q * v) / (v + Complex.I) :=
      by rw [e1, e2]; ring
  have e4 : (1 - cay v) + q * (1 + cay v) = 2 * (Complex.I + q * v) / (v + Complex.I) :=
      by rw [e1, e2]; ring
  rw [chi, e3, e4, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ two_ne_zero, bt,
      div_eq_div_iff h3 h2]
  linear_combination (-2 * q * v) * I_sq

lemma normSq_bt {q : ℝ} {v : ℂ} (h : 1 - Complex.I * q * v ≠ 0) : ‖1 - Complex.I * q * v‖ ^ 2 * (1
    - ‖bt q v‖ ^ 2) = 4 * q * v.im := by
  have h1 : ‖1 - Complex.I * q * v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h)
  rw [bt, norm_div, div_pow, mul_sub, mul_div_cancel₀ _ h1, mul_one, ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp; ring

lemma bt_lt {q : ℝ} (hq : 0 < q) {v : ℂ} (hv : 0 < v.im) : ‖bt q v‖ < 1 := by
  have h := den_ne hq.le hv.le
  have h1 := normSq_bt h
  have h2 : 0 < ‖1 - Complex.I * q * v‖ ^ 2 := by have := norm_pos_iff.2 h; positivity
  have h3 : 0 < 4 * q * v.im := by positivity
  have h4 : 0 < 1 - ‖bt q v‖ ^ 2 := by by_contra! h5; nlinarith
  nlinarith [norm_nonneg (bt q v)]

lemma bt_real {q : ℝ} (hq : 0 < q) {v : ℂ} (hv : v.im = 0) : ‖bt q v‖ = 1 := by
  have h := den_ne hq.le hv.ge
  have h1 := normSq_bt h
  have h2 : ‖1 - Complex.I * q * v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h)
  rw [hv, mul_zero] at h1
  have h4 := (mul_eq_zero.1 h1).resolve_left h2
  have h5 : ‖bt q v‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5

lemma vt_im {q : ℝ} (hq : 0 < q) {b : ℂ} (h : 1 + b ≠ 0) : (vt q b).im = (1 - ‖b‖ ^ 2)
    / (q * ‖1 + b‖ ^ 2) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : 1 - Complex.I * q * vt q b = 2 / (1 + b) :=
    by rw [vt]; field_simp; linear_combination (-(1 - b)) * I_sq
  have h1 : 1 - Complex.I * q * vt q b ≠ 0 := by rw [e]; exact div_ne_zero two_ne_zero h
  have h2 := normSq_bt h1
  rw [bt_vt hq.ne' h, e, norm_div, Complex.norm_two] at h2
  have h3 : 0 < ‖1 + b‖ := norm_pos_iff.2 h
  rw [eq_div_iff (by positivity)]
  field_simp at h2
  linarith

lemma rs_sub (q : ℝ) : 1 - rs q = 2 * q ^ 2 / (1 + q ^ 2) := by rw [rs]; field_simp; ring

lemma fr1 {R S N D : ℂ} (hS : S ≠ 0) (hD : D ≠ 0) : 1 - R / S * (N / D) = (S * D - R * N)
    / (S * D) := by field_simp
lemma fr2 {R S N D : ℂ} (hS : S ≠ 0) (hD : D ≠ 0) : R / S - N / D = (R * D - N * S) / (S * D) :=
    by field_simp

/-- the denominator of `Q_r` in the coordinate `v` -/
lemma Qr_den {q : ℝ} {v : ℂ} (h : 1 - Complex.I * q * v ≠ 0) :
    1 - rs q * bt q v = -(2 * Complex.I * q * (v + Complex.I * q)) / ((1 + q ^ 2)
        * (1 - Complex.I * q * v)) := by
  have h1 : (1 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show (1 + q ^ 2 : ℝ) ≠ 0 by positivity)
  rw [rs, bt]; push_cast
  rw [fr1 h1 h]; congr 1; linear_combination (2 * (q : ℂ) ^ 2) * I_sq

/-- "In the coordinate `v` the map `Q_r` becomes `(v - 1/v)/(1 + s²)`" -/
lemma Qr_bt {q : ℝ} (hq : 0 < q) {v : ℂ} (hv : v ≠ 0) (h : 1 - Complex.I * q * v ≠ 0)
    (h2 : v + Complex.I * q ≠ 0) :
    Qr (rs q) (bt q v) = bt q (gg v / (1 + q ^ 2)) := by
  have h1 : (1 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show (1 + q ^ 2 : ℝ) ≠ 0 by positivity)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : (rs q : ℂ) - bt q v = -(2 * q * (q + Complex.I * v)) / ((1 + q ^ 2) * (1 - Complex.I *
      q * v)) := by
    rw [rs, bt]; push_cast
    rw [fr2 h1 h]; congr 1; ring
  have h3 : (2 * Complex.I * q * (v + Complex.I * q)) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      two_ne_zero I_ne_zero) hq') h2
  have e2 : ((rs q : ℂ) - bt q v) / (1 - rs q * bt q v) = (v - Complex.I * q) / (v + Complex.I *
      q) := by
    rw [e1, Qr_den h, div_div_div_cancel_right₀ (mul_ne_zero h1 h), neg_div_neg_eq,
        div_eq_div_iff h3 h2]
    linear_combination (2 * (q : ℂ) * (v + Complex.I * q) * q) * I_sq
  have e3 : (1 + q ^ 2) * v * (1 - Complex.I * q * (gg v / (1 + q ^ 2))) = (1 - Complex.I * q * v)
      * (v + Complex.I * q) := by
    rw [gg]; field_simp; linear_combination ((q : ℂ) ^ 2 * v) * I_sq
  have e4 : (1 + q ^ 2) * v * (1 + Complex.I * q * (gg v / (1 + q ^ 2))) = (1 + Complex.I * q * v)
      * (v - Complex.I * q) := by
    rw [gg]; field_simp; linear_combination ((q : ℂ) ^ 2 * v) * I_sq
  have h4 : (1 + q ^ 2) * v ≠ 0 := mul_ne_zero h1 hv
  rw [Qr, mul_div_assoc, e2, bt, bt, div_mul_div_comm, ← e3, ← e4, mul_div_mul_left _ _ h4]

/-- one return of `H⁻` in the disk coordinate -/
noncomputable def Rx (ξ : ℂ) (q : ℝ) (b : ℂ) : ℂ := ξ * Qr (rs q) b

lemma Qr_diff {r : ℝ} {b : ℂ} (h : 1 - r * b ≠ 0) : DifferentiableAt ℂ (Qr r) b := by
  unfold Qr
  exact (differentiableAt_id.mul (differentiableAt_id.const_sub (r : ℂ))).div
      ((differentiableAt_id.const_mul (r : ℂ)).const_sub 1) h

lemma bt_sub_one {q A : ℝ} (hq : 0 ≤ q) {v : ℂ} (hA : ‖v‖ ≤ A) (h : q * A ≤ 1 / 2)
    : 1 / 2 ≤ ‖1 - Complex.I * q * v‖ ∧ ‖bt q v - 1‖ ≤ 4 * A * q := by
  have h1 : ‖Complex.I * q * v‖ ≤ q * A := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hq]; gcongr
  have h2 : 1 / 2 ≤ ‖1 - Complex.I * q * v‖ := by
    have := norm_sub_norm_le 1 (Complex.I * q * v); rw [norm_one] at this; linarith
  refine ⟨h2, ?_⟩
  have h3 : 1 - Complex.I * q * v ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [show bt q v - 1 = 2 * (Complex.I * q * v) / (1 - Complex.I * q * v)
      by rw [bt]; field_simp; ring, norm_div, norm_mul, Complex.norm_two,
    div_le_iff₀ (by linarith)]
  have : 0 ≤ q * A := (norm_nonneg _).trans h1
  nlinarith

/-- "after the `k - 1` further rotations the error in `v` is `O_k(|s|)`": near the points `ξ^j`,
`0 < j < k`, `Q_r` is close to the identity -/
lemma near_orbit {k : ℕ} (hk : 2 ≤ k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {A : ℝ}
    (hA : 0 ≤ A) {q : ℝ} (h0 : 0 < q)
    (hq : q * (k * (6 * k + 4 + 4 * A)) ≤ 1) {v : ℂ} (hv : ‖v‖ ≤ A) : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ‖(Rx ξ q)^[j - 1] (ξ * bt q v) - ξ ^ j * bt q v‖ ≤ ((j - 1 : ℕ) : ℝ) * (6 * k * q ^ 2) ∧
      (j < k → 2 / k ≤ ‖1 - rs q * (Rx ξ q)^[j - 1] (ξ * bt q v)‖) := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hA' : q * A ≤ 1 / 8 := by nlinarith [mul_nonneg h0.le hA, mul_pos h0 (show (0 : ℝ)
      < k by linarith)]
  have hqk : q * k ≤ 1 / 10 := by nlinarith [mul_nonneg h0.le hA, mul_pos h0 (show (0 : ℝ)
      < k by linarith)]
  have hq1 : q ≤ 1 / 20 := by nlinarith
  have hb := (bt_sub_one h0.le hv (by linarith)).2
  have hbn : ‖bt q v‖ ≤ 3 / 2 := by have := norm_add_le (bt q v - 1) 1; rw
      [sub_add_cancel, norm_one] at this; linarith
  have hr : 1 - rs q ≤ 2 * q ^ 2 := by rw [rs_sub]; exact div_le_self (by positivity) (by nlinarith)
  have hr0 : 0 ≤ 1 - rs q := by rw [rs_sub]; positivity
  -- from the first estimate to the second
  have key : ∀ j : ℕ, 1 ≤ j → j < k → ∀ b : ℂ, ‖b - ξ ^ j * bt q v‖ ≤ ((j - 1 : ℕ) : ℝ)
      * (6 * k * q ^ 2) → ‖b‖ ≤ 2 ∧ 2 / k ≤ ‖1 - rs q * b‖ := by
    intro j hj hjk b h1
    have hjk' : ((j - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : j - 1 ≤ k)
    have h2 : ((j - 1 : ℕ) : ℝ) * (6 * k * q ^ 2) ≤ k * (6 * k * q ^ 2) := by gcongr
    have h20 : k * (6 * k * q ^ 2) ≤ 6 / 100 := by nlinarith [mul_pos h0 (show (0 : ℝ)
        < k by linarith)]
    have hbj : ‖ξ ^ j * bt q v‖ = ‖bt q v‖ := by rw [norm_mul, norm_pow, hξ1, one_pow, one_mul]
    have h3 : ‖b‖ ≤ 2 := by have := norm_add_le (b - ξ ^ j * bt q v) (ξ ^ j * bt q v); rw
        [sub_add_cancel, hbj] at this; linarith
    refine ⟨h3, ?_⟩
    have h4 := root_dist hξ (by omega : 0 < j) hjk
    have h5 : 1 - ξ ^ j = (1 - rs q * b) + ((b - ξ ^ j * bt q v) + (ξ ^ j * (bt q v - 1)
        + -(((1 - rs q : ℝ) : ℂ) * b))) := by push_cast; ring
    have h6 : ‖1 - ξ ^ j‖ ≤ ‖1 - rs q * b‖ + (k * (6 * k * q ^ 2) + (4 * A * q + 2 * q ^ 2
        * 2)) := by
      rw [h5]
      refine (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
          (add_le_add (h1.trans h2) ((norm_add_le _ _).trans (add_le_add ?_ ?_)))) _)
      · rw [norm_mul, norm_pow, hξ1, one_pow, one_mul]; exact hb
      · rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr0]; gcongr
    have h7 : k * (6 * k * q ^ 2) + (4 * A * q + 2 * q ^ 2 * 2) ≤ 2 / k := by
      rw [le_div_iff₀ (by linarith)]
      have e : (k * (6 * k * q ^ 2) + (4 * A * q + 2 * q ^ 2 * 2)) * k = q * k * (6 * k *
          (q * k) + 4 * A + 4 * q) := by ring
      rw [e]
      have h8 : 6 * k * (q * k) ≤ 6 * k := mul_le_of_le_one_right (by linarith) (by linarith)
      have h9 : 0 ≤ q * k := by positivity
      have : q * k * (6 * k * (q * k) + 4 * A + 4 * q) ≤ q * k * (6 * k + 4 + 4 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) h9
      nlinarith
    have : 4 / (k : ℝ) = 2 / k + 2 / k := by ring
    linarith
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    have h1 : ‖(Rx ξ q)^[1 - 1] (ξ * bt q v) - ξ ^ 1 * bt q v‖ ≤ ((1 - 1 : ℕ) : ℝ)
        * (6 * k * q ^ 2) := by simp
    exact ⟨h1, fun h => (key 1 le_rfl h _ h1).2⟩
  | succ j hj ih =>
    intro hjk
    obtain ⟨h1, -⟩ := ih (by omega)
    obtain ⟨h2, h3⟩ := key j hj (by omega) _ h1
    set b := (Rx ξ q)^[j - 1] (ξ * bt q v) with hbd
    have e : (Rx ξ q)^[j + 1 - 1] (ξ * bt q v) = ξ * Qr (rs q) b := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, Function.iterate_succ_apply', ← hbd]; rfl
    have hne : 1 - (rs q : ℂ) * b ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3)
    have h4 : ‖Qr (rs q) b - b‖ ≤ 6 * k * q ^ 2 := by
      have h5 : ‖1 + b‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      rw [Qr_sub hne, add_sub_cancel_left, norm_neg, norm_div, norm_mul, norm_mul,
          norm_real, Real.norm_of_nonneg hr0, div_le_iff₀ (norm_pos_iff.2 hne)]
      calc ‖b‖ * (1 - rs q) * ‖1 + b‖ ≤ 2 * (2 * q ^ 2) * 3 := by gcongr
        _ = 6 * k * q ^ 2 * (2 / k) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h6 : ‖(Rx ξ q)^[j + 1 - 1] (ξ * bt q v) - ξ ^ (j + 1) * bt q v‖ ≤ ((j + 1 - 1 :
        ℕ) : ℝ) * (6 * k * q ^ 2) := by
      rw [e, show ξ * Qr (rs q) b - ξ ^ (j + 1) * bt q v = ξ * ((Qr (rs q) b - b)
          + (b - ξ ^ j * bt q v)) by ring, norm_mul, hξ1, one_mul]
      refine (norm_add_le _ _).trans ((add_le_add h4 h1).trans (le_of_eq ?_))
      rw [show j + 1 - 1 = (j - 1) + 1 by omega]; push_cast; ring
    exact ⟨h6, fun h => (key (j + 1) (by omega) h _ h6).2⟩

/-- the return `g_s` in the coordinate `v`; at `s = 0` it is `g(v) = v - 1/v` -/
noncomputable def Gs (ξ : ℂ) (k : ℕ) (s : ℝ) (v : ℂ) : ℂ := if s < 0 then vt (-s) ((Rx ξ (-s))^[k]
    (bt (-s) v)) else gg v / (1 + s ^ 2)

lemma Gs_zero (ξ : ℂ) (k : ℕ) : Gs ξ k 0 = gg := by funext v; simp [Gs]

lemma vt_sub {q : ℝ} (hq : q ≠ 0) {b b' : ℂ} (h : 1 + b ≠ 0) (h' : 1 + b' ≠ 0) :
    vt q b - vt q b' = 2 * Complex.I * (b' - b) / (q * ((1 + b) * (1 + b'))) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [vt, vt]; field_simp; ring

lemma sub_gg {q A : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ A) : ‖z / (1 + q ^ 2)
    - z‖ ≤ A * q := by
  have hq2 : ‖(1 + (q : ℂ) ^ 2)‖ = 1 + q ^ 2 := by
    rw [show (1 + (q : ℂ) ^ 2) = ((1 + q ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]
  have h2 : (1 + (q : ℂ) ^ 2) ≠ 0 := norm_pos_iff.1 (by rw [hq2]; positivity)
  have e2 : z / (1 + q ^ 2) - z = -(z * (q ^ 2 / (1 + q ^ 2))) := by field_simp; ring
  rw [e2, norm_neg, norm_mul, norm_div, hq2, norm_pow, norm_real, Real.norm_of_nonneg h0.le]
  have h3 : q ^ 2 / (1 + q ^ 2) ≤ q := by rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos h0 3]
  exact mul_le_mul hz h3 (by positivity) ((norm_nonneg _).trans hz)

lemma vt_close {q E : ℝ} (h0 : 0 < q) {b b' : ℂ} (h1 : 1 / 2 ≤ ‖1 + b‖) (h2 : 1 ≤ ‖1 + b'‖)
    (h : ‖b - b'‖ ≤ E * q ^ 2) : ‖vt q b - vt q b'‖ ≤ 4 * E * q := by
  have n1 : 1 + b ≠ 0 := norm_pos_iff.1 (by linarith)
  have n2 : 1 + b' ≠ 0 := norm_pos_iff.1 (by linarith)
  have hE : 0 ≤ E * q ^ 2 := (norm_nonneg _).trans h
  rw [vt_sub h0.ne' n1 n2, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two,
      norm_I, norm_real, Real.norm_of_nonneg h0.le, norm_sub_rev,
    div_le_iff₀ (mul_pos h0 (mul_pos (by linarith) (by linarith)))]
  have h9 : (1 / 2 : ℝ) ≤ ‖1 + b‖ * ‖1 + b'‖ := by nlinarith
  calc 2 * 1 * ‖b - b'‖ ≤ 2 * 1 * (E * q ^ 2) := by gcongr
    _ = 4 * (E * q ^ 2) * (1 / 2) := by ring
    _ ≤ 4 * (E * q ^ 2) * (‖1 + b‖ * ‖1 + b'‖) := by gcongr
    _ = _ := by ring
/-- everything about the return for `s < 0`, on the annulus `a ≤ |v| ≤ A` -/
lemma Gs_neg {k : ℕ} (hk : 2 ≤ k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {a A : ℝ} (ha : 0 < a)
    (hA : a ≤ A) : ∃ q₀ > 0, q₀ < a ∧ q₀ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : ℝ, 0 < q → q < q₀ → ∀ v : ℂ, a ≤ ‖v‖ → ‖v‖ ≤ A →
      1 - Complex.I * q * v ≠ 0 ∧ (∀ j < k, 1 - rs q * (Rx ξ q)^[j] (bt q v) ≠ 0)
          ∧ 1 / 2 ≤ ‖1 + (Rx ξ q)^[k] (bt q v)‖ ∧
      ‖vt q ((Rx ξ q)^[k] (bt q v)) - gg v‖ ≤ C * q := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set A' : ℝ := A + 1 / a with hA'
  have hA0 : 0 < A := ha.trans_le hA
  have hA'0 : 0 < A' := by positivity
  set M : ℝ := k * (6 * k + 4 + 4 * A') with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (1 / M) (min (a / 2) (1 / 2)), by positivity, ((min_le_right _ _).trans (min_le_left
      _ _)).trans_lt (by linarith),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num), 24 * k ^ 2 + A',
        by positivity, fun q h0 hq v h1 h2 => ?_⟩
  have hqM : q * M ≤ 1 := by have := hq.le.trans (min_le_left _ _); rwa [le_div_iff₀ hM0] at this
  have hqa : q < a := by have := hq.le.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hqA' : q * A' ≤ 1 / 8 := by nlinarith [mul_pos h0 hA'0, mul_pos h0 (show (0 : ℝ)
      < k by linarith)]
  have hqk : q * k ≤ 1 / 10 := by nlinarith [mul_pos h0 hA'0, mul_pos h0 (show (0 : ℝ)
      < k by linarith)]
  have hq20 : q ≤ 1 / 20 := by nlinarith
  have hv0 : v ≠ 0 := norm_pos_iff.1 (ha.trans_le h1)
  have hAA' : A ≤ A' := by have : 0 < 1 / a := by positivity
                           linarith
  have hd : 1 - Complex.I * q * v ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num)
      (bt_sub_one h0.le h2 (by nlinarith)).1)
  have hd2 : v + Complex.I * q ≠ 0 := fun h => by
    have : ‖v‖ = q := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_I, one_mul,
        norm_real, Real.norm_of_nonneg h0.le]
    linarith
  set v₁ : ℂ := gg v / (1 + q ^ 2) with hv₁
  have hq2 : ‖(1 + (q : ℂ) ^ 2)‖ = 1 + q ^ 2 := by
    rw [show (1 + (q : ℂ) ^ 2) = ((1 + q ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hq20' : (1 + (q : ℂ) ^ 2) ≠ 0 := norm_pos_iff.1 (by rw [hq2]; positivity)
  have hgg : ‖gg v‖ ≤ A' := by
    refine (norm_sub_le _ _).trans (add_le_add h2 ?_)
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le ha h1
  have hv₁A : ‖v₁‖ ≤ A' := by rw [hv₁, norm_div, hq2]; exact (div_le_self (norm_nonneg
      _) (by nlinarith)).trans hgg
  have hQ : Qr (rs q) (bt q v) = bt q v₁ := Qr_bt h0 hv0 hd hd2
  have hfirst : ∀ j : ℕ, (Rx ξ q)^[j + 1] (bt q v) = (Rx ξ q)^[j] (ξ * bt q v₁) :=
      fun j => by rw [Function.iterate_succ_apply, Rx, hQ]
  have h3 := near_orbit hk hξ hA'0.le h0 hqM hv₁A
  have hb := bt_sub_one h0.le hv₁A (by linarith)
  have hden₁ : 1 - Complex.I * q * v₁ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hb.1)
  obtain ⟨h4, -⟩ := h3 k (by omega) le_rfl
  rw [← hfirst, Nat.sub_add_cancel (by omega : 1 ≤ k), hξ.pow_eq_one, one_mul] at h4
  set b := (Rx ξ q)^[k] (bt q v) with hbd
  have hk1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have h5 : ‖b - bt q v₁‖ ≤ 6 * k ^ 2 * q ^ 2 := h4.trans (by
    calc _ ≤ (k : ℝ) * (6 * k * q ^ 2) := by gcongr
      _ = _ := by ring)
  have h50 : 6 * k ^ 2 * q ^ 2 ≤ 6 / 100 := by
    have h51 : (q * k) ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (by positivity) hqk 2
    linarith [show 6 * (k : ℝ) ^ 2 * q ^ 2 = 6 * (q * k) ^ 2 by ring]
  have h6 : 1 ≤ ‖1 + bt q v₁‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-(bt q v₁ - 1)); rw [Complex.norm_two, norm_neg,
        show (2 : ℂ) - -(bt q v₁ - 1) = 1 + bt q v₁ by ring] at this
    linarith [hb.2]
  have h7 : 1 / 2 ≤ ‖1 + b‖ := by
    have := norm_sub_norm_le (1 + bt q v₁) (-(b - bt q v₁)); rw [norm_neg, show 1 + bt q v₁ - -(b
        - bt q v₁) = 1 + b by ring] at this
    linarith
  refine ⟨hd, fun j hj => ?_, h7, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Function.iterate_zero, id, Qr_den hd]
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          I_ne_zero) hq') hd2)) (mul_ne_zero hq20' hd)
    · have h8 := (h3 j hj0 hj.le).2 hj
      rw [← hfirst, Nat.sub_add_cancel hj0] at h8
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h8)
  · have h8 := vt_close h0 h7 h6 h5
    rw [vt_bt h0.ne' hden₁] at h8
    have h9 : ‖v₁ - gg v‖ ≤ A' * q := sub_gg h0 (by linarith) hgg
    have := norm_add_le (vt q b - v₁) (v₁ - gg v)
    rw [sub_add_sub_cancel] at this
    linarith [show (24 * (k : ℝ) ^ 2 + A') * q = 4 * (6 * k ^ 2) * q + A' * q by ring]

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-- a family of maps near `v`, holomorphic, jointly continuous with the parameter `s` near `0` -/
def Nice (P : ℝ → ℂ → ℂ) (v : ℂ) : Prop := ∃ ρ > 0, ∃ δ > 0, ContinuousOn (fun q : ℝ × ℂ => P q.1
    q.2) (Ioo (-δ) δ ×ˢ ball v ρ) ∧
  ∀ s ∈ Ioo (-δ) δ, DifferentiableOn ℂ (P s) (ball v ρ)

lemma Nice.comp {P Q : ℝ → ℂ → ℂ} {v : ℂ} (hQ : Nice Q (P 0 v)) (hP : Nice P v) : Nice (fun s => Q
    s ∘ P s) v := by
  obtain ⟨ρ, hρ, δ, hδ, h1, h2⟩ := hP
  obtain ⟨ρ', hρ', δ', hδ', h3, h4⟩ := hQ
  have h0 : ((0 : ℝ), v) ∈ Ioo (-δ) δ ×ˢ ball v ρ := ⟨⟨by linarith, hδ⟩, mem_ball_self hρ⟩
  have hop : IsOpen (Ioo (-δ) δ ×ˢ ball v ρ) := isOpen_Ioo.prod isOpen_ball
  have h5 := ((h1 _ h0).continuousAt (hop.mem_nhds h0)).preimage_mem_nhds (isOpen_ball.mem_nhds
      (mem_ball_self (x := P 0 v) hρ'))
  obtain ⟨r, hr, h6⟩ := Metric.mem_nhds_iff.1 h5
  have hmap : ∀ s w, |s| < r → w ∈ ball v r → P s w ∈ ball (P 0 v) ρ' := fun s w hs hw => h6 (show
      ((s, w) : ℝ × ℂ) ∈ ball ((0 : ℝ), v) r by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]; exact ⟨hs, hw⟩)
  set d := min r (min δ δ') with hd
  have hd0 : 0 < d := by positivity
  have hdr : d ≤ r := min_le_left _ _
  have hdδ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hdδ' : d ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min r ρ, by positivity, d, hd0, ?_, fun s hs => ?_⟩
  · refine ContinuousOn.comp (g := fun q : ℝ × ℂ => Q q.1 q.2) (f := fun q : ℝ × ℂ => (q.1,
      P q.1 q.2)) h3
      (continuousOn_fst.prodMk (h1.mono (prod_mono (Ioo_subset_Ioo (by linarith) hdδ)
          (ball_subset_ball (min_le_right _ _))))) fun q hq => ?_
    have h7 := hq.1
    exact ⟨Ioo_subset_Ioo (by linarith) hdδ' h7, hmap _ _ (abs_lt.2 ⟨by linarith [h7.1],
        by linarith [h7.2]⟩) (ball_subset_ball (min_le_left _ _) hq.2)⟩
  · refine (h4 s (Ioo_subset_Ioo (by linarith) hdδ' hs)).comp ((h2 s (Ioo_subset_Ioo (by linarith)
      hdδ hs)).mono (ball_subset_ball (min_le_right _ _)))
      fun w hw => hmap _ _ (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (ball_subset_ball
          (min_le_left _ _) hw)

section
variable {k : ℕ} {ξ : ℂ}

lemma continuous_bt {q₀ : ℝ} {K : Set ℂ} (h : ∀ q : ℝ, 0 < q → q < q₀ → ∀ v ∈ K, 1 - Complex.I * q
    * v ≠ 0) :
    ContinuousOn (fun p : ℝ × ℂ => bt p.1 p.2) (Ioo 0 q₀ ×ˢ K) := by
  unfold bt
  have h1 : Continuous fun p : ℝ × ℂ => 1 + Complex.I * (p.1 : ℂ) * p.2 := by fun_prop
  have h2 : Continuous fun p : ℝ × ℂ => 1 - Complex.I * (p.1 : ℂ) * p.2 := by fun_prop
  exact h1.continuousOn.div h2.continuousOn fun p hp => h p.1 hp.1.1 hp.1.2 p.2 hp.2

lemma cont_step {S : Set (ℝ × ℂ)} {b r : ℝ × ℂ → ℂ} (hb : ContinuousOn b S) (hr : ContinuousOn r
    S) (h : ∀ p ∈ S, 1 - r p * b p ≠ 0) (ξ : ℂ) :
    ContinuousOn (fun p => ξ * (b p * (r p - b p) / (1 - r p * b p))) S :=
  continuousOn_const.mul ((hb.mul (hr.sub hb)).div (continuousOn_const.sub (hr.mul hb)) h)

lemma cont_vt {S : Set (ℝ × ℂ)} {b : ℝ × ℂ → ℂ} (hb : ContinuousOn b S) (h0 : ∀ p ∈ S, p.1 ≠ 0)
    (h : ∀ p ∈ S, 1 + b p ≠ 0) :
    ContinuousOn (fun p => vt p.1 (b p)) S := by
  unfold vt
  exact (continuousOn_const.mul (continuousOn_const.sub hb)).div
    ((continuous_ofReal.comp continuous_fst).continuousOn.mul (continuousOn_const.add hb))
        fun p hp => mul_ne_zero (by exact_mod_cast h0 p hp) (h p hp)

lemma diff_vt {q : ℝ} (hq : q ≠ 0) {b : ℂ → ℂ} {v : ℂ} (hb : DifferentiableAt ℂ b v)
    (h : 1 + b v ≠ 0) : DifferentiableAt ℂ (fun v => vt q (b v)) v := by
  unfold vt
  exact ((hb.const_sub 1).const_mul _).div ((hb.const_add 1).const_mul _) (mul_ne_zero (by
      exact_mod_cast hq) h)

lemma cont_Rx {q₀ : ℝ} {K : Set ℂ} (h : ∀ q : ℝ, 0 < q → q < q₀ → ∀ v ∈ K, 1 - Complex.I * q * v ≠
    0) (ξ : ℂ) :
    ∀ j : ℕ, (∀ q : ℝ, 0 < q → q < q₀ → ∀ v ∈ K, ∀ i < j, 1 - rs q * (Rx ξ q)^[i] (bt q v) ≠ 0) →
      ContinuousOn (fun p : ℝ × ℂ => (Rx ξ p.1)^[j] (bt p.1 p.2)) (Ioo 0 q₀ ×ˢ K) := by
  intro j
  induction j with
  | zero => intro _; exact continuous_bt h
  | succ j ih =>
    intro hj
    have h1 := ih fun q h0 h1 v hv i hi => hj q h0 h1 v hv i (by omega)
    have h2 : ContinuousOn (fun p : ℝ × ℂ => ((rs p.1 : ℝ) : ℂ)) (Ioo 0 q₀ ×ˢ K) :=
      (continuous_ofReal.comp (continuous_rs.comp continuous_fst)).continuousOn
    refine (cont_step h1 h2 (fun p hp => hj p.1 hp.1.1 hp.1.2 p.2 hp.2 j (by omega))
        ξ).congr fun p _ => ?_
    simp only [Function.iterate_succ_apply']; rfl

lemma diff_Rx {q : ℝ} {v : ℂ} (h : 1 - Complex.I * q * v ≠ 0) (ξ : ℂ) : ∀ j : ℕ, (∀ i < j,
    1 - rs q * (Rx ξ q)^[i] (bt q v) ≠ 0) →
    DifferentiableAt ℂ (fun v => (Rx ξ q)^[j] (bt q v)) v := by
  intro j
  induction j with
  | zero =>
    intro _
    change DifferentiableAt ℂ (fun v => bt q v) v
    unfold bt
    have h1 : DifferentiableAt ℂ (fun v : ℂ => 1 + Complex.I * (q : ℂ) * v) v := by fun_prop
    have h2 : DifferentiableAt ℂ (fun v : ℂ => 1 - Complex.I * (q : ℂ) * v) v := by fun_prop
    exact h1.div h2 h
  | succ j ih =>
    intro hj
    have h1 := ih fun i hi => hj i (by omega)
    have h2 := (DifferentiableAt.comp v (g := Qr (rs q)) (f := fun v => (Rx ξ q)^[j] (bt q v))
        (Qr_diff (hj j (by omega))) h1).const_mul ξ
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [Function.iterate_succ_apply']; rfl

lemma gg_diff {v : ℂ} (h : v ≠ 0) : HasDerivAt gg (1 + 1 / v ^ 2) v := by
  have h1 := (hasDerivAt_id v).sub (hasDerivAt_inv h)
  have e : gg = fun v => id v - v⁻¹ := by funext w; rw [gg, id, one_div]
  rw [e]; convert h1 using 1; rw [one_div]; ring

lemma gg_joint {v : ℂ} (hv : v ≠ 0) : ContinuousAt (fun p : ℝ × ℂ => gg p.2) ((0 : ℝ), v)
    ∧ ∀ s : ℝ, ContinuousAt (fun p : ℝ × ℂ => gg p.2 / (1 + (p.1 : ℂ) ^ 2)) (s, v) := by
  have h2 : ContinuousAt gg v := (gg_diff hv).continuousAt
  have h3 : ∀ s : ℝ, ContinuousAt (fun p : ℝ × ℂ => gg p.2) (s, v) := fun s => ContinuousAt.comp
      (g := gg) (f := Prod.snd) h2 continuousAt_snd
  refine ⟨h3 0, fun s => (h3 s).div ?_ ?_⟩
  · have : Continuous fun p : ℝ × ℂ => 1 + (p.1 : ℂ) ^ 2 := by fun_prop
    exact this.continuousAt
  · exact_mod_cast (show (1 + s ^ 2 : ℝ) ≠ 0 by positivity)

/-- the case `s = 0` -/
lemma joint_zero {G : ℝ → ℂ → ℂ} {v : ℂ} {C' : ℝ} (hv : v ≠ 0) (h0 : G 0 v = gg v)
    (h : ∀ᶠ p : ℝ × ℂ in 𝓝 (0, v), ‖G p.1 p.2 - gg p.2‖ ≤ C' * |p.1|) :
    ContinuousAt (fun p : ℝ × ℂ => G p.1 p.2) (0, v) := by
  have h1 : Tendsto (fun p : ℝ × ℂ => G p.1 p.2 - gg p.2) (𝓝 (0, v)) (𝓝 0) := by
    refine squeeze_zero_norm' h ?_
    have h2 : Continuous fun p : ℝ × ℂ => C' * |p.1| := by fun_prop
    have := h2.tendsto (0, v); simpa using this
  have h2 := h1.add (gg_joint hv).1.tendsto
  rw [ContinuousAt, h0]
  simpa using h2

lemma Gs_neg_cont {q₀ : ℝ} {K : Set ℂ} (hK : IsOpen K)
    (H : ∀ q : ℝ, 0 < q → q < q₀ → ∀ v ∈ K, 1 - Complex.I * q * v ≠ 0 ∧ (∀ j < k,
        1 - rs q * (Rx ξ q)^[j] (bt q v) ≠ 0) ∧ 1 + (Rx ξ q)^[k] (bt q v) ≠ 0)
    {s : ℝ} (h0 : s < 0) (hs : -q₀ < s) {v : ℂ} (hv : v ∈ K) : ContinuousAt (fun p : ℝ × ℂ =>
        Gs ξ k p.1 p.2) (s, v) ∧ DifferentiableAt ℂ (Gs ξ k s) v := by
  constructor
  · have h1 := cont_Rx (q₀ := q₀) (K := K) (fun q h1 h2 w hw => (H q h1 h2 w hw).1)
      ξ k fun q h1 h2 w hw i hi => (H q h1 h2 w hw).2.1 i hi
    have h2 := cont_vt h1 (fun p hp => hp.1.1.ne') fun p hp => (H p.1 hp.1.1 hp.1.2 p.2 hp.2).2.2
    have h3 : ContinuousAt (fun p : ℝ × ℂ => vt (-p.1) ((Rx ξ (-p.1))^[k] (bt (-p.1) p.2)))
        (s, v) := by
      refine ContinuousAt.comp (g := fun p : ℝ × ℂ => vt p.1 ((Rx ξ p.1)^[k] (bt p.1 p.2)))
          (f := fun p : ℝ × ℂ => (-p.1, p.2)) ?_ (by fun_prop)
      exact h2.continuousAt ((isOpen_Ioo.prod hK).mem_nhds ⟨⟨by simpa using h0,
          by simp only; linarith⟩, hv⟩)
    refine h3.congr ?_
    have h4 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, v), p.1 < 0 := continuousAt_fst.eventually (gt_mem_nhds h0)
    filter_upwards [h4] with p hp
    rw [Gs, ite_eq_left hp]
  · have e : Gs ξ k s = fun v => vt (-s) ((Rx ξ (-s))^[k] (bt (-s) v)) := by funext v; rw [Gs,
      ite_eq_left h0]
    obtain ⟨h1, h2, h3⟩ := H (-s) (by linarith) (by linarith) v hv
    rw [e]; exact diff_vt (by linarith) (diff_Rx h1 ξ k h2) h3

/-- **[Jas26b, Lemma 10.2(a)]**: `g_s → g` as `s → 0`, locally uniformly on `ℂ \ {0}`; here with
joint continuity in `(s, v)` -/
theorem lemma_10_2_a (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) {v₀ : ℂ} (hv₀ : v₀ ≠ 0)
    : Nice (Gs ξ k) v₀ := by
  have hn := norm_pos_iff.2 hv₀
  obtain ⟨q₀, hq₀, -, hq1, C, hC, H⟩ := Gs_neg hk hξ (a := ‖v₀‖ / 2) (A := 2 * ‖v₀‖)
      (by positivity) (by linarith)
  have hball : ∀ w ∈ ball v₀ (‖v₀‖ / 2), ‖v₀‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖v₀‖ := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have h1 := norm_sub_norm_le v₀ w; have h2 := norm_sub_norm_le w v₀
    rw [norm_sub_rev] at h1
    constructor <;> linarith
  have H' : ∀ q : ℝ, 0 < q → q < q₀ → ∀ v ∈ ball v₀ (‖v₀‖ / 2), 1 - Complex.I * q * v ≠ 0 ∧ (∀ j <
      k, 1 - rs q * (Rx ξ q)^[j] (bt q v) ≠ 0) ∧
      1 + (Rx ξ q)^[k] (bt q v) ≠ 0 := fun q h1 h2 w hw => by
    obtain ⟨h3, h4, h5, -⟩ := H q h1 h2 w (hball w hw).1 (hball w hw).2
    exact ⟨h3, h4, norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h5)⟩
  have hw0 : ∀ w ∈ ball v₀ (‖v₀‖ / 2), w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith [(hball w
      hw).1])
  have hs2 : ∀ s : ℝ, (1 + (s : ℂ) ^ 2) ≠ 0 := fun s => by exact_mod_cast (show (1 + s ^ 2 : ℝ)
      ≠ 0 by positivity)
  have hgg : ∀ w ∈ ball v₀ (‖v₀‖ / 2), ‖gg w‖ ≤ 2 * ‖v₀‖ + 1 / (‖v₀‖ / 2) := fun w hw => by
    refine (norm_sub_le _ _).trans (add_le_add (hball w hw).2 ?_)
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by positivity) (hball w hw).1
  set C' := max C (2 * ‖v₀‖ + 1 / (‖v₀‖ / 2)) with hC'
  have hest : ∀ s ∈ Ioo (-q₀) q₀, ∀ w ∈ ball v₀ (‖v₀‖ / 2), ‖Gs ξ k s w - gg w‖ ≤ C' * |s| :=
      fun s hs w hw => by
    unfold Gs
    split_ifs with h
    · rw [abs_of_neg h]
      refine (H (-s) (by linarith) (by linarith [hs.1]) w (hball w hw).1 (hball w
          hw).2).2.2.2.trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · rcases (not_lt.1 h).eq_or_lt with h0 | h0
      · subst h0; simp
      · rw [abs_of_pos h0]
        refine (sub_gg h0 (by linarith [hs.2]) (hgg w hw)).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le
  refine ⟨‖v₀‖ / 2, by positivity, q₀, hq₀, ?_, fun s hs => ?_⟩
  · rintro ⟨s, v⟩ ⟨hs, hv⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hmem : Ioo (-q₀) q₀ ×ˢ ball v₀ (‖v₀‖ / 2) ∈ 𝓝 (s, v) := (isOpen_Ioo.prod
        isOpen_ball).mem_nhds ⟨hs, hv⟩
    rcases lt_trichotomy s 0 with h0 | h0 | h0
    · exact (Gs_neg_cont isOpen_ball H' h0 hs.1 hv).1
    · subst h0
      refine joint_zero (C' := C') (hw0 v hv) (by rw [Gs_zero]) ?_
      filter_upwards [hmem] with p hp using hest p.1 hp.1 p.2 hp.2
    · have h3 := (gg_joint (hw0 v hv)).2 s
      refine h3.congr ?_
      have h4 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, v), 0 < p.1 := continuousAt_fst.eventually (lt_mem_nhds h0)
      filter_upwards [h4] with p hp
      rw [Gs, ite_eq_right (not_lt.2 hp.le)]
  · intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : s < 0
    · exact (Gs_neg_cont isOpen_ball H' h0 hs.1 hw).2
    · have e : Gs ξ k s = fun v => gg v / (1 + s ^ 2) := by funext v; rw [Gs, ite_eq_right h0]
      rw [e]; exact (gg_diff (hw0 w hw)).differentiableAt.div_const _

lemma nice_iter (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) {v : ℂ} : ∀ l : ℕ, (∀ i < l, gg^[i] v ≠ 0)
    → Nice (fun s => (Gs ξ k s)^[l]) v := by
  intro l
  induction l with
  | zero => intro _; exact ⟨1, one_pos, 1, one_pos, continuous_snd.continuousOn, fun s _ =>
      differentiableOn_id⟩
  | succ l ih =>
    intro h
    have h1 := ih fun i hi => h i (by omega)
    have h2 : Nice (Gs ξ k) (gg^[l] v) := lemma_10_2_a hk hξ (h l (by omega))
    have e0 : (Gs ξ k 0)^[l] v = gg^[l] v := by rw [Gs_zero]
    rw [← e0] at h2
    have h3 : Nice (fun s => Gs ξ k s ∘ (Gs ξ k s)^[l]) v := Nice.comp (P := fun s => (Gs ξ k
        s)^[l]) (Q := Gs ξ k) h2 h1
    have e : (fun s => (Gs ξ k s)^[l + 1]) = fun s => Gs ξ k s ∘ (Gs ξ k s)^[l] :=
        by funext s; exact Function.iterate_succ' _ _
    rw [e]; exact h3

/-- the return is real on the real line -/
lemma Gs_real (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : -1 < s) {v : ℂ} (hv : v.im = 0) : (Gs ξ k s v).im =
    0 := by
  unfold Gs
  split_ifs with h
  · have h0 : 0 < -s := by linarith
    obtain ⟨hr0, hr1⟩ := rs_mem h0 (by linarith)
    have h1 : ∀ j : ℕ, ‖(Rx ξ (-s))^[j] (bt (-s) v)‖ = 1 := fun j => by
      induction j with
      | zero => exact bt_real h0 hv
      | succ j ih => rw [Function.iterate_succ_apply', Rx, norm_mul, hξ, one_mul]; exact
          norm_Qr_one hr1 hr0.le ih
    by_cases h2 : 1 + (Rx ξ (-s))^[k] (bt (-s) v) = 0
    · rw [vt, h2, mul_zero, div_zero, zero_im]
    · rw [vt_im h0 h2, h1, one_pow, sub_self, zero_div]
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, v = x := ⟨v.re, by apply Complex.ext <;> simp [hv]⟩
    rw [gg, show ((x : ℂ) - 1 / x) / (1 + s ^ 2) = (((x - 1 / x) / (1 + s ^ 2) : ℝ) : ℂ)
        by push_cast; ring, ofReal_im]

lemma Gs_iter_real (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : -1 < s) {v : ℂ} (hv : v.im = 0) (l : ℕ)
    : ((Gs ξ k s)^[l] v).im = 0 := by
  induction l with
  | zero => exact hv
  | succ l ih => rw [Function.iterate_succ_apply']; exact Gs_real hξ hs ih

/-- "`g'(v) = 1 + 1/v²` on the real orbit of `v_*`": the multiplier is real and larger than `1` -/
lemma gg_mult {v : ℂ} (hv : v.im = 0) : ∀ l : ℕ, (∀ i < l, gg^[i] v ≠ 0) → (gg^[l] v).im =
    0 ∧ ∃ M : ℝ, 1 ≤ M ∧ (0 < l → 1 < M) ∧ HasDerivAt gg^[l] (M : ℂ) v := by
  intro l
  induction l with
  | zero => intro _; exact ⟨hv, 1, le_rfl, by omega, by simpa using hasDerivAt_id v⟩
  | succ l ih =>
    intro h
    obtain ⟨h1, M, h2, -, h3⟩ := ih fun i hi => h i (by omega)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, gg^[l] v = x := ⟨(gg^[l] v).re, by apply Complex.ext <;> simp [h1]⟩
    have hx0 : x ≠ 0 := fun h4 => h l (by omega) (by rw [hx, h4, ofReal_zero])
    have h4 := gg_diff (h l (by omega))
    have h5 := h4.comp v h3
    have hx2 : 0 < 1 / x ^ 2 := by positivity
    refine ⟨?_, (1 + 1 / x ^ 2) * M, by nlinarith, fun _ => by nlinarith, ?_⟩
    · rw [Function.iterate_succ_apply', hx, gg, show (x : ℂ) - 1 / x = ((x - 1 / x : ℝ) : ℂ)
        by push_cast; ring, ofReal_im]
    · rw [Function.iterate_succ']; convert h5 using 1; rw [hx]; push_cast; ring
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The inverse branch near `v_*` and the paths `ϖ_s` (proof of Lemma 10.3) -/

/-- near `v` the maps `P_s` are close to one linear map -/
lemma Nice.linear {P : ℝ → ℂ → ℂ} {v M : ℂ} (hP : Nice P v) (hM : HasDerivAt (P 0) M v) {η : ℝ}
    (hη : 0 < η) : ∃ r > 0, ∃ δ > 0,
    ContinuousOn (fun q : ℝ × ℂ => P q.1 q.2) (Ioo (-δ) δ ×ˢ ball v r) ∧
    ∀ s ∈ Ioo (-δ) δ, ∀ w ∈ ball v r, ∀ w' ∈ ball v r, ‖P s w - P s w' - M * (w - w')‖ ≤ η * ‖w -
        w'‖ := by
  obtain ⟨ρ, hρ, δ, hδ, h1, h2⟩ := hP
  have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hd0 := h2 0 h00
  have h3 : ContinuousAt (deriv (P 0)) v := ((hd0.deriv isOpen_ball) v (mem_ball_self
      hρ)).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  obtain ⟨r₁, hr₁, h4⟩ := Metric.continuousAt_iff.1 h3 (η / 2) (by positivity)
  rw [hM.deriv] at h4
  -- uniform closeness on a compact disk
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ closedBall v (3 * ρ / 4), dist (P s w) (P 0 w) < η * ρ / 8 :=
      by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually (P :=
        fun s w => dist (P s w) (P 0 w) < η * ρ / 8) fun w hw => ?_
    have hw' : w ∈ ball v ρ := closedBall_subset_ball (by linarith) hw
    have h6 := (h1 (0, w) ⟨h00, hw'⟩).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h00,
        hw'⟩)
    have h7 : ContinuousAt (fun q : ℝ × ℂ => P 0 q.2) (0, w) :=
      ContinuousAt.comp (g := P 0) (f := Prod.snd) (hd0.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hw')) continuousAt_snd
    exact (h6.dist h7).eventually (gt_mem_nhds (by simp only [dist_self]; positivity))
  obtain ⟨δ₁, hδ₁, h6⟩ := Metric.eventually_nhds_iff.1 h5
  refine ⟨min r₁ (ρ / 2), by positivity, min δ δ₁, by positivity, h1.mono (prod_mono
      (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
    (ball_subset_ball ((min_le_right _ _).trans (by linarith)))), fun s hs w hw w' hw' => ?_⟩
  have hsδ : s ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, min_le_left δ δ₁], hs.2.trans_le (min_le_left _
      _)⟩
  have hs1 : dist s 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1, min_le_right δ δ₁],
        hs.2.trans_le (min_le_right _ _)⟩
  have hsub : ball v (min r₁ (ρ / 2)) ⊆ ball v ρ := ball_subset_ball ((min_le_right _ _).trans (by
      linarith))
  have h7 : ∀ z ∈ ball v (min r₁ (ρ / 2)), ‖deriv (P s) z - M‖ ≤ η := fun z hz => by
    have hz2 : dist z v < ρ / 2 := (mem_ball.1 hz).trans_le (min_le_right _ _)
    have hcb : closedBall z (ρ / 4) ⊆ closedBall v (3 * ρ / 4) := closedBall_subset_closedBall'
        (by linarith)
    have hcb' : closedBall z (ρ / 4) ⊆ ball v ρ := hcb.trans (closedBall_subset_ball (by linarith))
    have hds := (h2 s hsδ).sub hd0
    have h8 : ‖deriv (P s - P 0) z‖ ≤ η * ρ / 8 / (ρ / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        ((hds.mono hcb').diffContOnCl_ball subset_rfl) fun w hw => by
          have := h6 hs1 w (hcb (sphere_subset_closedBall hw)); rw [dist_eq_norm]
              at this; exact this.le
    have e1 : deriv (P s - P 0) z = deriv (P s) z - deriv (P 0) z :=
      deriv_sub ((h2 s hsδ).differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
          (hd0.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
    have e2 : η * ρ / 8 / (ρ / 4) = η / 2 := by field_simp; ring
    rw [e1, e2] at h8
    have h9 := h4 (show dist z v < r₁ from (mem_ball.1 hz).trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h9
    have := norm_add_le (deriv (P s) z - deriv (P 0) z) (deriv (P 0) z - M)
    rw [sub_add_sub_cancel] at this; linarith
  have h8 : ∀ z ∈ ball v (min r₁ (ρ / 2)), HasDerivWithinAt (fun z => P s z - M * z) (deriv (P s)
      z - M) (ball v (min r₁ (ρ / 2))) z := fun z hz => by
    have h9 := ((h2 s hsδ).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have h10 : HasDerivAt (fun z => M * z) M z := by simpa using (hasDerivAt_id z).const_mul M
    exact (h9.sub h10).hasDerivWithinAt
  have h9 := (convex_ball v (min r₁ (ρ / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le h8 h7
      hw' hw
  convert h9 using 2; ring

/-- the data of the inverse branch: `h_s : D → D`, `D` the closed disk of radius `r` about `v` -/
structure Inv (P : ℝ → ℂ → ℂ) (h : ℝ → ℂ → ℂ) (v : ℂ) (M r δ : ℝ) : Prop where
  r_pos : 0 < r
  δ_pos : 0 < δ
  M_gt : 1 < M
  P_cont : ContinuousOn (fun q : ℝ × ℂ => P q.1 q.2) (Ioo (-δ) δ ×ˢ closedBall v r)
  lin : ∀ s ∈ Ioo (-δ) δ, ∀ w ∈ closedBall v r, ∀ w' ∈ closedBall v r, ‖P s w - P s w' - M * (w -
      w')‖ ≤ (M - 1) / 2 * ‖w - w'‖
  maps : ∀ s ∈ Ioo (-δ) δ, MapsTo (h s) (closedBall v r) (closedBall v r)
  inv : ∀ s ∈ Ioo (-δ) δ, ∀ u ∈ closedBall v r, P s (h s u) = u

lemma exists_Inv {P : ℝ → ℂ → ℂ} {v : ℂ} {M : ℝ} (hP : Nice P v) (hM : HasDerivAt (P 0) (M : ℂ) v)
    (hM1 : 1 < M) (hfix : P 0 v = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ h r δ, r ≤ ε ∧ δ ≤ ε ∧ Inv P h v M r δ := by
  have hη : 0 < (M - 1) / 2 := by linarith
  have hM0 : 0 < M := by linarith
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hMn : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM0.le]
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h1, h2⟩ := hP.linear hM hη
  set r := min (r₁ / 2) ε with hr
  have hr0 : 0 < r := by positivity
  have hrr : closedBall v r ⊆ ball v r₁ := closedBall_subset_ball ((min_le_left _ _).trans_lt (by
      linarith))
  have h00 : ((0 : ℝ), v) ∈ Ioo (-δ₁) δ₁ ×ˢ ball v r₁ := ⟨⟨by linarith, hδ₁⟩, mem_ball_self hr₁⟩
  have h3 : ContinuousAt (fun s : ℝ => P s v) 0 := by
    have := (h1 _ h00).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds h00)
    exact ContinuousAt.comp (g := fun q : ℝ × ℂ => P q.1 q.2) (f := fun s : ℝ => (s, v))
        this (by fun_prop)
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.continuousAt_iff.1 h3 ((M - 1) / 2 * r) (by positivity)
  have hv : v ∈ closedBall v r := mem_closedBall_self hr0.le
  set δ := min δ₁ (min δ₂ ε) with hδ
  have hδd : 0 < δ := by positivity
  have hs1 : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-δ₁) δ₁ := fun s hs => ⟨by
    linarith [hs.1, min_le_left δ₁ (min δ₂ ε)], hs.2.trans_le (min_le_left _ _)⟩
  have hs2 : ∀ s ∈ Ioo (-δ) δ, ‖P s v - v‖ < (M - 1) / 2 * r := fun s hs => by
    have h5 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have := h4 (show dist s 0 < δ₂ by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith
        [hs.1], by linarith [hs.2]⟩)
    rwa [hfix, dist_eq_norm] at this
  -- solve `P_s(w) = u` by contraction
  have hex : ∀ s u, ∃ w, s ∈ Ioo (-δ) δ → u ∈ closedBall v r → w ∈ closedBall v r ∧ P s w = u :=
      fun s u => by
    by_cases hs : s ∈ Ioo (-δ) δ; swap; · exact ⟨0, fun h => absurd h hs⟩
    by_cases hu : u ∈ closedBall v r; swap; · exact ⟨0, fun _ h => absurd h hu⟩
    let N : ℂ → ℂ := fun w => w - (P s w - u) / M
    have hN : ∀ w ∈ closedBall v r, ∀ w' ∈ closedBall v r, ‖N w - N w'‖ ≤ (M - 1)
        / 2 / M * ‖w - w'‖ := fun w hw w' hw' => by
      have h5 := h2 s (hs1 s hs) w (hrr hw) w' (hrr hw')
      have e : N w - N w' = -((P s w - P s w' - M * (w - w')) / M) :=
          by simp only [N]; field_simp; ring
      rw [e, norm_neg, norm_div, hMn, div_le_iff₀ hM0]
      calc _ ≤ _ := h5
        _ = _ := by field_simp
    have hNv : ‖N v - v‖ ≤ (M + 1) / 2 / M * r := by
      rw [show N v - v = -(((P s v - v) - (u - v)) / M) by simp only [N]; ring, norm_neg,
          norm_div, hMn, div_le_iff₀ hM0]
      have h5 := norm_sub_le (P s v - v) (u - v)
      have h6 := hs2 s hs
      have h7 := mem_closedBall_iff_norm.1 hu
      calc _ ≤ (M - 1) / 2 * r + r := by linarith
        _ = _ := by field_simp; ring
    have hmaps : MapsTo N (closedBall v r) (closedBall v r) := fun w hw => by
      have h5 := hN w hw v hv
      have h6 := norm_add_le (N w - N v) (N v - v)
      rw [sub_add_sub_cancel] at h6
      have h7 := mem_closedBall_iff_norm.1 hw
      rw [mem_closedBall_iff_norm]
      have h8 : (M - 1) / 2 / M * ‖w - v‖ ≤ (M - 1) / 2 / M * r := by gcongr
      calc _ ≤ (M - 1) / 2 / M * r + (M + 1) / 2 / M * r := by linarith
        _ = r := by field_simp; ring
    have hK : (M - 1) / 2 / M < 1 := by rw [div_lt_one hM0]; linarith
    have hcon : ContractingWith ((M - 1) / 2 / M).toNNReal (hmaps.restrict N _ _) :=
      ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; exact hK,
          LipschitzWith.of_dist_le_mul fun w w' => by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by
            positivity)]; exact hN w w.property w' w'.property⟩
    obtain ⟨w, hw, hwf, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hv
        (edist_ne_top _ _)
    refine ⟨w, fun _ _ => ⟨hw, ?_⟩⟩
    have h5 : w - (P s w - u) / M = w := hwf
    have h6 : (P s w - u) / M = 0 := by linear_combination -h5
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h6).resolve_right hMc)
  choose h hh using hex
  exact ⟨h, r, δ, min_le_right _ _, (min_le_right _ _).trans (min_le_right _ _), hr0, hδd, hM1,
    h1.mono (prod_mono (fun s hs => hs1 s hs) hrr), fun s hs w hw w' hw' => h2 s (hs1 s hs)
        w (hrr hw) w' (hrr hw'), fun s hs u hu => (hh s u hs hu).1,
    fun s hs u hu => (hh s u hs hu).2⟩

namespace Inv
variable {P h : ℝ → ℂ → ℂ} {v : ℂ} {M r δ : ℝ}

lemma expand (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {w w' : ℂ} (hw : w ∈ closedBall v
    r) (hw' : w' ∈ closedBall v r) :
    (M + 1) / 2 * ‖w - w'‖ ≤ ‖P s w - P s w'‖ := by
  have h1 := W.lin s hs w hw w' hw'
  have h2 := norm_sub_norm_le ((M : ℂ) * (w - w')) (M * (w - w') - (P s w - P s w'))
  rw [sub_sub_cancel, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [W.M_gt]),
      norm_sub_rev ((M : ℂ) * (w - w'))] at h2
  linarith

/-- the inverse branch contracts by this factor -/
lemma lam_lt (W : Inv P h v M r δ) : 0 < 2 / (M + 1) ∧ 2 / (M + 1) < 1 := by
  have := W.M_gt; exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

lemma contr (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u u' : ℂ} (hu : u ∈ closedBall v
    r) (hu' : u' ∈ closedBall v r) :
    ‖h s u - h s u'‖ ≤ 2 / (M + 1) * ‖u - u'‖ := by
  have h1 := W.expand hs (W.maps s hs hu) (W.maps s hs hu')
  rw [W.inv s hs u hu, W.inv s hs u' hu'] at h1
  have := W.M_gt
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith

lemma cont (W : Inv P h v M r δ) : ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo (-δ)
    δ ×ˢ closedBall v r) := by
  rintro ⟨s₀, u₀⟩ ⟨hs₀, hu₀⟩
  have hM := W.M_gt
  have hw₀ := W.maps s₀ hs₀ hu₀
  have h1 : Tendsto (fun q : ℝ × ℂ => ‖q.2 - u₀‖ + ‖P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀)‖) (𝓝[Ioo (-δ)
      δ ×ˢ closedBall v r] (s₀, u₀)) (𝓝 0) := by
    have h2 : ContinuousWithinAt (fun q : ℝ × ℂ => P q.1 (h s₀ u₀)) (Ioo (-δ) δ ×ˢ closedBall v r)
        (s₀, u₀) :=
      ContinuousWithinAt.comp (g := fun q : ℝ × ℂ => P q.1 q.2) (f := fun q : ℝ × ℂ => (q.1,
          h s₀ u₀)) (W.P_cont _ ⟨hs₀, hw₀⟩) (by fun_prop)
        fun q hq => ⟨hq.1, hw₀⟩
    have h3 : ContinuousWithinAt (fun q : ℝ × ℂ => ‖q.2 - u₀‖ + ‖P q.1 (h s₀ u₀) - P s₀ (h s₀
        u₀)‖) (Ioo (-δ) δ ×ˢ closedBall v r) (s₀, u₀) :=
      (continuousWithinAt_snd.sub continuousWithinAt_const).norm.add (h2.sub
          continuousWithinAt_const).norm
    have := h3.tendsto; simpa using this
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h4 := W.expand hq.1 (W.maps _ hq.1 hq.2) hw₀
  rw [W.inv _ hq.1 _ hq.2] at h4
  have h5 : q.2 - P q.1 (h s₀ u₀) = (q.2 - u₀) - (P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀)) :=
      by rw [W.inv s₀ hs₀ u₀ hu₀]; ring
  rw [h5] at h4
  have h6 := norm_sub_le (q.2 - u₀) (P q.1 (h s₀ u₀) - P s₀ (h s₀ u₀))
  have h7 := norm_nonneg (h q.1 q.2 - h s₀ u₀)
  nlinarith

/-- comparison with the real part, for maps that are real on the line -/
lemma re_mem (hv : v.im = 0) {w : ℂ} (hw : w ∈ closedBall v r) : ((w.re : ℝ) : ℂ)
    ∈ closedBall v r := by
  rw [mem_closedBall_iff_norm] at hw ⊢
  have e : ((w.re : ℝ) : ℂ) - v = (((w - v).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hv]
  rw [e, norm_real]; exact (abs_re_le_norm _).trans hw

lemma im_eq (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im =
    0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {w : ℂ}
    (hw : w ∈ closedBall v r) : |(P s w).im - M * w.im| ≤ (M - 1) / 2 * |w.im| := by
  have h1 := W.lin s hs w hw _ (re_mem hv hw)
  have h2 : w - ((w.re : ℝ) : ℂ) = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have h3 := (abs_im_le_norm _).trans h1
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h3
  convert h3 using 2
  simp [hreal s hs _ (ofReal_im w.re)]

lemma im_pos (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im =
    0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u : ℂ}
    (hu : u ∈ closedBall v r) (h0 : 0 < u.im) : 0 < (h s u).im := by
  have h1 := W.im_eq hv hreal hs (W.maps s hs hu)
  rw [W.inv s hs u hu] at h1
  by_contra! h2
  have hM := W.M_gt
  rw [abs_of_nonpos h2, abs_le] at h1
  nlinarith [h1.2]

lemma exists_fix (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) : ∃ z ∈ closedBall v r,
    h s z = z := by
  have hcon : ContractingWith (2 / (M + 1)).toNNReal ((W.maps s hs).restrict (h s) _ _) :=
    ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ W.lam_lt.1.le]; exact W.lam_lt.2,
        LipschitzWith.of_dist_le_mul fun w w' => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
          W.lam_lt.1.le]; exact W.contr hs w.property w'.property⟩
  obtain ⟨w, hw, hwf, -⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete (W.maps s hs)
      (mem_closedBall_self W.r_pos.le) (edist_ne_top _ _)
  exact ⟨w, hw, hwf⟩

lemma fix_unique (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {w w' : ℂ} (hw : w ∈
    closedBall v r) (hw' : w' ∈ closedBall v r) (h1 : P s w = w)
    (h2 : P s w' = w') : w = w' := by
  have h3 := W.expand hs hw hw'
  rw [h1, h2] at h3
  by_contra h4
  have := norm_pos_iff.2 (sub_ne_zero.2 h4); have := W.M_gt
  nlinarith

lemma iter_mem (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u : ℂ} (hu : u ∈ closedBall v
    r) (j : ℕ) : (h s)^[j] u ∈ closedBall v r := by
  induction j with
  | zero => exact hu
  | succ j ih => rw [Function.iterate_succ_apply']; exact W.maps s hs ih

lemma iter_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im =
    0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u : ℂ}
    (hu : u ∈ closedBall v r) (h0 : 0 < u.im) (j : ℕ) : 0 < ((h s)^[j] u).im := by
  induction j with
  | zero => exact h0
  | succ j ih => rw [Function.iterate_succ_apply']; exact
          W.im_pos hv hreal hs (W.iter_mem hs hu j) ih

lemma iter_contr (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {u z : ℂ} (hu : u ∈
    closedBall v r) (hz : z ∈ closedBall v r) (hf : h s z = z) (j : ℕ) :
    ‖(h s)^[j] u - z‖ ≤ (2 / (M + 1)) ^ j * (2 * r) := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul, Function.iterate_zero, id]
    have h1 := norm_sub_le (u - v) (z - v)
    rw [sub_sub_sub_cancel_right] at h1
    linarith [mem_closedBall_iff_norm.1 hu, mem_closedBall_iff_norm.1 hz]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := W.contr hs (W.iter_mem hs hu j) hz
    rw [hf] at h1
    calc _ ≤ 2 / (M + 1) * ((2 / (M + 1)) ^ j * (2 * r)) := h1.trans (mul_le_mul_of_nonneg_left ih
        W.lam_lt.1.le)
      _ = _ := by ring

lemma iter_cont (W : Inv P h v M r δ) (j : ℕ) : ContinuousOn (fun q : ℝ × ℂ => (h q.1)^[j] q.2)
    (Ioo (-δ) δ ×ˢ closedBall v r) := by
  induction j with
  | zero => exact continuousOn_snd
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact ContinuousOn.comp (g := fun q : ℝ × ℂ => h q.1 q.2) (f := fun q : ℝ × ℂ => (q.1,
        (h q.1)^[j] q.2)) W.cont (continuousOn_fst.prodMk ih)
      fun q hq => ⟨hq.1, W.iter_mem hq.1 hq.2 j⟩

/-- the start of the path: the segment from `v + iη`, `η = r/2`, to its image -/
noncomputable def seg (h : ℝ → ℂ → ℂ) (v : ℂ) (r s t : ℝ) : ℂ := (1 - t) • (v + (r / 2 : ℝ)
    * Complex.I) + t • h s (v + (r / 2 : ℝ) * Complex.I)

/-- the path `ϖ_s`: "we … concatenate the successive images under this branch" -/
noncomputable def pw (h : ℝ → ℂ → ℂ) (v : ℂ) (r s τ : ℝ) : ℂ := (h s)^[⌊τ⌋₊] (seg h v r s (τ -
    ⌊τ⌋₊))

lemma start_mem (W : Inv P h v M r δ) : v + (r / 2 : ℝ) * Complex.I ∈ closedBall v r := by
  have := W.r_pos
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith

lemma seg_mem (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    : seg h v r s t ∈ closedBall v r :=
  (convex_closedBall v r) W.start_mem (W.maps s hs W.start_mem) (by linarith [ht.2]) ht.1 (by ring)

lemma seg_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im =
    0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (seg h v r s t).im := by
  have hr := W.r_pos
  have h1 : 0 < (v + (r / 2 : ℝ) * Complex.I).im := by simp [hv, hr]
  have h2 := W.im_pos hv hreal hs W.start_mem h1
  have h3 : 1 - t + t = 1 := by ring
  have h1' : v + (r / 2 : ℝ) * Complex.I ∈ {c : ℂ | 0 < c.im} := h1
  have h2' : h s (v + (r / 2 : ℝ) * Complex.I) ∈ {c : ℂ | 0 < c.im} := h2
  exact (convex_halfSpace_im_gt 0) h1' h2' (sub_nonneg.2 ht.2) ht.1 h3

/-- on each interval between integers the path is an iterate of the segment -/
lemma pw_eq (j : ℕ) {s τ : ℝ} (hτ : τ ∈ Icc (j : ℝ) (j + 1)) : pw h v r s τ = (h s)^[j]
    (seg h v r s (τ - j)) := by
  rcases hτ.2.eq_or_lt with h1 | h1
  · have h2 : ⌊τ⌋₊ = j + 1 := by rw [h1]; exact_mod_cast Nat.floor_natCast (j + 1)
    rw [pw, h2, h1, Function.iterate_succ_apply]
    congr 1
    simp [seg]
  · have h2 : ⌊τ⌋₊ = j := by rw [Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hτ.1)]; exact ⟨hτ.1,
      h1⟩
    rw [pw, h2]

lemma floor_mem {τ : ℝ} (hτ : 0 ≤ τ) : τ ∈ Icc ((⌊τ⌋₊ : ℕ) : ℝ) (⌊τ⌋₊ + 1) := ⟨Nat.floor_le hτ,
    (Nat.lt_floor_add_one τ).le⟩

lemma sub_mem' {j : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (j : ℝ) (j + 1)) : τ - j ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

lemma pw_mem (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {τ : ℝ} (hτ : 0 ≤ τ)
    : pw h v r s τ ∈ closedBall v r := by
  rw [pw_eq _ (floor_mem hτ)]; exact W.iter_mem hs (W.seg_mem hs (sub_mem' (floor_mem hτ))) _

lemma pw_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im =
    0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 < (pw h v r s τ).im := by
  rw [pw_eq _ (floor_mem hτ)]
  exact W.iter_im hv hreal hs (W.seg_mem hs (sub_mem' (floor_mem hτ))) (W.seg_im hv hreal hs
      (sub_mem' (floor_mem hτ))) _

lemma pw_step (W : Inv P h v M r δ) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {τ : ℝ} (hτ : 0 ≤ τ)
    : P s (pw h v r s (τ + 1)) = pw h v r s τ := by
  have h1 := floor_mem hτ
  have h2 : τ + 1 ∈ Icc (((⌊τ⌋₊ + 1 : ℕ)) : ℝ) ((⌊τ⌋₊ + 1 : ℕ) + 1) := by push_cast; exact ⟨by
      linarith [h1.1], by linarith [h1.2]⟩
  rw [pw_eq _ h1, pw_eq _ h2, Function.iterate_succ_apply', show τ + 1 - ((⌊τ⌋₊ + 1 : ℕ) : ℝ) =
      τ - ⌊τ⌋₊ by push_cast; ring]
  exact W.inv s hs _ (W.iter_mem hs (W.seg_mem hs (sub_mem' h1)) _)

lemma pw_lim (W : Inv P h v M r δ) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 0 ≤ T ∧ ∀ s ∈ Ioo (-δ) δ,
    ∀ z ∈ closedBall v r, h s z = z → ∀ τ, T ≤ τ →
    ‖pw h v r s τ - z‖ < ε := by
  have h1 : Tendsto (fun j : ℕ => (2 / (M + 1)) ^ j * (2 * r)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one W.lam_lt.1.le W.lam_lt.2).mul_const (2 * r);
        rwa [zero_mul] at this
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨J, Nat.cast_nonneg J, fun s hs z hz hf τ hτ => ?_⟩
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg J).trans hτ
  rw [pw_eq _ (floor_mem hτ0)]
  exact (W.iter_contr hs (W.seg_mem hs (sub_mem' (floor_mem hτ0))) hz hf _).trans_lt (hJ _
      (Nat.le_floor hτ))

lemma pw_cont (W : Inv P h v M r δ) : ContinuousOn (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ)
    δ ×ˢ Ici 0) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => seg h v r q.1 q.2) (Ioo (-δ) δ ×ˢ univ) := by
    have h2 : ContinuousOn (fun q : ℝ × ℝ => h q.1 (v + (r / 2 : ℝ) * Complex.I)) (Ioo (-δ)
        δ ×ˢ univ) :=
      ContinuousOn.comp (g := fun q : ℝ × ℂ => h q.1 q.2) (f := fun q : ℝ × ℝ => (q.1,
          v + (r / 2 : ℝ) * Complex.I)) W.cont (by fun_prop)
        fun q hq => ⟨hq.1, W.start_mem⟩
    unfold seg
    exact ((continuous_const.sub continuous_snd).smul continuous_const).continuousOn.add
        (continuousOn_snd.smul h2)
  have h2 : ∀ j : ℕ, ContinuousOn (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Icc (j : ℝ)
      (j + 1)) := fun j => by
    have h3 : ContinuousOn (fun q : ℝ × ℝ => (h q.1)^[j] (seg h v r q.1 (q.2 - j))) (Ioo (-δ)
        δ ×ˢ Icc (j : ℝ) (j + 1)) := by
      refine ContinuousOn.comp (g := fun q : ℝ × ℂ => (h q.1)^[j] q.2) (f := fun q : ℝ × ℝ =>
          (q.1, seg h v r q.1 (q.2 - j))) (W.iter_cont j) ?_
        fun q hq => ⟨hq.1, W.seg_mem hq.1 (sub_mem' hq.2)⟩
      refine continuousOn_fst.prodMk ?_
      exact ContinuousOn.comp (g := fun q : ℝ × ℝ => seg h v r q.1 q.2) (f := fun q : ℝ × ℝ =>
          (q.1, q.2 - j)) h1 (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩
    exact h3.congr fun q hq => pw_eq j hq.2
  -- finite unions of closed strips
  have h3 : ∀ j : ℕ, ContinuousOn (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Icc 0 (j + 1
      : ℝ)) := fun j => by
    induction j with
    | zero => simpa using h2 0
    | succ j ih =>
      have e : Ioo (-δ) δ ×ˢ Icc 0 (((j + 1 : ℕ) : ℝ) + 1) = Ioo (-δ) δ ×ˢ Icc 0 (j + 1 : ℝ)
          ∪ Ioo (-δ) δ ×ˢ Icc ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) + 1) := by
        rw [← prod_union]; congr 1; push_cast
        exact (Icc_union_Icc_eq_Icc (by positivity) (by linarith)).symm
      rw [e]
      intro q hq
      have hcl : ∀ (a b : ℝ) (q : ℝ × ℝ), q ∉ Ioo (-δ) δ ×ˢ Icc a b → q.1 ∈ Ioo (-δ)
          δ → ContinuousWithinAt (fun q : ℝ × ℝ => pw h v r q.1 q.2) (Ioo (-δ) δ ×ˢ Icc a b) q :=
        fun a b q h4 h5 => continuousWithinAt_of_notMem_closure fun h6 => h4 ⟨h5, by
          rw [closure_prod_eq, isClosed_Icc.closure_eq] at h6; exact h6.2⟩
      have hq1 : q.1 ∈ Ioo (-δ) δ := by rcases hq with h | h <;> exact h.1
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases h4 : q ∈ Ioo (-δ) δ ×ˢ Icc 0 (j + 1 : ℝ)
        · exact ih q h4
        · exact hcl _ _ q h4 hq1
      · by_cases h4 : q ∈ Ioo (-δ) δ ×ˢ Icc ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) + 1)
        · exact h2 (j + 1) q h4
        · exact hcl _ _ q h4 hq1
  intro q hq
  have hq2 : (0 : ℝ) ≤ q.2 := hq.2
  have h4 := (floor_mem hq2).2
  have h5 : q.2 < (⌊q.2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine (h3 ⌊q.2⌋₊ q ⟨hq.1, hq2, h4⟩).mono_of_mem_nhdsWithin ?_
  have h6 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, p.2 < (⌊q.2⌋₊ : ℝ) + 1 := continuousAt_snd.eventually
      (gt_mem_nhds h5)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h6, self_mem_nhdsWithin] with p h7 h8
  exact ⟨h8.1, h8.2, le_of_lt h7⟩

end Inv
end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The conjugacy `f^n ∘ Φ_s = Φ_s ∘ g_s` -/

section
variable {ψp ψ ap a : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ}

lemma Phs_pos {s : ℝ} (h0 : 0 < s) {v : ℂ} (hv : 0 ≤ v.im) : Phs Bp B ξ s v = B (rs s) 0 (bt s v)
    := by
  rw [Phs, Chs, ite_eq_right (not_lt.2 h0.le), abs_of_pos h0, chi_cay h0.le hv]

lemma Phs_neg {q : ℝ} (h0 : 0 < q) {v : ℂ} (hv : 0 ≤ v.im) : Phs Bp B ξ (-q) v = Bp (rs q * ξ)
    0 (bt q v) := by
  rw [Phs, Chs, ite_eq_left (neg_neg_of_pos h0), abs_neg, abs_of_pos h0, chi_cay h0.le hv, rs_neg]

lemma bt_le {q : ℝ} (hq : 0 < q) {v : ℂ} (hv : 0 ≤ v.im) : ‖bt q v‖ ≤ 1 := by
  rcases hv.eq_or_lt with h | h
  · exact (bt_real hq h.symm).le
  · exact (bt_lt hq h).le

lemma gg_im (v : ℂ) : (gg v).im = v.im * (1 + 1 / ‖v‖ ^ 2) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gg]
  · have h1 : normSq v ≠ 0 := normSq_pos.2 hv |>.ne'
    rw [gg, one_div, sub_im, inv_im, ← normSq_eq_norm_sq]; field_simp; ring

lemma ofReal_inv_im (z : ℂ) (s : ℝ) : (z / (1 + (s : ℂ) ^ 2)).im = z.im / (1 + s ^ 2) := by
  rw [show (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]

lemma rs_unit {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ((rs s : ℝ) : ℂ) / ‖((rs s : ℝ) : ℂ)‖ =
    1 ∧ ‖((rs s : ℝ) : ℂ)‖ = rs s := by
  have h := rs_mem h0 h1
  have e : ‖((rs s : ℝ) : ℂ)‖ = rs s := by rw [norm_real, Real.norm_of_nonneg h.1.le]
  exact ⟨by rw [e, div_self (by exact_mod_cast h.1.ne')], e⟩

/-- the return for `s > 0` in the disk coordinate -/
lemma ret_pos (hB : Charts ψ (k * nm) a B) (hn : 0 < k * nm) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    {b : ℂ} (hb : ‖b‖ ≤ 1) :
    (f (ψ (rs s)))^[k * nm] (B (rs s) 0 b) = B (rs s) 0 (Qr (rs s) b) := by
  have h := rs_mem h0 h1
  obtain ⟨e1, e2⟩ := rs_unit h0 h1
  have h2 := ret hB hn (μ := (rs s : ℂ)) (by rw [e2]; exact h.1) (by rw [e2]; exact h.2) hb (by
    rw [e1, e2, one_mul]; exact (norm_Qr_le h.1.le h.2.le hb).trans hb)
  rwa [e1, e2, one_mul] at h2

lemma conj_pos (hB : Charts ψ (k * nm) a B) (hn : 0 < k * nm) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    {v : ℂ} (hv : 0 ≤ v.im) (hv0 : v ≠ 0) :
    (f (cc ψp ψ ξ s))^[k * nm] (Phs Bp B ξ s v) = Phs Bp B ξ s (Gs ξ k s v) ∧ 0 ≤ (Gs ξ k s v).im
        ∧ (0 < v.im → 0 < (Gs ξ k s v).im) := by
  have h2 : Gs ξ k s v = gg v / (1 + (s : ℂ) ^ 2) := by rw [Gs, ite_eq_right (not_lt.2 h0.le)]
  have h3 : (gg v / (1 + (s : ℂ) ^ 2)).im = v.im * (1 + 1 / ‖v‖ ^ 2) / (1 + s ^ 2) :=
      by rw [ofReal_inv_im, gg_im]
  have h4 : 0 ≤ (Gs ξ k s v).im := by rw [h2, h3]; positivity
  refine ⟨?_, h4, fun h => by rw [h2, h3]; positivity⟩
  have h5 : v + Complex.I * s ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  rw [Phs_pos h0 hv, Phs_pos h0 h4, cc, ite_eq_right (not_le.2 h0), ret_pos hB hn h0 h1 (bt_le h0
      hv), Qr_bt h0 hv0 (den_ne h0.le hv) h5, h2]

lemma conj_neg (hB : Charts ψp nm ap Bp) (hn : 0 < nm) (hξ : ‖ξ‖ = 1) {q : ℝ}
    (h0 : 0 < q) (h1 : q < 1) {v : ℂ} (hv : 0 < v.im) :
    (f (cc ψp ψ ξ (-q)))^[k * nm] (Phs Bp B ξ (-q) v) =
        Phs Bp B ξ (-q) (Gs ξ k (-q) v) ∧
      0 < (Gs ξ k (-q) v).im :=
  by
  have h := rs_mem h0 h1
  have e2 : ‖(rs q * ξ : ℂ)‖ = rs q := by
    rw [norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg h.1.le]
  have e1 : (rs q * ξ : ℂ) / ((‖(rs q * ξ : ℂ)‖ : ℝ) : ℂ) = ξ := by
    rw [e2, mul_div_cancel_left₀]; exact_mod_cast h.1.ne'
  have key :
    ∀ j : ℕ,
      ‖(Rx ξ q)^[j] (bt q v)‖ < 1 ∧
        (f (ψp (rs q * ξ)))^[j * nm] (Bp (rs q * ξ) 0 (bt q v)) =
          Bp (rs q * ξ) 0 ((Rx ξ q)^[j] (bt q v)) :=
    fun j => by
    induction j with
    | zero => exact ⟨bt_lt h0 hv, by simp⟩
    | succ j
      ih =>
      have h3 : ‖Rx ξ q ((Rx ξ q)^[j] (bt q v))‖ < 1 := by
        rw [Rx, norm_mul, hξ, one_mul]; exact norm_Qr_lt h.1.le h.2 ih.1
      have h2 :=
        ret hB hn (μ := (rs q * ξ : ℂ)) (by rw [e2]; exact h.1)
          (by rw [e2]; exact h.2) ih.1.le (by rw [e1, e2]; exact h3.le)
      rw [e1, e2] at h2
      refine ⟨by rw [Function.iterate_succ_apply']; exact h3, ?_⟩
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih.2, h2,
        Function.iterate_succ_apply', Rx]
  obtain ⟨h4, h5⟩ := key k
  have h6 : 1 + (Rx ξ q)^[k] (bt q v) ≠ 0 := fun h => by
    rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h, norm_one] at h4;
    exact lt_irrefl _ h4
  have h7 : Gs ξ k (-q) v = vt q ((Rx ξ q)^[k] (bt q v)) := by
    rw [Gs, ite_eq_left (neg_neg_of_pos h0), neg_neg]
  have h8 : 0 < (Gs ξ k (-q) v).im :=
    by
    rw [h7, vt_im h0 h6]
    have := norm_pos_iff.2 h6
    exact div_pos (by nlinarith [norm_nonneg ((Rx ξ q)^[k] (bt q v))]) (by positivity)
  refine ⟨?_, h8⟩
  rw [Phs_neg h0 hv.le, Phs_neg h0 h8.le, cc, ite_eq_left (by linarith), rs_neg, h5,
    h7, bt_vt h0.ne' h6]

/-- **`f^n ∘ Φ_s = Φ_s ∘ g_s`** on `ℍ` for both signs of `s` -/
lemma conj_all (hBp : Charts ψp nm ap Bp) (hB : Charts ψ (k * nm) a B) (hnm : 0 < nm) (hk : 0 < k)
    (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : s ≠ 0) (h1 : |s| < 1) {v : ℂ}
    (hv : 0 < v.im) : (f (cc ψp ψ ξ s))^[k * nm] (Phs Bp B ξ s v) = Phs Bp B ξ s (Gs ξ k s v)
        ∧ 0 < (Gs ξ k s v).im := by
  rcases hs.lt_or_gt with h | h
  · have := conj_neg (ψ := ψ) (B := B) (k := k) hBp hnm hξ (q := -s) (by linarith)
      (by rwa [abs_of_neg h] at h1) hv
    rwa [neg_neg] at this
  · have := conj_pos (ψp := ψp) (Bp := Bp) (ξ := ξ) hB (Nat.mul_pos hk hnm) h (by rwa [abs_of_pos
      h] at h1) hv.le (fun h => by simp [h] at hv)
    exact ⟨this.1, this.2.2 hv⟩

lemma conj_iter (hBp : Charts ψp nm ap Bp) (hB : Charts ψ (k * nm) a B) (hnm : 0 < nm)
    (hk : 0 < k) (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : s ≠ 0) (h1 : |s| < 1) {v : ℂ}
    (hv : 0 < v.im) (l : ℕ) : (f (cc ψp ψ ξ s))^[l * (k * nm)] (Phs Bp B ξ s v) =
        Phs Bp B ξ s ((Gs ξ k s)^[l] v) ∧ 0 < ((Gs ξ k s)^[l] v).im := by
  induction l with
  | zero => simpa using hv
  | succ l ih =>
    have := conj_all hBp hB hnm hk hξ hs h1 ih.2
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih.1,
        Function.iterate_succ_apply']; exact this

/-- `Φ_s` is injective and continuous on the closed half-plane, holomorphic inside, onto the basin
-/
structure HP (Φ : ℂ → ℂ) (D : Set ℂ) : Prop where
  cont : ContinuousOn Φ {v | 0 ≤ v.im}
  inj : InjOn Φ {v | 0 ≤ v.im}
  diff : DifferentiableOn ℂ Φ {v | 0 < v.im}
  img : Φ '' {v | 0 < v.im} = D

lemma cont_bt' {q : ℝ} (hq : 0 ≤ q) : ContinuousOn (bt q) {v | 0 ≤ v.im} := by
  unfold bt
  have h1 : Continuous fun v : ℂ => 1 + Complex.I * (q : ℂ) * v := by fun_prop
  have h2 : Continuous fun v : ℂ => 1 - Complex.I * (q : ℂ) * v := by fun_prop
  exact h1.continuousOn.div h2.continuousOn fun v hv => den_ne hq hv

lemma hp_of_chart {Ψ Φ : ℂ → ℂ} {D : Set ℂ} (h : JordanChart Ψ) (himg : Ψ '' ball 0 1 = D) {q : ℝ}
    (hq : 0 < q) (hΦ : ∀ v : ℂ, 0 ≤ v.im → Φ v = Ψ (bt q v)) :
    HP Φ D := by
  have hm : MapsTo (bt q) {v | 0 ≤ v.im} (closedBall 0 1) := fun v hv => mem_closedBall_zero_iff.2
      (bt_le hq hv)
  have hm' : MapsTo (bt q) {v | 0 < v.im} (ball 0 1) := fun v hv => mem_ball_zero_iff.2 (bt_lt hq
      hv)
  refine ⟨(h.cont.comp (cont_bt' hq.le) hm).congr fun v hv => hΦ v hv, fun v hv w hw e => ?_, ?_,
      ?_⟩
  · rw [hΦ v hv, hΦ w hw] at e
    have := h.inj (hm hv) (hm hw) e
    rw [← vt_bt hq.ne' (den_ne hq.le hv), this, vt_bt hq.ne' (den_ne hq.le hw)]
  · have h1 : DifferentiableOn ℂ (bt q) {v | 0 < v.im} := fun v hv => (diff_Rx (den_ne hq.le
      (le_of_lt hv)) 1 0 (by simp)).differentiableWithinAt
    exact (h.diff.comp h1 hm').congr fun v hv => hΦ v (le_of_lt hv)
  · rw [← himg]
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨bt q v, hm' hv, (hΦ v (le_of_lt hv)).symm⟩
    · rintro ⟨b, hb, rfl⟩
      have hb1 := mem_ball_zero_iff.1 hb
      have h6 : 1 + b ≠ 0 := fun h => by rw [← norm_neg, ←
          eq_neg_of_add_eq_zero_left h, norm_one] at hb1; exact lt_irrefl _ hb1
      have h8 : 0 < (vt q b).im := by
        rw [vt_im hq h6]
        have := norm_pos_iff.2 h6
        exact div_pos (by nlinarith [norm_nonneg b]) (by positivity)
      exact ⟨vt q b, h8, by rw [hΦ _ h8.le, bt_vt hq.ne' h6]⟩

lemma Phs_HP (hBp : Charts ψp nm ap Bp) (hB : Charts ψ (k * nm) a B) (hnm : 0 < nm) (hk : 0 < k)
    (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : s ≠ 0) (h1 : |s| < 1) :
    HP (Phs Bp B ξ s) (basin (cc ψp ψ ξ s) 0) := by
  rcases hs.lt_or_gt with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, s = -q := ⟨-s, by ring⟩
    have h0 : 0 < q := by linarith
    rw [abs_neg, abs_of_pos h0] at h1
    have h2 := rs_mem h0 h1
    have e2 : ‖(rs q * ξ : ℂ)‖ = rs q := by rw [norm_mul, hξ, mul_one, norm_real,
        Real.norm_of_nonneg h2.1.le]
    have e3 : cc ψp ψ ξ (-q) = ψp (rs q * ξ) := by rw [cc, ite_eq_left h.le, rs_neg]
    rw [e3]
    exact hp_of_chart (hBp.chart _ (by rw [e2]; exact h2.1) (by rw [e2]; exact h2.2) 0 hnm)
        (hBp.img _ (by rw [e2]; exact h2.1) (by rw [e2]; exact h2.2) 0 hnm) h0 fun v hv => Phs_neg
        h0 hv
  · rw [abs_of_pos h] at h1
    have h2 := rs_mem h h1
    have e2 := (rs_unit h h1).2
    have hn := Nat.mul_pos hk hnm
    have e3 : cc ψp ψ ξ s = ψ (rs s) := by rw [cc, ite_eq_right (not_le.2 h)]
    rw [e3]
    exact hp_of_chart (hB.chart _ (by rw [e2]; exact h2.1) (by rw [e2]; exact h2.2) 0 hn)
        (hB.img _ (by rw [e2]; exact h2.1) (by rw [e2]; exact h2.2) 0 hn) h fun v hv => Phs_pos h hv

lemma vt_b0 {q : ℝ} (_h0 : 0 < q) : bt q Complex.I = b0 q := by
  rw [bt, b0]; push_cast
  congr 1
  · linear_combination (q : ℂ) * I_sq
  · linear_combination (-q : ℂ) * I_sq

/-- `Φ_s(i) = 0` -/
lemma Phs_I (hBp : Charts ψp nm ap Bp) (hB : Charts ψ (k * nm) a B) (hξ : ‖ξ‖ = 1) {s : ℝ}
    (hs : s ≠ 0) (h1 : |s| < 1) : Phs Bp B ξ s Complex.I = 0 := by
  have hI : (0 : ℝ) ≤ Complex.I.im := by simp
  rcases hs.lt_or_gt with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, s = -q := ⟨-s, by ring⟩
    have h0 : 0 < q := by linarith
    rw [abs_neg, abs_of_pos h0] at h1
    rw [Phs_neg h0 hI, vt_b0 h0]
    exact hBp.crit _ q h0 h1 (by rw [norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg (rs_mem
        h0 h1).1.le])
  · rw [abs_of_pos h] at h1
    rw [Phs_pos h hI, vt_b0 h]
    exact hB.crit _ s h h1 (rs_unit h h1).2

/-- joint continuity of `Φ_s(v)` for `s ≠ 0` on the closed half-plane -/
lemma Phs_joint (hBp : Charts ψp nm ap Bp) (hB : Charts ψ (k * nm) a B) (hξ : ‖ξ‖ = 1) :
    ContinuousOn (fun p : ℝ × ℂ => Phs Bp B ξ p.1 p.2) ({s | s ≠ 0 ∧ |s| < 1} ×ˢ {v | 0 ≤ v.im})
        := by
  have hbt : ContinuousOn (fun p : ℝ × ℂ => bt p.1 p.2) (Ioo 0 1 ×ˢ {v | 0 ≤ v.im}) :=
      continuous_bt fun q h0 _ v hv => den_ne h0.le hv
  have hrs : Continuous fun p : ℝ × ℂ => ((rs p.1 : ℝ) : ℂ) := continuous_ofReal.comp
      (continuous_rs.comp continuous_fst)
  have h1 : ContinuousOn (fun p : ℝ × ℂ => B (rs p.1) 0 (bt p.1 p.2)) (Ioo 0 1 ×ˢ {v | 0 ≤ v.im}) :=
    ContinuousOn.comp (g := fun q : ℂ × ℂ => B q.1 0 q.2) (f := fun p : ℝ × ℂ => ((rs p.1 : ℂ),
        bt p.1 p.2)) hB.cont (hrs.continuousOn.prodMk hbt) fun p hp => by
      have h2 := rs_mem hp.1.1 hp.1.2
      have e := (rs_unit hp.1.1 hp.1.2).2
      exact ⟨⟨by simp only [e]; exact h2.1, by simp only [e]; exact h2.2⟩,
          mem_closedBall_zero_iff.2 (bt_le hp.1.1 hp.2)⟩
  have h2 : ContinuousOn (fun p : ℝ × ℂ => Bp (rs p.1 * ξ) 0 (bt p.1 p.2)) (Ioo 0 1 ×ˢ {v | 0 ≤
      v.im}) :=
    ContinuousOn.comp (g := fun q : ℂ × ℂ => Bp q.1 0 q.2) (f := fun p : ℝ × ℂ => ((rs p.1 : ℂ)
        * ξ, bt p.1 p.2)) hBp.cont ((hrs.mul continuous_const).continuousOn.prodMk hbt)
      fun p hp => by
        have h2 := rs_mem hp.1.1 hp.1.2
        have e : ‖((rs p.1 : ℝ) : ℂ) * ξ‖ = rs p.1 := by rw [norm_mul, hξ, mul_one]; exact
            (rs_unit hp.1.1 hp.1.2).2
        exact ⟨⟨by simp only [e]; exact h2.1, by simp only [e]; exact h2.2⟩,
            mem_closedBall_zero_iff.2 (bt_le hp.1.1 hp.2)⟩
  rintro ⟨s, v⟩ ⟨⟨hs, hs1⟩, hv⟩
  rcases hs.lt_or_gt with h | h
  · have h3 : ContinuousOn (fun p : ℝ × ℂ => Bp (rs (-p.1) * ξ) 0 (bt (-p.1) p.2)) (Ioo (-1)
      0 ×ˢ {v | 0 ≤ v.im}) :=
      ContinuousOn.comp (g := fun p : ℝ × ℂ => Bp (rs p.1 * ξ) 0 (bt p.1 p.2)) (f :=
          fun p : ℝ × ℂ => (-p.1, p.2)) h2 (by fun_prop)
        fun p hp => ⟨⟨by simpa using hp.1.2, by simp only; linarith [hp.1.1]⟩, hp.2⟩
    have hmem : (s, v) ∈ Ioo (-1 : ℝ) 0 ×ˢ {v : ℂ | 0 ≤ v.im} := ⟨⟨(abs_lt.1 hs1).1, h⟩, hv⟩
    refine ((h3 _ hmem).congr_of_mem (g := fun p : ℝ × ℂ => Phs Bp B ξ p.1 p.2) (fun p hp => ?_)
        hmem).mono_of_mem_nhdsWithin ?_
    · have := Phs_neg (Bp := Bp) (B := B) (ξ := ξ) (q := -p.1) (by linarith [hp.1.2]) hp.2
      rwa [neg_neg] at this
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually
        (gt_mem_nhds h))] with p hp h4
      exact ⟨⟨(abs_lt.1 hp.1.2).1, h4⟩, hp.2⟩
  · have hmem : (s, v) ∈ Ioo (0 : ℝ) 1 ×ˢ {v : ℂ | 0 ≤ v.im} := ⟨⟨h, (abs_lt.1 hs1).2⟩, hv⟩
    refine ((h1 _ hmem).congr_of_mem (g := fun p : ℝ × ℂ => Phs Bp B ξ p.1 p.2) (fun p hp =>
        Phs_pos hp.1.1 hp.2) hmem).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually
        (lt_mem_nhds h))] with p hp h4
    exact ⟨⟨h4, (abs_lt.1 hp.1.2).2⟩, hp.2⟩
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The parabolic model at the root and the limit `Φ_s → Φ₀` (Lemma 10.2(b)) -/

/-- **The first half of [Jas26b, Lemma 10.2(b)]**, at the root `c` of a satellite component of
period `n`: the parabolic basin `D_0` that contains the
critical point has period `n` (`phases`), it is a Jordan domain (`hp`: the Riemann map extends to
a homeomorphism of the closed half-plane; `∞` is the
parabolic point), and `Φ₀ : ℍ → D_0` conjugates `g(v) = v - 1/v` to `f^n`.

`hp` is ACCEPTED (Fatou components of parabolic quadratic polynomials are Jordan domains;
Carathéodory). `phases` and `conj` are the classical parabolic
Blaschke model, `(3 b² + 1)/(3 + b²)` in the disk [Douady-Hubbard]; the paper gives its own proof,
from [Mil90, Section 7], so they are labelled NEW.
PROVED where used (`RootMap.root_model`); the labels give the origin. -/
structure RootModel (c : ℂ) (n : ℕ) (Φ₀ : ℂ → ℂ) : Prop where
  hp : HP Φ₀ (basin c 0)
  base : Φ₀ Complex.I = 0
  conj : ∀ v : ℂ, 0 < v.im → (f c)^[n] (Φ₀ v) = Φ₀ (v - 1 / v)
  phases : ∀ j : ℕ, 0 < j → j < n → (f c)^[j] 0 ∉ basin c 0

lemma cinv_ball {χ : ℂ} (h : χ ∈ ball (0 : ℂ) 1) : 1 - χ ≠ 0 := fun h2 => by
  rw [mem_ball_zero_iff, ← sub_eq_zero.1 h2, norm_one] at h; exact lt_irrefl _ h

lemma cay_cinv {χ : ℂ} (h : χ ∈ ball (0 : ℂ) 1) : cay (cinv χ) = χ := by
  have h1 := cinv_ball h
  have e1 : cinv χ - Complex.I = 2 * Complex.I * χ / (1 - χ) := by rw [cinv]; field_simp; ring
  have e2 : cinv χ + Complex.I = 2 * Complex.I / (1 - χ) := by rw [cinv]; field_simp; ring
  rw [cay, e1, e2, div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero
      I_ne_zero)]

lemma cinv_diff : DifferentiableOn ℂ cinv (ball 0 1) := by
  unfold cinv
  have h1 : Differentiable ℂ fun χ : ℂ => Complex.I * (1 + χ) := by fun_prop
  have h2 : Differentiable ℂ fun χ : ℂ => 1 - χ := by fun_prop
  exact h1.differentiableOn.div h2.differentiableOn fun χ h => cinv_ball h

lemma cinv_maps : MapsTo cinv (ball 0 1) {v | 0 < v.im} := fun _χ h => cinv_im (mem_ball_zero_iff.1
    h)

lemma isOpen_H : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const continuous_im
lemma preconn_H : IsPreconnected {v : ℂ | 0 < v.im} := (convex_halfSpace_im_gt 0).isPreconnected

lemma HP.unif {Φ : ℂ → ℂ} {D : Set ℂ} (h : HP Φ D) (h0 : Φ Complex.I = 0) : Unif (Φ ∘ cinv) D 0 :=
    by
  refine ⟨h.diff.comp cinv_diff cinv_maps, fun x hx y hy e => ?_, ?_, ?_⟩
  · have := h.inj (show 0 ≤ (cinv x).im from le_of_lt (cinv_maps hx)) (show 0 ≤ (cinv y).im from
      le_of_lt (cinv_maps hy)) e
    rw [← cay_cinv hx, this, cay_cinv hy]
  · rw [← h.img, image_comp]; congr 1
    refine Subset.antisymm (image_subset_iff.2 cinv_maps) fun v hv => ⟨cay v, mem_ball_zero_iff.2
        (norm_cay_lt hv), cinv_cay (le_of_lt hv)⟩
  · simp only [Function.comp, cinv]; simpa using h0

/-- a holomorphic map of the half-plane into `D` with the values of `Φ₀` at `i` and `2i` is `Φ₀` -/
lemma eq_of_two {Φ g : ℂ → ℂ} {D : Set ℂ} (h : HP Φ D) (h0 : Φ Complex.I = 0) (hg :
    DifferentiableOn ℂ g {v | 0 < v.im}) (hm : MapsTo g {v | 0 < v.im} D)
    (h1 : g Complex.I = 0) (h2 : g (2 * Complex.I) = Φ (2 * Complex.I)) : EqOn g Φ {v | 0 < v.im}
        := by
  obtain ⟨G, hG, hGm, hGl, hGr⟩ := (h.unif h0).exists_inv
  set T := G ∘ g ∘ cinv with hT
  have hTd : DifferentiableOn ℂ T (ball 0 1) := hG.comp (hg.comp cinv_diff cinv_maps)
      (hm.comp cinv_maps)
  have hTm : MapsTo T (ball 0 1) (ball 0 1) := hGm.comp (hm.comp cinv_maps)
  have e0 : cinv 0 = Complex.I := by simp [cinv]
  have h3 : (1 / 3 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have T0 : T 0 = 0 := by
    simp only [T, Function.comp, e0, h1]
    have := hGl 0 (mem_ball_self one_pos); simp only [Function.comp, e0, h0] at this; exact this
  have T3 : T (1 / 3) = 1 / 3 := by
    simp only [T, Function.comp]; rw [cinv_third, h2, ← cinv_third]; exact hGl _ h3
  have h4 := affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := T) (c := 0) (R₁ := 1) (R₂ := 1) hTd
    (by rw [T0]; exact fun x hx => ball_subset_closedBall (hTm hx)) h3 (by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, T0, T3]; norm_num)
  have h5 : dslope T 0 (1 / 3) = 1 := by rw [dslope_of_ne _ (by
    norm_num), slope_def_field, T0, T3]; norm_num
  intro v hv
  have hc : cay v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_cay_lt hv)
  have h6 := h4 hc
  simp only [T0, h5, sub_zero, zero_add, smul_eq_mul, mul_one] at h6
  have h7 := congrArg (Φ ∘ cinv) h6
  have h8 := hGr (g v) (hm hv)
  simp only [T, Function.comp, cinv_cay (le_of_lt hv)] at h7 h8
  rw [← h8, h7]

lemma Gr_basin {c z : ℂ} {i : ℕ} (h : z ∈ basin c i) : Gr c z = 0 := interior_subset
    (connectedComponentIn_subset _ _ h)

lemma norm_le_of_Gr' {c z : ℂ} (h : Gr c z = 0) : ‖z‖ ≤ 1 + ‖c‖ := by
  have h1 := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
  simp only [Function.iterate_zero, id, pow_zero, div_one, Real.dist_eq, h, sub_zero] at h1
  have h2 := (le_abs_self _).trans h1
  have h4 : Real.log ‖z‖ ≤ FinOrb.Lp z := by
    rcases (norm_nonneg z).eq_or_lt with h5 | h5
    · rw [← h5, Real.log_zero]; exact Lp_nonneg z
    · exact Real.log_le_log h5 (le_max_right _ _)
  rcases (norm_nonneg z).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · exact (Real.log_le_log_iff h5 (by positivity)).1 (by linarith)

/-- limits of points of `K_{c_s}` are in `K_c` -/
lemma Gr_lim {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℂ} {z : ι → ℂ} {c₀ z₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (hz : Tendsto z l (𝓝 z₀))
    (h : ∀ᶠ i in l, Gr (c i) (z i) = 0) : Gr c₀ z₀ = 0 := by
  refine AMap.Gr_of_mem ?_
  have key : ∀ j : ℕ, ‖(f c₀)^[j] z₀‖ ≤ 1 + ‖c₀‖ := fun j => by
    have h1 : Tendsto (fun i => (f (c i))^[j] (z i)) l (𝓝 ((f c₀)^[j] z₀)) := (continuous_iter
        j).continuousAt.tendsto.comp (hc.prodMk_nhds hz)
    refine le_of_tendsto_of_tendsto h1.norm (hc.norm.const_add 1) ?_
    filter_upwards [h] with i hi
    exact norm_le_of_Gr' (by rw [Gr_iter, hi, mul_zero])
  exact (isBounded_iff_forall_norm_le.2 ⟨1 + ‖c₀‖, by rintro _ ⟨j, rfl⟩; exact key j⟩
      : Bornology.IsBounded (range fun j : ℕ => (f c₀)^[j] z₀))

/-- locally uniform convergence can be checked on ultrafilters -/
lemma tlu_of_ultra {F : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {l : Filter ℝ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ l → TendstoLocallyUniformlyOn F g 𝒰 U)
        : TendstoLocallyUniformlyOn F g l U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hK hKc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  have h1 : ∃ᶠ s in l, s ∈ {s | ¬ ∀ x ∈ K, dist (g x) (F s x) < ε} := not_eventually.1 hcon
  have h2 : NeBot (l ⊓ 𝓟 {s | ¬ ∀ x ∈ K, dist (g x) (F s x) < ε}) := frequently_mem_iff_neBot.1 h1
  set 𝒰 := Ultrafilter.of (l ⊓ 𝓟 {s | ¬ ∀ x ∈ K, dist (g x) (F s x) < ε})
  have h3 : (𝒰 : Filter ℝ) ≤ l ⊓ 𝓟 {s | ¬ ∀ x ∈ K, dist (g x) (F s x) < ε} := Ultrafilter.of_le _
  have h4 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (h 𝒰 (h3.trans inf_le_left))
      K hK hKc
  have h5 := Metric.tendstoUniformlyOn_iff.1 h4 ε hε
  have h6 : ∀ᶠ s in (𝒰 : Filter ℝ), s ∈ {s | ¬ ∀ x ∈ K, dist (g x) (F s x) < ε} :=
      h3 (mem_inf_of_right (mem_principal_self _))
  obtain ⟨s, h7, h8⟩ := (h5.and h6).exists
  exact h8 h7

section
variable {ψp ψ ap a : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ}

/-- **[Jas26b, Lemma 10.2(b)]**, second half: `Φ_s → Φ₀` locally uniformly on `ℍ` -/
theorem lemma_10_2_b (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) (hBp : Charts ψp nm ap Bp)
    (hB : Charts ψ (k * nm) a B) (hnm : 0 < nm)
    (hc : ContinuousWithinAt (cc ψp ψ ξ) (Icc (-1) 1) 0) {Φ₀ : ℂ → ℂ} (hR : RootModel (cc
        ψp ψ ξ 0) (k * nm) Φ₀) :
    TendstoLocallyUniformlyOn (Phs Bp B ξ) Φ₀ (𝓝[≠] 0) {v | 0 < v.im} := by
  have hk0 : 0 < k := by omega
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  set c₀ := cc ψp ψ ξ 0 with hc₀
  have hc' : Tendsto (cc ψp ψ ξ) (𝓝[≠] 0) (𝓝 c₀) := (hc.continuousAt (Icc_mem_nhds (by
      norm_num) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 ∧ |s| < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ)
        < 0 by norm_num) one_pos)] with s h1 h2
    exact ⟨h1, abs_lt.2 h2⟩
  refine tlu_of_ultra isOpen_H fun 𝒰 h𝒰 => ?_
  have hcU := hc'.mono_left h𝒰
  have hHP : ∀ᶠ s in (𝒰 : Filter ℝ), s ≠ 0 ∧ |s| < 1 ∧ HP (Phs Bp B ξ s) (basin (cc ψp ψ ξ
      s) 0) := by
    filter_upwards [h𝒰 hsmall] with s hs using ⟨hs.1, hs.2, Phs_HP hBp hB hnm hk0 hξ1 hs.1 hs.2⟩
  have hGv : ∀ᶠ s in (𝒰 : Filter ℝ), ∀ v : ℂ, 0 < v.im → Gr (cc ψp ψ ξ s) (Phs Bp B ξ s v) = 0 := by
    filter_upwards [hHP] with s hs v hv
    exact Gr_basin (i := 0) (by rw [← hs.2.2.img]; exact mem_image_of_mem _ hv)
  obtain ⟨g, hg, hlim⟩ := Ident.montel (𝒰 := 𝒰) isOpen_H (F := Phs Bp B ξ) fun x hx => by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_H x hx
    refine ⟨r, hr, 1 + (‖c₀‖ + 1), ?_⟩
    filter_upwards [hHP, hGv, hcU.norm.eventually (gt_mem_nhds (lt_add_one ‖c₀‖))] with s h1 h2 h3
    exact ⟨h1.2.2.diff.mono hrs, fun w hw => (norm_le_of_Gr' (h2 w (hrs hw))).trans (by linarith)⟩
  have hpt : ∀ v : ℂ, 0 < v.im → Tendsto (fun s => Phs Bp B ξ s v) 𝒰 (𝓝 (g v)) :=
      fun v hv => hlim.tendsto_at hv
  have hII : 0 < Complex.I.im := by simp
  have h2I : 0 < (2 * Complex.I).im := by simp
  -- `Φ(i) = 0`
  have gI : g Complex.I = 0 := by
    refine tendsto_nhds_unique (hpt _ hII) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hHP] with s hs using (Phs_I hBp hB hξ1 hs.1 hs.2.1).symm
  -- `Φ(2i) = f^n(0)`
  have g2 : g (2 * Complex.I) = Φ₀ (2 * Complex.I) := by
    have e : Complex.I - 1 / Complex.I = 2 * Complex.I := by rw [one_div, inv_I]; ring
    have h1 := hR.conj _ hII
    rw [hR.base, e] at h1
    rw [← h1]
    have h2 : Tendsto (fun s => (f (cc ψp ψ ξ s))^[k * nm] (Phs Bp B ξ s Complex.I))
        𝒰 (𝓝 ((f c₀)^[k * nm] 0)) := by
      have := (continuous_iter (k * nm)).continuousAt.tendsto.comp (hcU.prodMk_nhds (hpt _
          hII)); rwa [gI] at this
    refine tendsto_nhds_unique ?_ h2
    have h3 : Tendsto (fun s : ℝ => Gs ξ k s Complex.I) 𝒰 (𝓝[{v | 0 < v.im}] (2 * Complex.I)) := by
      obtain ⟨ρ, hρ, δ, hδ, h4, -⟩ := lemma_10_2_a hk hξ (v₀ := Complex.I) I_ne_zero
      have h00 : ((0 : ℝ), Complex.I) ∈ Ioo (-δ) δ ×ˢ ball Complex.I ρ := ⟨⟨by linarith,
          hδ⟩, mem_ball_self hρ⟩
      have h5 := (h4 _ h00).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds h00)
      have h6 : ContinuousAt (fun s : ℝ => Gs ξ k s Complex.I) 0 := ContinuousAt.comp (g
          := fun q : ℝ × ℂ => Gs ξ k q.1 q.2) (f := fun s : ℝ => (s, Complex.I)) h5 (by fun_prop)
      have h7 := h6.tendsto
      rw [Gs_zero, gg, e] at h7
      refine tendsto_nhdsWithin_iff.2 ⟨h7.mono_left (h𝒰.trans nhdsWithin_le_nhds), ?_⟩
      filter_upwards [hHP] with s hs
      exact (conj_all (B := B) (ψ := ψ) hBp hB hnm hk0 hξ1 hs.1 hs.2.1 hII).2
    refine (hlim.tendsto_comp ((hg.continuousOn) _ h2I) h2I h3).congr' ?_
    filter_upwards [hHP] with s hs
    exact (conj_all (B := B) (ψ := ψ) hBp hB hnm hk0 hξ1 hs.1 hs.2.1 hII).1.symm
  have hne : g (2 * Complex.I) ≠ g Complex.I := by
    rw [g2, gI, ← hR.base]
    intro h
    have := congrArg im (hR.hp.inj (le_of_lt h2I) (le_of_lt hII) h); simp at this
  -- the image is open and has bounded orbits
  have hK : ∀ v : ℂ, 0 < v.im → Gr c₀ (g v) = 0 := fun v hv => Gr_lim hcU (hpt v hv)
      (by filter_upwards [hGv] with s hs using hs v hv)
  have hopen : IsOpen (g '' {v | 0 < v.im}) := by
    rcases (hg.analyticOnNhd isOpen_H).is_constant_or_isOpen preconn_H with ⟨w, hw⟩ | h
    · exact absurd ((hw _ h2I).trans (hw _ hII).symm) hne
    · exact h _ subset_rfl isOpen_H
  have hm : MapsTo g {v | 0 < v.im} (basin c₀ 0) := by
    have h1 : g '' {v | 0 < v.im} ⊆ interior {z | Gr c₀ z = 0} := interior_maximal (by
        rintro _ ⟨v, hv, rfl⟩; exact hK v hv) hopen
    have h2 := (preconn_H.image g hg.continuousOn).subset_connectedComponentIn (x :=
        (0 : ℂ)) ⟨_, hII, gI⟩ h1
    exact fun v hv => h2 (mem_image_of_mem _ hv)
  exact hlim.congr_right (eq_of_two hR.hp hR.base hg hm gI g2)
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The point `v_*` (first part of the proof of Lemma 10.3) -/

/-- "This orbit stays bounded and away from `0` as `s ↓ 0`: some point of it has modulus at most
`1`, since larger moduli decrease, and
`v² ≤ (1+s²)² g_s(v)² + 2` and `1/|v| ≤ 2|g_s(v)| + |v|`." -/
lemma orbit_bound {l : ℕ} (hl : 0 < l) {s : ℝ} (hs1 : |s| < 1) {w : ℕ → ℝ} (h0 : ∀ i, w i ≠ 0)
    (hw : ∀ i, w (i + 1) = (w i - 1 / w i) / (1 + s ^ 2))
    (hp : ∀ i, w (i + l) = w i) (i : ℕ) : |w i| ≤ 2 * 4 ^ l ∧ 1 / (6 * 4 ^ l) ≤ |w i| := by
  have hs2 : 1 + s ^ 2 ≤ 2 := by nlinarith [abs_lt.1 hs1, sq_abs s, abs_nonneg s]
  have hs0 : 0 < 1 + s ^ 2 := by positivity
  have hg : ∀ i, w i - 1 / w i = (1 + s ^ 2) * w (i + 1) := fun i => by rw [hw]; field_simp
  have hq : ∀ i, w i ^ 2 = (1 + s ^ 2) * w (i + 1) * w i + 1 := fun i => by
    have := hg i; have h := h0 i; field_simp at this; nlinarith
  -- larger moduli decrease
  have hdec : ∀ i, 1 < |w i| → |w (i + 1)| < |w i| := fun i h => by
    have hpos := abs_pos.2 (h0 i)
    have h1 : |w (i + 1)| ≤ |w i - 1 / w i| := by
      rw [hg, abs_mul, abs_of_pos hs0]; nlinarith [abs_nonneg (w (i + 1)), sq_nonneg s]
    have h2 : |w i - 1 / w i| = |w i| - 1 / |w i| := by
      have e : w i - 1 / w i = w i * (1 - 1 / |w i| ^ 2) := by rw [sq_abs]; have := h0 i; field_simp
      have h3 : 1 / |w i| ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h4 : |1 - 1 / |w i| ^ 2| = 1 - 1 / |w i| ^ 2 := abs_of_nonneg (sub_nonneg.2 h3)
      rw [e, abs_mul, h4]
      generalize |w i| = x at *
      field_simp
    have h3 : 0 < 1 / |w i| := by positivity
    linarith
  have hone : ∀ j, ∃ i, j ≤ i ∧ i < j + l ∧ |w i| ≤ 1 := fun j => by
    by_contra! hcon
    have : ∀ m, m ≤ l → |w (j + m)| ≤ |w j| ∧ (0 < m → |w (j + m)| < |w j|) := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        obtain ⟨h1, -⟩ := ih (by omega)
        have h2 := hdec (j + m) (hcon _ (by omega) (by omega))
        rw [← Nat.add_assoc]
        exact ⟨by linarith, fun _ => by linarith⟩
    have h1 := (this l le_rfl).2 hl
    rw [hp] at h1; exact lt_irrefl _ h1
  have hback : ∀ i, w i ^ 2 + 1 ≤ 4 * (w (i + 1) ^ 2 + 1) := fun i => by
    have h1 := hq i
    have h2 : ((1 + s ^ 2) * w (i + 1)) ^ 2 ≤ 4 * w (i + 1) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg ((1 + s ^ 2) * w (i + 1) - w i)]
  have hmany : ∀ m i, w i ^ 2 + 1 ≤ 4 ^ m * (w (i + m) ^ 2 + 1) := fun m => by
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      have h1 := hback i; have h2 := ih (i + 1)
      rw [show i + 1 + m = i + (m + 1) by ring] at h2
      calc _ ≤ 4 * (4 ^ m * (w (i + (m + 1)) ^ 2 + 1)) := by linarith
        _ = _ := by rw [pow_succ]; ring
  have hR : ∀ i, |w i| ≤ 2 * 4 ^ l := fun i => by
    obtain ⟨i', h1, h2, h3⟩ := hone i
    have h4 := hmany (i' - i) i
    rw [Nat.add_sub_cancel' h1] at h4
    have h5 : (4 : ℝ) ^ (i' - i) ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
    have h6 : w i' ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w i')]
    have h7 : (1 : ℝ) ≤ 4 ^ l := one_le_pow₀ (by norm_num)
    have h8 : w i ^ 2 ≤ 4 ^ l * 2 := by
      calc _ ≤ (4 : ℝ) ^ (i' - i) * (w i' ^ 2 + 1) := by linarith
        _ ≤ _ := by gcongr; linarith
    exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  refine ⟨hR i, ?_⟩
  have h1 := h0 i
  have h2 : |1 / w i| ≤ 6 * 4 ^ l := by
    have e : 1 / w i = w i - (1 + s ^ 2) * w (i + 1) := by linarith [hg i]
    have h3 := abs_sub (w i) ((1 + s ^ 2) * w (i + 1))
    rw [abs_mul, abs_of_pos hs0] at h3
    have h4 : (1 + s ^ 2) * |w (i + 1)| ≤ 2 * (2 * 4 ^ l) := mul_le_mul hs2 (hR _) (abs_nonneg _)
        (by norm_num)
    rw [e]; linarith [hR i]
  rw [abs_div, abs_one] at h2
  exact (one_div_le (by positivity) (abs_pos.2 h1)).2 h2

section
variable {k : ℕ} {ξ : ℂ}

lemma ofReal_re_eq {z : ℂ} (h : z.im = 0) : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp
    [h]

/-- "Let `v_*` be a limit along a subsequence" (here along an ultrafilter) -/
theorem exists_vstar (hk : 2 ≤ k) (hξ : IsPrimitiveRoot ξ k) {l : ℕ} (hl : 0 < l)
    (𝒰 : Ultrafilter ℝ) (h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0) {v : ℝ → ℂ}
    (hv : ∀ᶠ s in (𝒰 : Filter ℝ), (v s).im = 0 ∧ (∀ i, (Gs ξ k s)^[i] (v s) ≠ 0) ∧ (Gs ξ k s)^[l]
        (v s) = v s) :
    ∃ vs : ℂ, vs.im = 0 ∧ Tendsto v 𝒰 (𝓝 vs) ∧ (∀ i, gg^[i] vs ≠ 0) ∧ gg^[l] vs = vs := by
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have h0U : (𝒰 : Filter ℝ) ≤ 𝓝 0 := h𝒰.trans nhdsWithin_le_nhds
  have hb : ∀ᶠ s in (𝒰 : Filter ℝ), ∀ i, ((Gs ξ k s)^[i] (v s)).im = 0 ∧ ‖(Gs ξ k s)^[i]
      (v s)‖ ≤ 2 * 4 ^ l ∧ 1 / (6 * 4 ^ l) ≤ ‖(Gs ξ k s)^[i] (v s)‖ := by
    filter_upwards [hv, h𝒰 self_mem_nhdsWithin, h0U (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        one_pos)] with s ⟨h1, h2, h3⟩ h4 h5
    have him : ∀ i, ((Gs ξ k s)^[i] (v s)).im = 0 := fun i => Gs_iter_real hξ1 h5.1 h1 i
    have h6 := orbit_bound hl (s := s) (abs_lt.2 h5) (w := fun i => ((Gs ξ k s)^[i] (v s)).re)
      (fun i h => h2 i (by rw [← ofReal_re_eq (him i), h, ofReal_zero]))
      (fun i => by
        have e : (Gs ξ k s)^[i + 1] (v s) = (((((Gs ξ k s)^[i] (v s)).re - 1 / ((Gs ξ k s)^[i]
            (v s)).re) / (1 + s ^ 2) : ℝ) : ℂ) := by
          rw [Function.iterate_succ_apply']
          conv_lhs => rw [← ofReal_re_eq (him i)]
          rw [Gs, ite_eq_right (not_lt.2 (le_of_lt h4)), gg]; push_cast; ring
        simp only [e, ofReal_re])
      (fun i => by simp only [Function.iterate_add_apply, h3])
    intro i
    have h7 := h6 i
    have e : ‖(Gs ξ k s)^[i] (v s)‖ = |((Gs ξ k s)^[i] (v s)).re| := by
      conv_lhs => rw [← ofReal_re_eq (him i)]
      rw [norm_real, Real.norm_eq_abs]
    exact ⟨him i, by rw [e]; exact h7.1, by rw [e]; exact h7.2⟩
  obtain ⟨vs, -, hlim⟩ := (isCompact_closedBall (0 : ℂ) (2 * 4 ^ l)).ultrafilter_le_nhds (𝒰.map v)
      (by
    rw [le_principal_iff]
    change ∀ᶠ s in (𝒰 : Filter ℝ), v s ∈ closedBall (0 : ℂ) (2 * 4 ^ l)
    filter_upwards [hb] with s hs using mem_closedBall_zero_iff.2 (hs 0).2.1)
  have hlim' : Tendsto v 𝒰 (𝓝 vs) := hlim
  have key : ∀ i, Tendsto (fun s => (Gs ξ k s)^[i] (v s)) 𝒰 (𝓝 (gg^[i] vs)) ∧ gg^[i] vs ≠ 0 := by
    have hne : ∀ i z, Tendsto (fun s => (Gs ξ k s)^[i] (v s)) 𝒰 (𝓝 z) → z ≠ 0 := fun i z h => by
      have h1 : 1 / (6 * 4 ^ l) ≤ ‖z‖ := ge_of_tendsto h.norm (by
          filter_upwards [hb] with s hs using (hs i).2.2)
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1)
    intro i
    induction i with
    | zero => exact ⟨hlim', hne 0 _ hlim'⟩
    | succ i ih =>
      have h2 : Tendsto (fun s => (Gs ξ k s)^[i + 1] (v s)) 𝒰 (𝓝 (gg^[i + 1] vs)) := by
        obtain ⟨ρ, hρ, δ, hδ, h4, -⟩ := lemma_10_2_a hk hξ ih.2
        have h00 : ((0 : ℝ), gg^[i] vs) ∈ Ioo (-δ) δ ×ˢ ball (gg^[i] vs) ρ := ⟨⟨by linarith, hδ⟩,
            mem_ball_self hρ⟩
        have h5 := ((h4 _ h00).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
            h00)).tendsto.comp ((show Tendsto id (𝒰 : Filter ℝ) (𝓝 0) from h0U).prodMk_nhds ih.1)
        simp only [Function.iterate_succ_apply']
        rw [Gs_zero] at h5; exact h5
      exact ⟨h2, hne _ _ h2⟩
  refine ⟨vs, ?_, hlim', fun i => (key i).2, ?_⟩
  · refine tendsto_nhds_unique ((continuous_im.tendsto vs).comp hlim') (tendsto_const_nhds.congr'
      ?_)
    filter_upwards [hv] with s hs using hs.1.symm
  · refine tendsto_nhds_unique ((key l).1.congr' ?_) hlim'
    filter_upwards [hv] with s hs using hs.2.2
end

/-! ## Closing up a family of paths -/

lemma reparam {A : Set ℝ} {γ : ℝ → ℝ → ℂ} (hγ : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2)
    (A ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => γ p.1 (p.2 / (1 - p.2))) (A ×ˢ Ico 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 / (1 - p.2)) (A ×ˢ Ico 0 1) :=
    continuous_snd.continuousOn.div (continuous_const.sub continuous_snd).continuousOn fun p hp =>
        (sub_pos.2 hp.2.2).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2 / (1 - p.2))) (A ×ˢ Ico 0 1) :=
      continuous_fst.continuousOn.prodMk h1
  exact ContinuousOn.comp (g := fun p : ℝ × ℝ => γ p.1 p.2) hγ h2 fun p hp => ⟨hp.1,
      div_nonneg hp.2.1 (sub_pos.2 hp.2.2).le⟩

lemma close_up {A : Set ℝ} {γ : ℝ → ℝ → ℂ} {y : ℝ → ℂ}
    (hγ : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (A ×ˢ Ici 0))
    (H :
      ∀ s₀ ∈ A,
        ∀ ε > 0,
          ∃ δ > 0, ∃ T : ℝ, ∀ s ∈ A, |s - s₀| < δ → ∀ τ, T ≤ τ → ‖γ s τ - y s₀‖ < ε) :
    ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then γ p.1 (p.2 / (1 - p.2)) else y p.1)
      (A ×ˢ Icc 0 1) :=
  by
  rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
  rcases ht₀.2.lt_or_eq with h1 | h1
  · have h2 := reparam hγ
    have h3 :=
      (h2.congr (g := fun p : ℝ × ℝ => if p.2 < 1 then γ p.1 (p.2 / (1 - p.2)) else y p.1)
          fun p hp => ite_eq_left hp.2.2)
        (s₀, t₀) ⟨hs₀, ht₀.1, h1⟩
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually (gt_mem_nhds h1))] with p hp
      h4
    exact ⟨hp.1, hp.2.1, h4⟩
  · simp only at h1; subst h1
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨δ, hδ, T, hT⟩ := H s₀ hs₀ (ε / 2) (by positivity)
    have hy : ∀ s ∈ A, |s - s₀| < δ → ‖y s - y s₀‖ ≤ ε / 2 := fun s hs h2 =>
      by
      have h3 : Tendsto (γ s) atTop (𝓝 (y s)) :=
        by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨δ', hδ', T', hT'⟩ := H s hs η hη
        exact
          ⟨T', fun τ hτ => by rw [dist_eq_norm]; exact hT' s hs (by simpa using hδ') τ hτ⟩
      exact
        le_of_tendsto (h3.sub_const _).norm
          (by filter_upwards [eventually_ge_atTop T] with τ hτ using (hT s hs h2 τ hτ).le)
    have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), |p.1 - s₀| < δ :=
      by
      have : Continuous fun p : ℝ × ℝ => |p.1 - s₀| := by fun_prop
      exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
    have h5 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), max T 0 * (1 - p.2) < p.2 :=
      by
      have h6 : Continuous fun p : ℝ × ℝ => p.2 - max T 0 * (1 - p.2) := by fun_prop
      filter_upwards [h6.continuousAt.eventually
          (lt_mem_nhds
            (show (0 : ℝ) < (s₀, (1 : ℝ)).2 - max T 0 * (1 - (s₀, (1 : ℝ)).2) by
              simp))] with
        p hp
      linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h4,
      mem_nhdsWithin_of_mem_nhds h5] with p hp h6 h7
    simp only [lt_irrefl, ite_false]
    rw [dist_eq_norm]
    split_ifs with h8
    · have h9 : T ≤ p.2 / (1 - p.2) :=
        by
        rw [le_div_iff₀ (by linarith)]
        exact (mul_le_mul_of_nonneg_right (le_max_left T 0) (by linarith)).trans h7.le
      linarith [hT p.1 hp.1 h6 _ h9]
    · linarith [hy p.1 hp.1 h6]

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The coordinate `v(x_s)` for `s > 0` -/

section
variable {ψp ψ ap a : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ}

/-- "Its coordinate `v(x_s)` is real, of period `l` under `g_s`, and is not `0` or `∞`." -/
lemma coord_pos (hB : Charts ψ (k * nm) a B) (hn : 0 < k * nm) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    {x : ℂ} {m : ℕ} (hm : 0 < m)
    (hx : x ∈ frontier (basin (ψ (rs s)) 0)) (hf : (f (ψ (rs s)))^[m * (k * nm)] x = x)
        (hne : (f (ψ (rs s)))^[k * nm] x ≠ x) :
    ∃ v : ℂ, v.im = 0 ∧ (∀ i, (Gs ξ k s)^[i] v ≠ 0) ∧ (Gs ξ k s)^[m] v = v ∧ Phs Bp B ξ s v = x :=
        by
  obtain ⟨hr0, hr1⟩ := rs_mem h0 h1
  have e2 := (rs_unit h0 h1).2
  have hJ : JordanChart (B (rs s) 0) := hB.chart _ (by rw [e2]; exact hr0) (by rw [e2]; exact hr1)
      0 hn
  obtain ⟨u, hu, rfl⟩ := bdry_coord hJ (hB.img _ (by rw [e2]; exact hr0) (by rw [e2]; exact hr1)
      0 hn) hx
  have hU : ∀ i, ‖(Qr (rs s))^[i] u‖ = 1 := fun i => by
    induction i with
    | zero => exact hu
    | succ i ih => rw [Function.iterate_succ_apply']; exact norm_Qr_one hr1 hr0.le ih
  have hit : ∀ i, (f (ψ (rs s)))^[i * (k * nm)] (B (rs s) 0 u) = B (rs s) 0 ((Qr (rs s))^[i] u) :=
      fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih,
        ret_pos hB hn h0 h1 (hU i).le, Function.iterate_succ_apply']
  have hmem : ∀ i, (Qr (rs s))^[i] u ∈ closedBall (0 : ℂ) 1 := fun i => mem_closedBall_zero_iff.2
      (hU i).le
  have hper : (Qr (rs s))^[m] u = u := hJ.inj (hmem m) (hmem 0) (by rw [← hit, hf])
  have hr1' : (1 : ℂ) + rs s ≠ 0 := by exact_mod_cast (show (1 + rs s : ℝ) ≠ 0 by linarith)
  have hr2' : (1 : ℂ) - rs s ≠ 0 := by exact_mod_cast (show (1 - rs s : ℝ) ≠ 0 by linarith)
  have q1 : Qr (rs s) (-1) = -1 := by
    rw [Qr, show (1 : ℂ) - rs s * -1 = 1 + rs s by ring, show (-1 : ℂ) * (rs s - -1) = -(1 + rs s)
        by ring, neg_div, div_self hr1']
  have q2 : Qr (rs s) 1 = -1 := by
    rw [Qr, show (1 : ℂ) - rs s * 1 = 1 - rs s by ring, show (1 : ℂ) * (rs s - 1) = -(1 - rs s)
        by ring, neg_div, div_self hr2']
  have hn1 : ∀ i, (Qr (rs s))^[i] u ≠ -1 := fun i hi => by
    have h2 : (Qr (rs s))^[m * (i + 1)] u = u :=
      by rw [Function.iterate_mul]; exact Function.iterate_fixed hper _
    have h3 : (Qr (rs s))^[m * (i + 1)] u = -1 := by
      have : i ≤ m * (i + 1) := by nlinarith
      rw [← Nat.sub_add_cancel this, Function.iterate_add_apply, hi]; exact Function.iterate_fixed
          q1 _
    rw [h2] at h3
    apply hne
    rw [ret_pos hB hn h0 h1 hu.le, h3, q1]
  have hp1 : ∀ i, (Qr (rs s))^[i] u ≠ 1 := fun i hi => hn1 (i + 1) (by rw
      [Function.iterate_succ_apply', hi, q2])
  have h1b : ∀ i, 1 + (Qr (rs s))^[i] u ≠ 0 := fun i h => hn1 i (by linear_combination h)
  have him : ∀ i, (vt s ((Qr (rs s))^[i] u)).im = 0 := fun i => by rw [vt_im h0 (h1b i), hU]; simp
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hv0 : ∀ i, vt s ((Qr (rs s))^[i] u) ≠ 0 := fun i => by
    rw [vt]; exact div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.2 (hp1 i).symm))
        (mul_ne_zero hs' (h1b i))
  have hG : ∀ i, (Gs ξ k s)^[i] (vt s u) = vt s ((Qr (rs s))^[i] u) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Gs, ite_eq_right
          (not_lt.2 h0.le)]
      have h4 : 0 ≤ (gg (vt s ((Qr (rs s))^[i] u)) / (1 + (s : ℂ) ^ 2)).im :=
          by rw [ofReal_inv_im, gg_im, him]; simp
      have h5 : vt s ((Qr (rs s))^[i] u) + Complex.I * s ≠ 0 := fun h => by
        have := congrArg im h; rw [add_im, him] at this; simp at this; linarith
      have h6 := Qr_bt h0 (hv0 i) (den_ne h0.le (him i).ge) h5
      rw [bt_vt h0.ne' (h1b i)] at h6
      rw [h6, vt_bt h0.ne' (den_ne h0.le h4)]
  refine ⟨vt s u, him 0, fun i => by rw [hG]; exact hv0 i, by rw [hG, hper], ?_⟩
  have him0 : 0 ≤ (vt s u).im := (him 0).ge
  have h1b0 : 1 + u ≠ 0 := h1b 0
  rw [Phs_pos h0 him0, bt_vt h0.ne' h1b0]

/-! ## `Φ_s` for all `|s| < 1`, with `Φ₀` at `s = 0` -/

/-- `Φ_s`, also for `s = 0` -/
noncomputable def Ph0 (Bp B : ℂ → ℕ → ℂ → ℂ) (ξ : ℂ) (Φ₀ : ℂ → ℂ) (s : ℝ) : ℂ → ℂ := if s =
    0 then Φ₀ else Phs Bp B ξ s

/-- the situation near the root -/
structure Root (ψp ψ : ℂ → ℂ) (nm k : ℕ) (ξ : ℂ) (Bp B : ℂ → ℕ → ℂ → ℂ) (Φ₀ : ℂ → ℂ) : Prop where
  hk : 2 ≤ k
  hξ : IsPrimitiveRoot ξ k
  hnm : 0 < nm
  bp : ∃ ap, Charts ψp nm ap Bp
  b : ∃ a, Charts ψ (k * nm) a B
  hc : ContinuousOn (cc ψp ψ ξ) (Icc (-1) 1)
  model : RootModel (cc ψp ψ ξ 0) (k * nm) Φ₀

namespace Root
variable {Φ₀ : ℂ → ℂ} (R : Root ψp ψ nm k ξ Bp B Φ₀)
include R

lemma norm_ξ : ‖ξ‖ = 1 := R.hξ.norm'_eq_one (by have := R.hk; omega)
lemma k_pos : 0 < k := by have := R.hk; omega

lemma lim : TendstoLocallyUniformlyOn (Phs Bp B ξ) Φ₀ (𝓝[≠] 0) {v | 0 < v.im} := by
  obtain ⟨ap, hBp⟩ := R.bp; obtain ⟨a, hB⟩ := R.b
  exact lemma_10_2_b R.hk R.hξ hBp hB R.hnm (R.hc 0 (by constructor <;> norm_num)) R.model

lemma hp {s : ℝ} (hs : |s| < 1) : HP (Ph0 Bp B ξ Φ₀ s) (basin (cc ψp ψ ξ s) 0) := by
  obtain ⟨ap, hBp⟩ := R.bp; obtain ⟨a, hB⟩ := R.b
  unfold Ph0
  split_ifs with h
  · rw [h]; exact R.model.hp
  · exact Phs_HP hBp hB R.hnm R.k_pos R.norm_ξ h hs

lemma conj {s : ℝ} (hs : |s| < 1) {v : ℂ} (hv : 0 < v.im) (l : ℕ) :
    (f (cc ψp ψ ξ s))^[l * (k * nm)] (Ph0 Bp B ξ Φ₀ s v) = Ph0 Bp B ξ Φ₀ s ((Gs ξ k s)^[l] v)
        ∧ 0 < ((Gs ξ k s)^[l] v).im := by
  obtain ⟨ap, hBp⟩ := R.bp; obtain ⟨a, hB⟩ := R.b
  unfold Ph0
  split_ifs with h
  · subst h
    induction l with
    | zero => simpa using hv
    | succ l ih =>
      have h1 := R.model.conj _ ih.2
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih.1,
          Function.iterate_succ_apply', h1, Gs_zero]
      refine ⟨rfl, ?_⟩
      have h2 := ih.2
      rw [Gs_zero] at h2
      rw [gg_im]; positivity
  · exact conj_iter hBp hB R.hnm R.k_pos R.norm_ξ h hs hv l

lemma joint : ContinuousOn (fun p : ℝ × ℂ => Ph0 Bp B ξ Φ₀ p.1 p.2) (Ioo (-1) 1 ×ˢ {v | 0 < v.im})
    := by
  obtain ⟨ap, hBp⟩ := R.bp; obtain ⟨a, hB⟩ := R.b
  rintro ⟨s₀, v₀⟩ ⟨hs₀, hv₀⟩
  by_cases h : s₀ = 0
  · subst h
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 R.lim (ε / 2) (by positivity)
        v₀ hv₀
    have ht' : t ∈ 𝓝 v₀ := by rwa [isOpen_H.nhdsWithin_eq hv₀] at ht
    have h2 : ContinuousAt Φ₀ v₀ := (R.model.hp.diff.differentiableAt (isOpen_H.mem_nhds
        hv₀)).continuousAt
    have h3 := Metric.continuousAt_iff'.1 h2 (ε / 2) (by positivity)
    have h4 : ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 → ∀ y ∈ t, dist (Φ₀ y) (Phs Bp B ξ s y) < ε / 2 :=
        eventually_nhdsWithin_iff.1 h1
    rw [nhds_prod_eq]
    filter_upwards [h4.prod_mk (h3.and (show ∀ᶠ y in 𝓝 v₀, y ∈ t from ht'))] with p ⟨h5, h6, h7⟩
    have e0 : Ph0 Bp B ξ Φ₀ 0 v₀ = Φ₀ v₀ := by rw [Ph0, ite_eq_left rfl]
    simp only [e0]
    unfold Ph0
    split_ifs with h8
    · linarith
    · have := dist_triangle_left (Phs Bp B ξ p.1 p.2) (Φ₀ v₀) (Φ₀ p.2)
      linarith [h5 h8 p.2 h7]
  · have h1 := Phs_joint hBp hB R.norm_ξ (s₀, v₀) ⟨⟨h, abs_lt.2 hs₀⟩, show 0 ≤ v₀.im from le_of_lt
      hv₀⟩
    have h2 : ContinuousWithinAt (fun p : ℝ × ℂ => Phs Bp B ξ p.1 p.2) (Ioo (-1) 1 ×ˢ {v | 0 <
        v.im}) (s₀, v₀) := by
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually
          (isOpen_ne.mem_nhds h))] with p hp h3
      exact ⟨⟨h3, abs_lt.2 hp.1⟩, show 0 ≤ p.2.im from le_of_lt hp.2⟩
    refine h2.congr_of_eventuallyEq ?_ (by simp only [Ph0, ite_eq_right h])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually (isOpen_ne.mem_nhds
        h))] with p h3
    simp only [Ph0, ite_eq_right h3]

/-- for `s₀ ≠ 0` the continuity includes the boundary of the half-plane -/
lemma joint_ne {s₀ : ℝ} (hs₀ : |s₀| < 1) (h : s₀ ≠ 0) {v₀ : ℂ} (hv₀ : 0 ≤ v₀.im) :
    ContinuousWithinAt (fun p : ℝ × ℂ => Ph0 Bp B ξ Φ₀ p.1 p.2) (Ioo (-1) 1 ×ˢ {v | 0 ≤ v.im})
        (s₀, v₀) := by
  obtain ⟨ap, hBp⟩ := R.bp; obtain ⟨a, hB⟩ := R.b
  have h2 : ContinuousWithinAt (fun p : ℝ × ℂ => Phs Bp B ξ p.1 p.2) (Ioo (-1) 1 ×ˢ {v | 0 ≤
      v.im}) (s₀, v₀) := by
    refine (Phs_joint hBp hB R.norm_ξ (s₀, v₀) ⟨⟨h, hs₀⟩, hv₀⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually
        (isOpen_ne.mem_nhds h))] with p hp h3
    exact ⟨⟨h3, abs_lt.2 hp.1⟩, hp.2⟩
  refine h2.congr_of_eventuallyEq ?_ (by simp only [Ph0, ite_eq_right h])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually (isOpen_ne.mem_nhds h))]
      with p h3
  simp only [Ph0, ite_eq_right h3]

/-- boundary points of the half-plane go to the boundary of the basin -/
lemma front {s : ℝ} (hs : |s| < 1) {v : ℂ} (hv : v.im = 0) : Ph0 Bp B ξ Φ₀ s v ∈ frontier (basin
    (cc ψp ψ ξ s) 0) := by
  have h := R.hp hs
  have h1 : v ∈ closure {w : ℂ | 0 < w.im} := by
    rw [closure_setOfPred_lt_im]; exact hv.ge
  refine ⟨?_, ?_⟩
  · rw [← h.img]
    have h2 : ContinuousWithinAt (Ph0 Bp B ξ Φ₀ s) {w : ℂ | 0 < w.im} v := (h.cont v hv.ge).mono
        fun w hw => show 0 ≤ w.im from le_of_lt hw
    exact h2.mem_closure_image h1
  · rw [(isOpen_basin _ _).interior_eq, ← h.img]
    rintro ⟨w, hw, he⟩
    have := h.inj (show 0 ≤ w.im from le_of_lt hw) (show 0 ≤ v.im from hv.ge) he
    rw [this] at hw; exact absurd hv (ne_of_gt hw)
end Root
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## Lemma 10.3 near the root -/

namespace Inv
variable {P h : ℝ → ℂ → ℂ} {v : ℂ} {M r δ : ℝ}

lemma fix_im (W : Inv P h v M r δ) (hv : v.im = 0) (hreal : ∀ s ∈ Ioo (-δ) δ, ∀ x : ℂ, x.im =
    0 → (P s x).im = 0) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {z : ℂ}
    (hz : z ∈ closedBall v r) (hf : P s z = z) : z.im = 0 := by
  have h1 := W.im_eq hv hreal hs hz
  rw [hf, show z.im - M * z.im = -((M - 1) * z.im) by ring, abs_neg, abs_mul, abs_of_pos (by
      linarith [W.M_gt])] at h1
  have := W.M_gt
  have h2 := abs_nonneg z.im
  exact abs_eq_zero.1 (by nlinarith)

/-- the end point of the path is a continuous function of `s`, uniformly approached -/
lemma pw_unif (W : Inv P h v M r δ) {z : ℝ → ℂ} (hz : ∀ s ∈ Ioo (-δ) δ, z s ∈ closedBall v r ∧ h s
    (z s) = z s) : ∀ s₀ ∈ Ioo (-δ) δ, ∀ ε > 0, ∃ δ' > 0, ∃ T : ℝ,
    ∀ s ∈ Ioo (-δ) δ, |s - s₀| < δ' → ∀ τ, T ≤ τ → ‖pw h v r s τ - z s₀‖ < ε := by
  intro s₀ hs₀ ε hε
  obtain ⟨T, hT0, hT⟩ := W.pw_lim (show 0 < ε / 4 by positivity)
  have h1 : ContinuousWithinAt (fun s => pw h v r s T) (Ioo (-δ) δ) s₀ :=
    ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => pw h v r q.1 q.2) (f := fun s : ℝ => (s, T))
        (W.pw_cont (s₀, T) ⟨hs₀, hT0⟩) (by fun_prop) fun s hs => ⟨hs, hT0⟩
  obtain ⟨δ', hδ', h2⟩ := Metric.continuousWithinAt_iff.1 h1 (ε / 4) (by positivity)
  refine ⟨δ', hδ', T, fun s hs hd τ hτ => ?_⟩
  have h3 := hT s hs (z s) (hz s hs).1 (hz s hs).2 τ hτ
  have h4 := hT s hs (z s) (hz s hs).1 (hz s hs).2 T le_rfl
  have h5 := h2 hs hd
  have h6 := hT s₀ hs₀ (z s₀) (hz s₀ hs₀).1 (hz s₀ hs₀).2 T le_rfl
  rw [dist_eq_norm] at h5
  have e : pw h v r s τ - z s₀ = (pw h v r s τ - z s) - (pw h v r s T - z s) + (pw h v r s T - pw
      h v r s₀ T) + (pw h v r s₀ T - z s₀) := by ring
  rw [e]
  have h7 := norm_add_le ((pw h v r s τ - z s) - (pw h v r s T - z s) + (pw h v r s T - pw h v r
      s₀ T)) (pw h v r s₀ T - z s₀)
  have h8 := norm_add_le ((pw h v r s τ - z s) - (pw h v r s T - z s)) (pw h v r s T - pw h v r s₀
      T)
  have h9 := norm_sub_le (pw h v r s τ - z s) (pw h v r s T - z s)
  linarith
end Inv

section
variable {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {Bp B : ℂ → ℕ → ℂ → ℂ} {Φ₀ : ℂ → ℂ}

namespace Root

/-- **Lemma 10.3** for one neighborhood of `v_*`: the paths `ϖ_s`, and `x_s = Φ_s(v_s)` for small
`|s|`. -/
theorem local_paths (R : Root ψp ψ nm k ξ Bp B Φ₀) (hcyc : ∀ (x : ℂ) (l : ℕ), 0 < l → (f (cc ψp ψ
    ξ 0))^[l] x = x → 1 < ‖deriv (f (cc ψp ψ ξ 0))^[l] x‖ ∨
      (f (cc ψp ψ ξ 0))^[k * nm] x = x) {m : ℕ} (hm : 0 < m) {x : ℝ → ℂ} (hxc : ContinuousOn x
          (Icc (-1) 1))
    (hx : ∀ s ∈ Icc (-1 : ℝ) 1, (f (cc ψp ψ ξ s))^[m * (k * nm)] (x s) = x s) (𝒰 : Ultrafilter ℝ)
        (h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0) {v : ℝ → ℂ} {vs : ℂ}
    (hv : ∀ᶠ s in (𝒰 : Filter ℝ), (Gs ξ k s)^[m] (v s) = v s ∧ Phs Bp B ξ s (v s) = x s)
        (hvs : Tendsto v 𝒰 (𝓝 vs)) (him : vs.im = 0)
    (h0 : ∀ i, gg^[i] vs ≠ 0) (hfix : gg^[m] vs = vs) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (ϖ : ℝ → ℝ → ℂ), 0 < δ ∧ δ < 1 ∧ ContinuousOn (fun p : ℝ × ℝ => ϖ p.1 p.2) (Ioo (-δ)
        δ ×ˢ Icc 0 1) ∧
      (∀ s ∈ Ioo (-δ) δ, (∀ t ∈ Icc (0 : ℝ) 1, ‖ϖ s t - vs‖ < ε) ∧ (∀ t ∈ Ico (0 : ℝ) 1,
          0 < (ϖ s t).im) ∧ (ϖ s 1).im = 0) ∧ ϖ 0 1 = vs ∧
      (∀ s ∈ Ioo (-δ) δ, Ph0 Bp B ξ Φ₀ s (ϖ s 1) = x s) ∧
      ContinuousOn (fun p : ℝ × ℝ => if p.2 < 1 then Ph0 Bp B ξ Φ₀ p.1 (ϖ p.1 p.2) else x p.1)
          (Ioo (-δ) δ ×ˢ Icc 0 1) := by
  have h0U : (𝒰 : Filter ℝ) ≤ 𝓝 0 := h𝒰.trans nhdsWithin_le_nhds
  set P : ℝ → ℂ → ℂ := fun s => (Gs ξ k s)^[m] with hP
  have hP0 : P 0 = gg^[m] := by simp only [P, Gs_zero]
  have hnice : Nice P vs := nice_iter R.hk R.hξ m fun i _ => h0 i
  obtain ⟨-, M, -, hM, hMd⟩ := gg_mult him m fun i _ => h0 i
  obtain ⟨h, r, δ₁, hrε, hδ₁, W⟩ := exists_Inv (P := P) hnice (by rw [hP0]; exact hMd) (hM hm)
      (by rw [hP0]; exact hfix) (show 0 < min (ε / 2) (1 / 2) by positivity)
  have hr2 : r ≤ ε / 2 := hrε.trans (min_le_left _ _)
  have hδ12 : δ₁ ≤ 1 / 2 := hδ₁.trans (min_le_right _ _)
  have hδpos := W.δ_pos
  have hA1 : ∀ s ∈ Ioo (-δ₁) δ₁, s ∈ Ioo (-1 : ℝ) 1 := fun s hs => ⟨by linarith [hs.1],
      by linarith [hs.2]⟩
  have hA2 : ∀ s ∈ Ioo (-δ₁) δ₁, |s| < 1 := fun s hs => abs_lt.2 (hA1 s hs)
  have hreal : ∀ s ∈ Ioo (-δ₁) δ₁, ∀ x : ℂ, x.im = 0 → (P s x).im = 0 := fun s hs x hx =>
      Gs_iter_real R.norm_ξ (hA1 s hs).1 hx m
  have h00 : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδpos⟩
  have hex : ∀ s, ∃ z, s ∈ Ioo (-δ₁) δ₁ → z ∈ closedBall vs r ∧ h s z = z := fun s => by
    by_cases hs : s ∈ Ioo (-δ₁) δ₁
    · obtain ⟨z, h1, h2⟩ := W.exists_fix hs; exact ⟨z, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose z hz using hex
  have hzP : ∀ s ∈ Ioo (-δ₁) δ₁, P s (z s) = z s := fun s hs => by
    have := W.inv s hs (z s) (hz s hs).1; rwa [(hz s hs).2] at this
  have hzim : ∀ s ∈ Ioo (-δ₁) δ₁, (z s).im = 0 := fun s hs => W.fix_im him hreal hs (hz s hs).1
      (hzP s hs)
  have hvsm : vs ∈ closedBall vs r := mem_closedBall_self W.r_pos.le
  have hz0 : z 0 = vs := W.fix_unique h00 (hz 0 h00).1 hvsm (hzP 0 h00) (by rw [hP0]; exact hfix)
  have hpim : ∀ s ∈ Ioo (-δ₁) δ₁, ∀ τ, 0 ≤ τ → 0 < (Inv.pw h vs r s τ).im := fun s hs τ hτ =>
      W.pw_im him hreal hs hτ
  have hpl : ∀ s ∈ Ioo (-δ₁) δ₁, Tendsto (Inv.pw h vs r s) atTop (𝓝 (z s)) := fun s hs => by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T, hT0, hT⟩ := W.pw_lim hη
    exact ⟨T, fun τ hτ => by rw [dist_eq_norm]; exact hT s hs (z s) (hz s hs).1 (hz s hs).2 τ hτ⟩
  -- the paths in the dynamical plane
  set γ : ℝ → ℝ → ℂ := fun s τ => Ph0 Bp B ξ Φ₀ s (Inv.pw h vs r s τ) with hγ
  have hγc : ContinuousOn (fun q : ℝ × ℝ => γ q.1 q.2) (Ioo (-δ₁) δ₁ ×ˢ Ici 0) :=
    ContinuousOn.comp (g := fun p : ℝ × ℂ => Ph0 Bp B ξ Φ₀ p.1 p.2) (f := fun q : ℝ × ℝ => (q.1,
        Inv.pw h vs r q.1 q.2)) R.joint
      (continuous_fst.continuousOn.prodMk W.pw_cont) fun q hq => ⟨hA1 _ hq.1, hpim _ hq.1 _ hq.2⟩
  have hγF : ∀ s ∈ Ioo (-δ₁) δ₁, ∀ τ, 0 ≤ τ → (f (cc ψp ψ ξ s))^[m * (k * nm)] (γ s (τ + 1)) =
      γ s τ := fun s hs τ hτ => by
    have h1 := (R.conj (hA2 s hs) (hpim s hs (τ + 1) (by linarith)) m).1
    have h2 := W.pw_step hs hτ
    simp only [γ]; rw [h1]; exact congrArg _ h2
  have hγl : ∀ s ∈ Ioo (-δ₁) δ₁, Tendsto (γ s) atTop (𝓝 (Ph0 Bp B ξ Φ₀ s (z s))) := fun s hs => by
    have h1 := (R.hp (hA2 s hs)).cont (z s) (hzim s hs).ge
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpl s hs, ?_⟩)
    filter_upwards [eventually_ge_atTop 0] with τ hτ using le_of_lt (hpim s hs τ hτ)
  have hshift : Tendsto (fun τ : ℝ => τ + 1) atTop atTop := tendsto_atTop_add_const_right _ _
      tendsto_id
  have hγfix : ∀ s ∈ Ioo (-δ₁) δ₁, (f (cc ψp ψ ξ s))^[m * (k * nm)] (Ph0 Bp B ξ Φ₀ s (z s)) =
      Ph0 Bp B ξ Φ₀ s (z s) := fun s hs => by
    have h1 := (((differentiable_f (cc ψp ψ ξ s)).iterate (m * (k * nm))).continuous.tendsto
        _).comp ((hγl s hs).comp hshift)
    refine tendsto_nhds_unique (h1.congr' ?_) (hγl s hs)
    filter_upwards [eventually_ge_atTop 0] with τ hτ using hγF s hs τ hτ
  -- the landing point at the root
  set p := Φ₀ vs with hp
  have e0 : Ph0 Bp B ξ Φ₀ 0 = Φ₀ := by rw [Ph0, ite_eq_left rfl]
  have hp0 : Ph0 Bp B ξ Φ₀ 0 (z 0) = p := by rw [e0, hz0]
  have hpfix : (f (cc ψp ψ ξ 0))^[m * (k * nm)] p = p := by have := hγfix 0 h00; rwa [hp0] at this
  -- "This point is not fixed by `f^n`"
  have hpn : (f (cc ψp ψ ξ 0))^[k * nm] p ≠ p := by
    have hgv : vs ≠ 0 := h0 0
    have hggim : (gg vs).im = 0 := by rw [gg_im, him, zero_mul]
    have h1 : Tendsto (fun τ => (f (cc ψp ψ ξ 0))^[k * nm] (γ 0 τ)) atTop (𝓝 ((f (cc ψp ψ ξ 0))^[k
        * nm] p)) := by
      have := hγl 0 h00
      rw [hp0] at this
      exact (((differentiable_f (cc ψp ψ ξ 0)).iterate (k * nm)).continuous.tendsto _).comp this
    have h2 : Tendsto (fun τ => Φ₀ (gg (Inv.pw h vs r 0 τ))) atTop (𝓝 (Φ₀ (gg vs))) := by
      have h3 := hpl 0 h00
      rw [hz0] at h3
      refine (R.model.hp.cont (gg vs) hggim.ge).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(gg_diff
          hgv).continuousAt.tendsto.comp h3, ?_⟩)
      filter_upwards [eventually_ge_atTop 0] with τ hτ
      have h4 := hpim 0 h00 τ hτ
      change 0 ≤ (gg (Inv.pw h vs r 0 τ)).im
      rw [gg_im]; positivity
    have h5 : (f (cc ψp ψ ξ 0))^[k * nm] p = Φ₀ (gg vs) := by
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [eventually_ge_atTop 0] with τ hτ
      simp only [γ, e0]
      exact R.model.conj _ (hpim 0 h00 τ hτ)
    rw [h5]
    intro h6
    have h7 := R.model.hp.inj (show 0 ≤ (gg vs).im from hggim.ge) (show 0 ≤ vs.im from him.ge) h6
    rw [gg, sub_eq_self, one_div] at h7
    exact inv_ne_zero hgv h7
  have hN : 0 < m * (k * nm) := Nat.mul_pos hm (Nat.mul_pos R.k_pos R.hnm)
  have hprep : 1 < ‖deriv (f (cc ψp ψ ξ 0))^[m * (k * nm)] p‖ := (hcyc p _ hN hpfix).resolve_right
      hpn
  have hcA : ContinuousWithinAt (cc ψp ψ ξ) (Ioo (-δ₁) δ₁) 0 :=
    (R.hc 0 (by constructor <;> norm_num)).mono fun s hs => Ioo_subset_Icc_self (hA1 s hs)
  have hγ0 : Tendsto (γ 0) atTop (𝓝 p) := by have := hγl 0 h00; rwa [hp0] at this
  have htail := tails h00 hcA hpfix hprep hγc hγF hγ0
  have hend : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Ioo (-δ₁) δ₁, |s| < δ → Ph0 Bp B ξ Φ₀ s (z s) ∈ ball p η :=
      fun η hη => by
    obtain ⟨δ, hδ, T, -, H⟩ := htail η hη
    refine ⟨δ, hδ, fun s hs h1 => ?_⟩
    obtain ⟨w, hw, -, hl, -⟩ := H s hs (by rwa [sub_zero])
    rwa [tendsto_nhds_unique (hγl s hs) hl]
  -- "The landing point is `x_s` for `s > 0`, hence also at `s = 0`"
  have hxU : ∀ᶠ s in (𝒰 : Filter ℝ), s ∈ Ioo (-δ₁) δ₁ ∧ x s = Ph0 Bp B ξ Φ₀ s (z s) := by
    filter_upwards [hv, hvs.eventually (closedBall_mem_nhds vs W.r_pos), h0U (Ioo_mem_nhds h00.1
        h00.2), h𝒰 self_mem_nhdsWithin] with s h1 h2 h3 h4
    refine ⟨h3, ?_⟩
    rw [← W.fix_unique h3 h2 (hz s h3).1 h1.1 (hzP s h3), Ph0, ite_eq_right (ne_of_gt h4), h1.2]
  have hx0c : ContinuousAt x 0 := hxc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hx0 : x 0 = p := by
    refine tendsto_nhds_unique (hx0c.tendsto.mono_left h0U) ?_
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, H⟩ := hend η hη
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, |s| < δ := by
      filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with s hs using abs_lt.2 hs
    filter_upwards [hxU, h0U h1] with s h2 h3
    rw [h2.2]; exact H s h2.1 h3
  -- "and for `s < 0` by simple continuation"
  obtain ⟨ρ, hρ, huniq⟩ := repel_unique hpfix hprep
  have hxall : ∃ δ > 0, δ ≤ δ₁ ∧ ∀ s ∈ Ioo (-δ) δ, x s = Ph0 Bp B ξ Φ₀ s (z s) := by
    obtain ⟨δ₂, hδ₂, H⟩ := hend ρ hρ
    have hcc0 : ContinuousAt (cc ψp ψ ξ) 0 := R.hc.continuousAt (Icc_mem_nhds (by norm_num)
        (by norm_num))
    obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousAt_iff.1 hcc0 ρ hρ
    obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuousAt_iff.1 hx0c ρ hρ
    refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        fun s hs => ?_⟩
    have hs' : |s| < min (min δ₁ δ₂) (min δ₃ δ₄) := abs_lt.2 hs
    simp only [lt_min_iff] at hs'
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hs'
    have hsA : s ∈ Ioo (-δ₁) δ₁ := abs_lt.1 a1
    have b1 := h3 (show dist s 0 < δ₃ by rwa [Real.dist_eq, sub_zero])
    have b2 := h4 (show dist s 0 < δ₄ by rwa [Real.dist_eq, sub_zero])
    rw [hx0] at b2
    rw [dist_eq_norm] at b1
    exact huniq _ b1 _ b2 _ (H s hsA a2) (hx s (Ioo_subset_Icc_self (hA1 s hsA))) (hγfix s hsA)
  obtain ⟨δ, hδ, hδδ, hxz⟩ := hxall
  have hsub : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-δ₁) δ₁ := fun s hs => ⟨by linarith [hs.1],
      by linarith [hs.2]⟩
  have hunif := W.pw_unif hz
  have hτ0 : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ t / (1 - t) := fun t ht => div_nonneg ht.1 (by linarith
      [ht.2])
  refine ⟨δ, fun s t => if t < 1 then Inv.pw h vs r s (t / (1 - t)) else z s, hδ, by linarith, ?_,
      fun s hs => ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩, ?_,
    fun s hs => ?_, ?_⟩
  · exact (close_up W.pw_cont hunif).mono (prod_mono hsub subset_rfl)
  · have h1 : ∀ w ∈ closedBall vs r, ‖w - vs‖ < ε := fun w hw => (mem_closedBall_iff_norm.1
      hw).trans_lt (by linarith)
    simp only
    split_ifs with h2
    · exact h1 _ (W.pw_mem (hsub s hs) (hτ0 t ⟨ht.1, h2⟩))
    · exact h1 _ (hz s (hsub s hs)).1
  · simp only [ite_eq_left ht.2]; exact hpim s (hsub s hs) _ (hτ0 t ht)
  · simp only [lt_irrefl, ite_false]; exact hzim s (hsub s hs)
  · simp only [lt_irrefl, ite_false]; exact hz0
  · simp only [lt_irrefl, ite_false]; exact (hxz s hs).symm
  · have h1 := close_up (A := Ioo (-δ) δ) (γ := γ) (y := x) (hγc.mono (prod_mono hsub subset_rfl))
      fun s₀ hs₀ η hη => by
      by_cases hs0 : s₀ = 0
      · subst hs0
        obtain ⟨δ', hδ', T, -, H⟩ := htail η hη
        refine ⟨δ', hδ', T, fun s hs h1 τ hτ => ?_⟩
        obtain ⟨w, -, -, -, h2⟩ := H s (hsub s hs) h1
        rw [hx0, ← dist_eq_norm]; exact h2 τ hτ
      · have h2 := R.joint_ne (hA2 s₀ (hsub s₀ hs₀)) hs0 (hzim s₀ (hsub s₀ hs₀)).ge
        obtain ⟨d, hd, h3⟩ := Metric.continuousWithinAt_iff.1 h2 η hη
        obtain ⟨δ', hδ', T, h4⟩ := hunif s₀ (hsub s₀ hs₀) d hd
        refine ⟨min δ' d, by positivity, max T 0, fun s hs h5 τ hτ => ?_⟩
        have h6 := h4 s (hsub s hs) (h5.trans_le (min_le_left _ _)) τ ((le_max_left _ _).trans hτ)
        have hτ0 : 0 ≤ τ := (le_max_right _ _).trans hτ
        have h7 := h3 (x := (s, Inv.pw h vs r s τ)) ⟨hA1 s (hsub s hs), show 0 ≤ (Inv.pw h vs r s
            τ).im from le_of_lt (hpim s (hsub s hs) τ hτ0)⟩ (by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]; exact ⟨h5.trans_le
              (min_le_right _ _), h6⟩)
        rw [hxz s₀ hs₀, ← dist_eq_norm]; exact h7
    refine h1.congr fun p hp => ?_
    simp only
    split_ifs with h2 <;> rfl

end Root
end

end MLC.Centers
end

section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal NNReal unitInterval

namespace MLC.Centers
open MLC.Delay MLC.FinOrb

/-! ## The landing point stays on the boundary of the basin

The paper takes this from [Jas26b, Lemma 5.1(c)]. Here it is proved from the holomorphic motion of
the external coordinate (`MotionExt`). -/

section
variable {Y : ℂ → ℂ → ℂ}

/-- a homeomorphism that commutes with the external coordinates maps the basin of `0` to the basin
of `0` -/
lemma homeo_front (hY : Ext Y) {h : ℂ ≃ₜ ℂ} {c c' : ℂ} (h0 : Gr c 0 = 0) (h0' : Gr c' 0 = 0)
    (hext : ∀ v : ℂ, 1 < ‖v‖ → h (Y v c) = Y v c') (hz : h 0 = 0)
    (hK0 : (0 : ℂ) ∈ intK c) : h '' frontier (basin c 0) = frontier (basin c' 0) := by
  have hlog : ∀ v : ℂ, 1 < ‖v‖ → Gr c 0 < Real.log ‖v‖ ∧ Gr c' 0 < Real.log ‖v‖ := fun v hv => by
    rw [h0, h0']; exact ⟨Real.log_pos hv, Real.log_pos hv⟩
  have hK : h '' {z | Gr c z = 0} = {z | Gr c' z = 0} := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_contra hne
      have h1 : 0 < Gr c' (h z) := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
      obtain ⟨v, hv, h2⟩ := hY.surj c' (h z) (by rwa [h0'])
      rw [← hext v hv] at h2
      have h3 := h.injective h2
      have h4 := hY.gr v c hv (hlog v hv).1
      rw [h3, show Gr c z = 0 from hz] at h4
      linarith [Real.log_pos hv]
    · intro hz
      obtain ⟨z', rfl⟩ := h.surjective z
      refine mem_image_of_mem _ ?_
      by_contra hne
      have h1 : 0 < Gr c z' := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
      obtain ⟨v, hv, h2⟩ := hY.surj c z' (by rwa [h0])
      have h4 := hY.gr v c' hv (hlog v hv).2
      rw [← hext v hv, h2, show Gr c' (h z') = 0 from hz] at h4
      linarith [Real.log_pos hv]
  have hI : h '' intK c = intK c' := by unfold intK; rw [h.image_interior, hK]
  have hB : h '' basin c 0 = basin c' 0 := by
    have h1 := h.image_connectedComponentIn hK0
    rw [hI, hz] at h1; exact h1
  rw [h.image_frontier, hB]

lemma homeo_lands {h : ℂ ≃ₜ ℂ} {c c' : ℂ} (hext : ∀ v : ℂ, 1 < ‖v‖ → h (Y v c) = Y v c') {ϑ : ℝ}
    {x : ℂ} (hx : Lands Y c ϑ x) : Lands Y c' ϑ (h x) :=
  ((h.continuous.tendsto x).comp hx).congr fun d => hext _ (one_lt_wd ϑ d)

/-- the ray of angle `ϑ` lands on the boundary of the basin of `0` -/
def LandsBd (Y : ℂ → ℂ → ℂ) (ϑ : ℝ) (c : ℂ) : Prop := ∃ x, Lands Y c ϑ x ∧ x ∈ frontier (basin c 0)

/-- this property does not change in a hyperbolic component -/
theorem lands_bd (hM : MotionExt) (hY : Ext Y) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hG : ∀ μ ∈ ball (0 : ℂ) 1, Gr (ψ μ) 0 = 0)
    (hK : ∀ μ ∈ ball (0 : ℂ) 1, (0 : ℂ) ∈ intK (ψ μ)) (ϑ : ℝ) {μ₁ μ₂ : ℂ} (h1 : μ₁ ∈ ball (0 : ℂ)
        1) (h2 : μ₂ ∈ ball (0 : ℂ) 1) :
    LandsBd Y ϑ (ψ μ₁) ↔ LandsBd Y ϑ (ψ μ₂) := by
  have loc : ∀ μ₁ ∈ ball (0 : ℂ) 1, ∀ μ₂ ∈ ball μ₁ (1 - ‖μ₁‖), LandsBd Y ϑ (ψ μ₁)
      ↔ LandsBd Y ϑ (ψ μ₂) := fun μ₁ h1 μ₂ h2 => by
    have hr : 0 < 1 - ‖μ₁‖ := by rw [mem_ball_zero_iff] at h1; linarith
    have hsub : ball μ₁ (1 - ‖μ₁‖) ⊆ ball (0 : ℂ) 1 := ball_subset_ball' (by
        rw [dist_zero_right]; linarith)
    have hlog : ∀ μ ∈ ball μ₁ (1 - ‖μ₁‖), ∀ v : ℂ, 1 < ‖v‖ → Gr (ψ μ) 0 < Real.log ‖v‖ :=
        fun μ hμ v hv => by
      rw [hG μ (hsub hμ)]; exact Real.log_pos hv
    have : Nonempty (Unit ⊕ {v : ℂ // 1 < ‖v‖}) := ⟨Sum.inl ()⟩
    obtain ⟨H, hH, -⟩ := motion_idx hM (J := Unit ⊕ {v : ℂ // 1 < ‖v‖}) (fun o μ => Sum.elim (fun
        _ => (0 : ℂ)) (fun v => Y v (ψ μ)) o) hr
      (by
        rintro (i | v)
        · exact differentiableOn_const _
        · intro μ hμ
          have h2 : DifferentiableAt ℂ ψ μ := hψ.differentiableAt (isOpen_ball.mem_nhds (hsub hμ))
          exact ((hY.diff v (ψ μ) v.property (hlog μ hμ v v.property)).comp μ
              h2).differentiableWithinAt)
      (by
        have key : ∀ μ ∈ ball μ₁ (1 - ‖μ₁‖), ∀ v : {v : ℂ // 1 < ‖v‖}, (0 : ℂ) ≠ Y v (ψ μ) :=
            fun μ hμ v h => by
          have h3 := hY.gr v (ψ μ) v.property (hlog μ hμ v v.property)
          rw [← h, hG μ (hsub hμ)] at h3
          linarith [Real.log_pos v.property]
        rintro μ hμ (i | v) (j | v') h
        · rfl
        · exact absurd h (key μ hμ v')
        · exact absurd h.symm (key μ hμ v)
        · rw [Subtype.ext (hY.inj v v' (ψ μ) v.property (hlog μ hμ v v.property) v'.property
              (hlog μ hμ v' v'.property) h)])
    have hz : H μ₂ 0 = 0 := hH (Sum.inl ()) μ₂ h2
    have hext : ∀ v : ℂ, 1 < ‖v‖ → H μ₂ (Y v (ψ μ₁)) = Y v (ψ μ₂) := fun v hv => hH (Sum.inr ⟨v,
        hv⟩) μ₂ h2
    have hfr := homeo_front hY (hG μ₁ h1) (hG μ₂ (hsub h2)) hext hz (hK μ₁ h1)
    constructor
    · rintro ⟨x, a1, a2⟩
      exact ⟨H μ₂ x, homeo_lands hext a1, by rw [← hfr]; exact mem_image_of_mem _ a2⟩
    · rintro ⟨x, a1, a2⟩
      rw [← hfr] at a2
      obtain ⟨y, hy, rfl⟩ := a2
      refine ⟨y, ?_, hy⟩
      have := homeo_lands (h := (H μ₂).symm) (c := ψ μ₂) (c' := ψ μ₁) (fun v hv => by rw
          [Homeomorph.symm_apply_eq, hext v hv]) a1
      rwa [Homeomorph.symm_apply_apply] at this
  -- the ball is connected
  have hS : IsOpen {μ ∈ ball (0 : ℂ) 1 | LandsBd Y ϑ (ψ μ) ↔ LandsBd Y ϑ (ψ μ₁)} :=
      isOpen_iff_mem_nhds.2 fun μ hμ => by
    have hr : 0 < 1 - ‖μ‖ := by have := mem_ball_zero_iff.1 hμ.1; linarith
    filter_upwards [ball_mem_nhds μ hr, isOpen_ball.mem_nhds hμ.1] with ν h3 h4 using ⟨h4,
        (loc μ hμ.1 ν h3).symm.trans hμ.2⟩
  have hS' : IsOpen {μ ∈ ball (0 : ℂ) 1 | ¬ (LandsBd Y ϑ (ψ μ) ↔ LandsBd Y ϑ (ψ μ₁))} :=
      isOpen_iff_mem_nhds.2 fun μ hμ => by
    have hr : 0 < 1 - ‖μ‖ := by have := mem_ball_zero_iff.1 hμ.1; linarith
    filter_upwards [ball_mem_nhds μ hr, isOpen_ball.mem_nhds hμ.1] with ν h3 h4 using ⟨h4,
        fun h5 => hμ.2 ((loc μ hμ.1 ν h3).trans h5)⟩
  by_contra hcon
  obtain ⟨μ, -, h3, h4⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ hS hS' (fun μ hμ => by
    by_cases h : LandsBd Y ϑ (ψ μ) ↔ LandsBd Y ϑ (ψ μ₁)
    · exact Or.inl ⟨hμ, h⟩
    · exact Or.inr ⟨hμ, h⟩) ⟨μ₁, h1, h1, Iff.rfl⟩ ⟨μ₂, h2, h2, fun h => hcon h.symm⟩
  exact h4.2 h3.2

/-- the critical point is interior to the filled Julia set, in the whole component -/
lemma comp_intK (hco : CenterCoord) {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ} (hcomp : Comp κ ψ n) {a : ℂ → ℂ}
    {B : ℂ → ℕ → ℂ → ℂ} (hB : Charts ψ n a B) :
    ∀ μ ∈ ball (0 : ℂ) 1, (0 : ℂ) ∈ intK (ψ μ) := fun μ hμ => by
  have hn := hcomp.n_pos
  rcases eq_or_ne μ 0 with rfl | hne
  · obtain ⟨B₁, hB₁⟩ := hco _ _ (center_cycle hcomp)
    have h2 : B₁ 0 0 ∈ basin (ψ 0) 0 := by
      rw [← hB₁.img 0 hn]
      exact mem_image_of_mem _ (mem_ball_self one_pos)
    rw [hB₁.zero 0 hn] at h2
    exact connectedComponentIn_subset _ _ h2
  · have hμ1 := mem_ball_zero_iff.1 hμ
    obtain ⟨q, hq0, hq1, hq⟩ := exists_q (norm_pos_iff.2 hne) hμ1
    exact zero_intK hB hn (norm_pos_iff.2 hne) hμ1 hq0 hq1 hq
end

/-! ## Section 10.2: `L103` from the dynamics at the root -/

/-- **The dynamics at the root of a satellite component of the chain**: the cycles and rays
(`RootRays`; ACCEPTED, and NEW for the rays on the parabolic cycle)
and the parabolic model (`RootModel`; NEW: first half of [Jas26b, Lemma 10.2(b)]).
PROVED where used (`RootMap.rootFacts`); the labels give the origin. -/
def RootFacts (κ C₁ : ℝ) : Prop := ∀ (Y : ℂ → ℂ → ℂ), Ext Y → ∀ (p : ℕ) (ψp ψ : ℂ → ℂ) (nm k : ℕ),
    Chain κ C₁ p ψp nm → Sat κ C₁ ψp ψ nm k → k ≤ p →
  RootRays Y (ψ 1) (k * nm) ∧ ∃ Φ₀, RootModel (ψ 1) (k * nm) Φ₀

/-- **[Jas26b, Section 10.2, Lemma 10.2(b) and Lemma 10.3]** -/
theorem L103_of (hM : MotionExt) (hco : CenterCoord) (hRL : RaysLand) {κ C₁ εF : ℝ} (hκ : 0 < κ)
    (hε0 : 0 < εF) (h41 : L41 κ εF) (hRF : RootFacts κ C₁) :
    L103 κ C₁ := by
  intro Y hY p ψp ψ nm k hch S hkp ξ hξ h11 ap Bp a B hBp hB B₁ hB₁ φ ϑ hpair
  obtain ⟨hRR, Φ₀, hRM⟩ := hRF Y hY p ψp ψ nm k hch S hkp
  have hk := S.two_le
  have hnm : 0 < nm := S.lt.1
  have hn : 0 < k * nm := Nat.mul_pos (by omega) hnm
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have hc := cc_cont hκ S.par S.comp hξ1 h11
  have hc0 : cc ψp ψ ξ 0 = ψ 1 := by rw [cc_pos h11 le_rfl, rs_zero, ofReal_one]
  have hc1 : cc ψp ψ ξ 1 = ψ 0 := by rw [cc_pos h11 zero_le_one, show rs 1 = 0 by simp [rs],
      ofReal_zero]
  have hG0 : Gr (ψ 0) 0 = 0 := G_zero' hε0 h41 S.comp (by simp)
  -- the angle `ϑ` is periodic and not fixed by `2^n`
  obtain ⟨l, hl, e, he⟩ := hpair.per
  have hu := norm_uc φ
  have hret := fun j => center_ret hB₁ hn hu.le j
  have hx1 : (f (ψ 0))^[l * (k * nm)] (B₁ 0 (uc φ)) = B₁ 0 (uc φ) := by
    rw [hret, uc_pow]; congr 1; push_cast
    rw [show (2 : ℝ) ^ l * φ = φ + e by linarith, uc_add_int]
  have hpow : ∀ e : ℕ, uc φ ^ e ∈ closedBall (0 : ℂ) 1 := fun e => by rw [mem_closedBall_zero_iff,
      norm_pow, hu, one_pow]
  have hx1n : (f (ψ 0))^[k * nm] (B₁ 0 (uc φ)) ≠ B₁ 0 (uc φ) := fun h => by
    have h1 := hret 1
    rw [one_mul, h, pow_one] at h1
    have h2 := (hB₁.chart 0 hn).inj (by simpa using hpow 1) (hpow 2) h1
    have h3 : uc φ ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
    have h4 : uc φ = 1 := by
      have : uc φ * (uc φ - 1) = 0 := by linear_combination -h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h3)
    obtain ⟨m, hm⟩ := uc_eq (a := φ) (b := 0) (by rw [h4, uc]; simp)
    exact hpair.ne m (by linarith)
  -- the landing point at the center is a boundary point, so it is not on the superattracting cycle,
  -- and it repels
  have hfr : B₁ 0 (uc φ) ∈ frontier (basin (ψ 0) 0) := by
    have h4 : B₁ 0 (uc φ) ∈ closure (basin (ψ 0) 0) := by
      rw [← hB₁.img 0 hn]
      have h5 : uc φ ∈ closure (ball (0 : ℂ) 1) :=
        by rw [closure_ball _ one_ne_zero]; simpa using hpow 1
      exact (((hB₁.chart 0 hn).cont (uc φ) (by simpa using hpow 1)).mono
          ball_subset_closedBall).mem_closure_image h5
    refine ⟨h4, ?_⟩
    rw [(isOpen_basin _ _).interior_eq, ← hB₁.img 0 hn]
    rintro ⟨b, hb, h5⟩
    have := (hB₁.chart 0 hn).inj (ball_subset_closedBall hb) (by simpa using hpow 1) h5
    rw [this, mem_ball_zero_iff, hu] at hb; exact lt_irrefl _ hb
  have hcy := center_cycle S.comp
  have hrep : 1 < ‖deriv (f (ψ 0))^[l * (k * nm)] (B₁ 0 (uc φ))‖ := AMap.repelling (c := ψ 0)
      (w := 0) (n := k * nm) hn (Nat.mul_pos hl hn) hcy.fix
    (by change ‖deriv (f (ψ 0))^[k * nm] 0‖ < 1; rw [hcy.mult, norm_zero]; exact one_pos)
        hx1 fun i hi => bdry_notMem hfr (by
      rw [← hi]; exact iter_intK (comp_intK hco S.comp hB 0 (mem_ball_self one_pos)) i)
  obtain ⟨m, hm, hϑ⟩ := (hRL Y hY (ψ 0) hG0 ϑ).2 _ _ (Nat.mul_pos hl hn) hx1 (Or.inl hrep)
      hpair.land
  have hϑn : ¬ ∃ a : ℤ, 2 ^ (k * nm) * ϑ - ϑ = a := fun h => hx1n (lands_fix hY hG0 h hpair.land)
  have h1 : ∀ x, Lands Y (cc ψp ψ ξ 1) ϑ x → (f (cc ψp ψ ξ 1))^[k * nm] x ≠ x := fun x hx => by
    rw [hc1] at hx ⊢; rw [tendsto_nhds_unique hx hpair.land]; exact hx1n
  obtain ⟨x, hland, hxc, hcont, hper⟩ := rays_follow hκ hε0 h41 S.par S.comp hξ1 h11 hRL hY hRR hm
      hϑ hϑn h1
  have hxm : ∀ s ∈ Icc (-1 : ℝ) 1, (f (cc ψp ψ ξ s))^[m * (k * nm)] (x s) = x s := fun s hs => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed (hper s hs).1 _
  have R : Root ψp ψ nm k ξ Bp B Φ₀ := ⟨hk, hξ, hnm, ⟨ap, hBp⟩, ⟨a, hB⟩, hc, by rw [hc0]; exact hRM⟩
  -- the boundary for `s > 0`
  have hdiff : ∀ {ψ : ℂ → ℂ} {n : ℕ}, Comp κ ψ n → DifferentiableOn ℂ ψ (ball 0 1) :=
      fun hcomp μ hμ =>
    (hcomp.analytic (by
      rw [mem_ball_zero_iff] at hμ
      linarith)).differentiableAt.differentiableWithinAt
  have hGb : ∀ {ψ : ℂ → ℂ} {n : ℕ}, Comp κ ψ n → ∀ μ ∈ ball (0 : ℂ) 1, Gr (ψ μ) 0 = 0 :=
      fun hcomp μ hμ =>
    G_zero' hε0 h41 hcomp (mem_ball_zero_iff.1 hμ).le
  have hrsb : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → s ≠ 0 → ‖((rs s : ℝ) : ℂ)‖ < 1 := fun s hs h0 => by
    rw [norm_real, Real.norm_of_nonneg (rs_mem' hs).1]; exact rs_lt' h0
  have hbpos : ∀ s : ℝ, 0 < s → s ≤ 1 → x s ∈ frontier (basin (cc ψp ψ ξ s) 0) := fun s h0 h2 => by
    have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, h2⟩
    have h3 : LandsBd Y ϑ (ψ 0) := ⟨B₁ 0 (uc φ), hpair.land, hfr⟩
    obtain ⟨y, h4, h5⟩ := (lands_bd hM hY (hdiff S.comp) (hGb S.comp) (comp_intK hco S.comp hB)
        ϑ (mem_ball_self one_pos)
      (mem_ball_zero_iff.2 (hrsb s hs h0.ne'))).1 h3
    have h6 := hland s hs
    rw [cc_pos h11 h0.le] at h6 ⊢
    rwa [tendsto_nhds_unique h6 h4]
  -- the coordinates `v(x_s)` and `v_*`
  have hv : ∀ s : ℝ, ∃ v : ℂ, 0 < s → s < 1 → v.im = 0 ∧ (∀ i, (Gs ξ k s)^[i] v ≠ 0)
      ∧ (Gs ξ k s)^[m] v = v ∧ Phs Bp B ξ s v = x s := fun s => by
    by_cases hs : 0 < s ∧ s < 1
    · have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
      have a1 := hbpos s hs.1 hs.2.le
      have a2 := hxm s hs'
      have a3 := (hper s hs').2.2
      rw [cc_pos h11 hs.1.le] at a1 a2 a3
      obtain ⟨v, hv⟩ := coord_pos (ξ := ξ) (Bp := Bp) hB hn hs.1 hs.2 hm a1 a2 a3
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose v hv using hv
  set 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ)) with h𝒰d
  have h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hvU : ∀ᶠ s in (𝒰 : Filter ℝ), (v s).im = 0 ∧ (∀ i, (Gs ξ k s)^[i] (v s) ≠ 0)
      ∧ (Gs ξ k s)^[m] (v s) = v s ∧ Phs Bp B ξ s (v s) = x s := by
    filter_upwards [h𝒰 (Ioo_mem_nhdsGT one_pos)] with s hs using hv s hs.1 hs.2
  obtain ⟨vs, him, hvs, hv0, hvfix⟩ := exists_vstar hk hξ hm 𝒰 h𝒰 (v := v)
      (by filter_upwards [hvU] with s hs using ⟨hs.1, hs.2.1, hs.2.2.1⟩)
  have hloc := fun (ε : ℝ) (hε : 0 < ε) => R.local_paths (by rw [hc0]; exact hRR.cycles)
      hm hxc hxm 𝒰 h𝒰 (v := v)
    (by filter_upwards [hvU] with s hs using hs.2.2) hvs him hv0 hvfix hε
  have hvsr : ((vs.re : ℝ) : ℂ) = vs := ofReal_re_eq him
  -- the boundary for small `|s|`, and then for all `s < 0`
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ s : ℝ, |s| < δ → x s ∈ frontier (basin (cc ψp ψ ξ s) 0) := by
    obtain ⟨δ, ϖ, h2, h3, -, h4, -, h5, -⟩ := hloc 1 one_pos
    refine ⟨δ, h2, fun s hs => ?_⟩
    rw [← h5 s (abs_lt.1 hs)]
    exact R.front (hs.trans h3) (h4 s (abs_lt.1 hs)).2.2
  have hbneg : ∀ s : ℝ, -1 ≤ s → s < 0 → x s ∈ frontier (basin (cc ψp ψ ξ s) 0) := fun s h2 h0 => by
    have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨h2, by linarith⟩
    have hmin : 0 < min (δ / 2) 1 := by positivity
    set s' : ℝ := -(min (δ / 2) 1) with hs'
    have a0 : s' < 0 := by linarith
    have a1 : s' ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [min_le_right (δ / 2) 1], by linarith⟩
    have a2 := hsmall s' (by rw [abs_of_neg a0]; linarith [min_le_left (δ / 2) 1])
    have hcs : ∀ s : ℝ, s < 0 → cc ψp ψ ξ s = ψp (rs s * ξ) := fun s h => by rw [cc,
        ite_eq_left h.le]
    have hbl : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → s < 0 → (rs s * ξ : ℂ) ∈ ball (0 : ℂ) 1 :=
        fun s h h' => by
      rw [mem_ball_zero_iff, norm_mul, hξ1, mul_one]; exact hrsb s h h'.ne
    have a3 := hland s' a1
    rw [hcs s' a0] at a2 a3
    obtain ⟨y, h4, h5⟩ := (lands_bd hM hY (hdiff S.par) (hGb S.par) (comp_intK hco S.par hBp)
        ϑ (hbl s' a1 a0) (hbl s hs h0)).1 ⟨_, a3, a2⟩
    have h6 := hland s hs
    rw [hcs s h0] at h6 ⊢
    rwa [tendsto_nhds_unique h6 h4]
  refine ⟨x, Φ₀, vs.re, hland, hcont, fun s hs => ⟨(hper s hs).2.2, m, hm, hxm s hs⟩,
      fun s hs => ?_, R.model.hp.diff,
    R.model.hp.inj.mono fun v hv => show 0 ≤ v.im from le_of_lt hv, R.model.hp.img, R.model.base,
        R.model.conj, R.lim, R.model.phases, fun ε hε => ?_⟩
  · rcases lt_trichotomy s 0 with h | h | h
    · exact hbneg s hs.1 h
    · exact hsmall s (by rw [h, abs_zero]; exact hδ)
    · exact hbpos s h hs.2
  · obtain ⟨δ, ϖ, h2, h3, h4, h5, h6, h7, h8⟩ := hloc ε hε
    rw [hvsr]
    refine ⟨δ, ϖ, h2, h4, h5, h6, fun s hs h0 => ?_, h8⟩
    have := h7 s hs
    rwa [Ph0, ite_eq_right h0] at this

end MLC.Centers
end
