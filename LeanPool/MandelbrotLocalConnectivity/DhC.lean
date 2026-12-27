/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhB
public import LeanPool.MandelbrotLocalConnectivity.TnEH
public import LeanPool.MandelbrotLocalConnectivity.TnEF

/-! # Two close quadratic-like maps of one class, III: the dilatation

Paper proof: `notes-review/DH4-proof.md`, Lemma D.
* `bel_pull`: a conjugacy of holomorphic maps has at a point the dilatation that it has at the
  image point;
* `core_dil`: so the conjugacy `φ` of `core` has no larger dilatation than the tubing `h₀`;
* `tubing`: two pairs near a fixed pair, at distance `d`, have a tubing with dilatation `≤ C d`;
* `close`: **two pairs of one class near a fixed pair, at distance `d`, are conjugate by a
  quasiconformal homeomorphism with coefficient `≤ C d`**, conformal almost everywhere on the
  filled Julia set, with prescribed values near the boundary of the source.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Dh
open MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit NoWanderingDomains

/-- the dilatation at a point -/
def Bel (φ : ℂ → ℂ) (k : ℝ) (z : ℂ) : Prop := ‖dzbar φ z‖ ≤ k * ‖dz φ z‖

lemma hol_wir {G : ℂ → ℂ} {G' z : ℂ} (h : HasDerivAt G G' z) : HasFDerivAt G (wir G' 0) z :=
  by
  have h1 := h.hasFDerivAt.restrictScalars ℝ
  have h2 : wir G' 0 = (ContinuousLinearMap.toSpanSingleton ℂ G').restrictScalars ℝ :=
    ContinuousLinearMap.ext fun v => by rw [wir_apply]; simp [mul_comm]
  rw [h2]; exact h1

/-- **the dilatation of a conjugacy is invariant** -/
lemma bel_pull {φ g G : ℂ → ℂ} {k : ℝ} {z g' G' : ℂ} (hg : HasDerivAt g g' z)
    (hG : HasDerivAt G G' (φ z)) (hG0 : G' ≠ 0) (h1 : DifferentiableAt ℝ φ z)
    (h2 : DifferentiableAt ℝ φ (g z)) (he : (fun u => φ (g u)) =ᶠ[𝓝 z] fun u => G (φ u))
    (hb : Bel φ k (g z)) : Bel φ k z :=
  by
  have a1 : HasFDerivAt φ (wir (dz φ z) (dzbar φ z)) z := by rw [wir_dz]; exact h1.hasFDerivAt
  have a2 : HasFDerivAt φ (wir (dz φ (g z)) (dzbar φ (g z))) (g z) := by
    rw [wir_dz]
    exact h2.hasFDerivAt
  have b1 : HasFDerivAt (fun u => G (φ u)) (wir (G' * dz φ z) (G' * dzbar φ z)) z :=
    by
    have h3 :
      wir (G' * dz φ z) (G' * dzbar φ z) = (wir G' 0).comp (wir (dz φ z) (dzbar φ z)) :=
      ContinuousLinearMap.ext fun v => by
        rw [ContinuousLinearMap.comp_apply, wir_apply, wir_apply, wir_apply]; ring
    rw [h3]; exact (hol_wir hG).comp z a1
  have b2 :
    HasFDerivAt (fun u => φ (g u)) (wir (dz φ (g z) * g') (dzbar φ (g z) * conj g')) z :=
    by
    have h3 :
      wir (dz φ (g z) * g') (dzbar φ (g z) * conj g') =
        (wir (dz φ (g z)) (dzbar φ (g z))).comp (wir g' 0) :=
      ContinuousLinearMap.ext fun v => by
        rw [ContinuousLinearMap.comp_apply, wir_apply, wir_apply, wir_apply, zero_mul,
          add_zero, map_mul];
        ring
    rw [h3]; exact a2.comp z (hol_wir hg)
  obtain ⟨c1, c2⟩ := dz_of b1
  obtain ⟨d1, d2⟩ := dz_of (b2.congr_of_eventuallyEq he.symm)
  have e1 := congrArg norm (c1.symm.trans d1)
  have e2 := congrArg norm (c2.symm.trans d2)
  rw [norm_mul, norm_mul] at e1 e2
  rw [norm_conj] at e2
  have hp := norm_pos_iff.2 hG0
  refine le_of_mul_le_mul_left ?_ hp
  rw [e2]
  calc
    ‖dzbar φ (g z)‖ * ‖g'‖ ≤ k * ‖dz φ (g z)‖ * ‖g'‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = k * (‖dz φ (g z)‖ * ‖g'‖) := by ring
    _ = ‖G'‖ * (k * ‖dz φ z‖) := by rw [← e1]; ring

/-- the two maps of a conjugacy of pairs, as functions -/
lemma qm_deriv {p : ℂ → ℂ} {R ρ s : ℝ} {L : ℂ ≃ₜ ℂ} (P : Pair p R ρ) (hsR : s < R)
    (hL : ∀ w : ℂ, ‖w‖ < s → L (p w) = w) {w : ℂ} (hw : ‖w‖ < s) :
    ∃ d, HasDerivAt (Qm L) d (p w) ∧ (w ≠ 0 → d ≠ 0) :=
  by
  have hsD : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hwR : w ∈ ball (0 : ℂ) R := hsD (mem_ball_zero_iff.2 hw)
  have h1 : HasDerivAt L (deriv p w)⁻¹ (p w) :=
    by
    refine
      HasDerivAt.of_local_left_inverse (f := p) L.continuous.continuousAt ?_
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball P.diff P.inj hwR) ?_
    · rw [hL w hw]; exact (P.diff.differentiableAt (isOpen_ball.mem_nhds hwR)).hasDerivAt
    · filter_upwards [(P.image_open isOpen_ball hsD).mem_nhds
          (mem_image_of_mem p (mem_ball_zero_iff.2 hw))] with u hu
      obtain ⟨v, hv, rfl⟩ := hu; rw [hL v (mem_ball_zero_iff.1 hv)]
  refine ⟨_, h1.pow 2, fun h0 => ?_⟩
  rw [hL w hw]
  have := Koebe.deriv_ne_zero_of_injOn isOpen_ball P.diff P.inj hwR
  simp [h0, this]

/-- **the conjugacy has no larger dilatation than the tubing** -/
theorem core_dil {p q : ℂ → ℂ} {R ρ ρ₁ s K k : ℝ} {φ h₀ L L' : ℂ ≃ₜ ℂ} (P : Pair p R ρ)
    (Q : Pair q R ρ) (hs0 : 0 < s) (hρs : ρ < s ^ 2) (hsR : s < R) (hk : 0 ≤ k)
    (hφ : IsQCGeometric φ K) (hM : Mod L (p '' ball 0 s) {z : ℂ | ρ₁ < ‖z‖})
    (hL : ∀ w : ℂ, ‖w‖ < s → L (p w) = w) (hL' : ∀ w : ℂ, ‖w‖ < s → L' (q w) = w)
    (hc : ∀ z, φ (Qm L z) = Qm L' (φ z)) (him : φ '' (p '' ball 0 s) = q '' ball 0 s)
    (ho : ∀ z, z ∉ p '' ball 0 s → φ z = h₀ z) (hd : ∀ᵐ z, Bel h₀ k z)
    (hK : ∀ᵐ z, z ∈ Kp p → DifferentiableAt ℂ φ z) : ∀ᵐ z, Bel φ k z :=
  by
  have hA : ∀ z, ‖L z‖ < s → z ∈ p '' ball 0 s := fun z hz =>
    ⟨L z, mem_ball_zero_iff.2 hz, L.injective (hL _ hz)⟩
  obtain ⟨KL, hKL⟩ := hM.qc
  have e1 : ∀ᵐ z, ‖L z‖ ≠ s :=
    by
    have h1 : ∀ᵐ w : ℂ, ‖w‖ ≠ s :=
      by
      have h2 : volume (sphere (0 : ℂ) s) = 0 :=
        Measure.addHaar_sphere_of_ne_zero _ _ hs0.ne'
      rw [ae_iff, show {w : ℂ | ¬‖w‖ ≠ s} = sphere 0 s by ext w; simp]; exact h2
    have h3 := ae_symm (D := L.symm) (P := fun w => ‖w‖ ≠ s) (symm_geometric hKL) h1
    simpa only [Homeomorph.symm_symm] using h3
  have e2 : ∀ᵐ z, φ z ≠ q 0 :=
    by
    have h1 : ∀ᵐ z : ℂ, z ≠ φ.symm (q 0) := by simp [ae_iff]
    exact h1.mono fun z hz h => hz (by rw [← h, φ.symm_apply_apply])
  have horb :=
    hM.ae_orbit (p := fun z => DifferentiableAt ℝ φ z ∧ Bel h₀ k z ∧ φ z ≠ q 0 ∧ ‖L z‖ ≠ s)
      (by
        filter_upwards [ae_det hφ, hd, e1, e2] with z a1 a2 a3 a4 using ⟨a1.1, a2, a4, a3⟩)
  have out : ∀ z, Bel h₀ k z → ‖L z‖ ≠ s → z ∉ p '' ball 0 s → Bel φ k z :=
    fun z b1 b2 hz =>
    by
    have h1 : s < ‖L z‖ := lt_of_le_of_ne (not_lt.1 fun h => hz (hA z h)) b2.symm
    have h2 : (φ : ℂ → ℂ) =ᶠ[𝓝 z] h₀ :=
      by
      filter_upwards [(isOpen_lt continuous_const L.continuous.norm).mem_nhds h1] with u hu
      refine ho u ?_
      rintro ⟨w, hw, rfl⟩
      have hu : s < ‖L (p w)‖ := hu
      rw [hL w (mem_ball_zero_iff.1 hw)] at hu;
      exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 hu.le)
    have h3 := h2.fderiv_eq (𝕜 := ℝ)
    rw [Bel, dzbar, dz, h3]; exact b1
  have key :
    ∀ (n : ℕ) z,
      (∀ m : ℕ,
          DifferentiableAt ℝ φ ((Qm L)^[m] z) ∧
            Bel h₀ k ((Qm L)^[m] z) ∧ φ ((Qm L)^[m] z) ≠ q 0 ∧ ‖L ((Qm L)^[m] z)‖ ≠ s) →
        (Qm L)^[n] z ∉ p '' ball 0 s → Bel φ k z :=
    fun n => by
    induction n with
    | zero => intro z hz h; exact out z (hz 0).2.1 (hz 0).2.2.2 h
    | succ n ih =>
      intro z hz h
      by_cases hzA : z ∈ p '' ball 0 s
      swap
      · exact out z (hz 0).2.1 (hz 0).2.2.2 hzA
      have h1 :=
        ih (Qm L z) (fun m => by simpa only [Function.iterate_succ_apply] using hz (m + 1))
          (by simpa only [Function.iterate_succ_apply] using h)
      obtain ⟨w', hw', e'⟩ : φ z ∈ q '' ball 0 s := by rw [← him]; exact mem_image_of_mem φ hzA
      obtain ⟨w, hw, rfl⟩ := hzA
      obtain ⟨g', g1, -⟩ := qm_deriv P hsR hL (mem_ball_zero_iff.1 hw)
      obtain ⟨G', G1, G2⟩ := qm_deriv Q hsR hL' (mem_ball_zero_iff.1 hw')
      have hw0 : w' ≠ 0 := fun h0 =>
        (hz 0).2.2.1 (by rw [Function.iterate_zero, id, ← e', h0])
      exact bel_pull g1 (e' ▸ G1) (G2 hw0) (hz 0).1 (hz 1).1 (Eventually.of_forall hc) h1
  filter_upwards [horb, hK] with z a1 a2
  by_cases h : ∀ n, (Qm L)^[n] z ∈ p '' ball 0 s
  · rw [Bel, dz_hol (a2 (by rw [kp_eq P hs0 hρs hsR hL]; exact h)), norm_zero]; positivity
  · push Not at h
    obtain ⟨n, hn⟩ := h
    exact key n z a1 hn

/-- **the tubing**: two pairs near a fixed pair at distance `d` -/
theorem tubing {p : ℂ → ℂ} {R ρ ρ₁ s : ℝ} (P : Pair p R ρ) (h1 : ρ < ρ₁) (h1' : ρ₁ < 1)
    (hs1 : 1 < s) (hsR : s < R) :
    ∃ d₀ > 0,
      ∀ q q' : ℂ → ℂ,
        DifferentiableOn ℂ q (ball 0 R) →
          DifferentiableOn ℂ q' (ball 0 R) →
            (∀ w ∈ ball (0 : ℂ) R, ‖q w - p w‖ ≤ d₀) →
              (∀ w ∈ ball (0 : ℂ) R, ‖q' w - p w‖ ≤ d₀) →
                ∀ d,
                  0 < d →
                    d < d₀ →
                      (∀ w ∈ ball (0 : ℂ) R, ‖q' w - q w‖ ≤ d) →
                        ∃ (h₀ : ℂ ≃ₜ ℂ) (b : BeltramiCoeff),
                          IsQCAnalytic h₀ b ∧
                            b.normInf ≤ d / d₀ ∧
                              (∀ w ∈ ball (0 : ℂ) s, h₀ (q w) = q' w) ∧
                                ∀ z : ℂ, ρ₁ ≤ ‖z‖ → h₀ z = z :=
  by
  obtain ⟨κ₀, hκ, hpert⟩ := P.pert hs1 hsR (ρ' := (ρ + ρ₁) / 2) (by linarith) (by linarith)
  refine ⟨κ₀ / 2, by positivity, fun q q' hq hq' b1 b2 d hd0 hd hb => ?_⟩
  set T : ℝ := κ₀ / 2 / d with hT
  have hT0 : 0 < T := by positivity
  have hTd : T * d = κ₀ / 2 := by rw [hT]; field_simp
  have hF :
    ∀ t ∈ ball (0 : ℂ) 1, Pair (fun w => q w + t * T * (q' w - q w)) s ((ρ + ρ₁) / 2) :=
    fun t ht =>
    by
    have h2 :=
      hpert (fun w => (q w - p w) + t * T * (q' w - q w))
        ((hq.sub P.diff).add ((hq'.sub hq).const_mul _)) fun w hw =>
        by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hT0.le]
        have h3 : ‖t‖ * T * ‖q' w - q w‖ ≤ 1 * T * d :=
          by
          have := (mem_ball_zero_iff.1 ht).le
          gcongr; exact hb w hw
        linarith [b1 w hw]
    convert h2 using 2 with w; ring
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq0 : Pair q s ((ρ + ρ₁) / 2) := by have := hF 0 h0b; simpa using this
  obtain ⟨j, -, hj⟩ := hq0.inv
  have hdT : ‖((1 / T : ℝ) : ℂ)‖ = d / (κ₀ / 2) := by
    rw [norm_real, Real.norm_of_nonneg (by positivity), hT, one_div_div]
  have htb : ((1 / T : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hdT, div_lt_one (by positivity)]; exact hd
  obtain ⟨h₀, ⟨b, hb1, hb2⟩, c1, c2⟩ :=
    mot_ext' (D := q '' ball 0 s) (F := fun t a => q (j a) + t * T * (q' (j a) - q (j a)))
      (ρ := ρ₁) (by rintro _ ⟨w, hw, rfl⟩; simp [hj w hw])
      (by rintro _ ⟨w, hw, rfl⟩; fun_prop)
      (by
        rintro t ht _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ e
        simp only [hj w hw, hj w' hw'] at e
        rw [(hF t ht).inj hw hw' e])
      (by
        rintro t ht _ ⟨w, hw, rfl⟩
        simp only [hj w hw]
        exact ((hF t ht).bd w hw).trans_lt (by linarith))
      htb
  refine ⟨h₀, b, hb2, hb1.trans_eq hdT, fun w hw => ?_, c2⟩
  rw [c1 _ (mem_image_of_mem q hw)]
  simp only [hj w hw]
  have h3 : ((1 / T : ℝ) : ℂ) * (T : ℂ) = 1 := by
    rw [← ofReal_mul, one_div_mul_cancel hT0.ne', ofReal_one]
  rw [h3, one_mul]; ring

/-- a quasiconformal homeomorphism with a bound of the dilatation almost everywhere -/
lemma of_bel {φ : ℂ ≃ₜ ℂ} {K k : ℝ} (hφ : IsQCGeometric φ K) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (h : ∀ᵐ z, Bel φ k z) : ∃ b : BeltramiCoeff, IsQCAnalytic φ b ∧ b.normInf ≤ k :=
  by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hφ.1 hφ
  obtain ⟨b', e, hb'⟩ :=
    exists_beltrami b.measurable hk0 hk1
      (by
        filter_upwards [h, hb.1.2, hb.2.2] with z a1 a2 a3
        rw [Bel, a3, norm_mul] at a1
        exact le_of_mul_le_mul_right a1 (norm_pos_iff.2 (dz_ne_zero a2)))
  exact ⟨b', ⟨hb.1, hb.2.1, by rw [e]; exact hb.2.2⟩, hb'⟩

lemma bel_of {φ : ℂ → ℂ} {b : BeltramiCoeff} {k : ℝ} (h : IsQCAnalytic φ b)
    (hk : b.normInf ≤ k) : ∀ᵐ z, Bel φ k z :=
  (ae_bd h).mono fun _ hz => hz.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

/--
**Two close pairs of one class** (Lemma D for pairs). `h` conjugates `q` to `q'` and has
coefficient `≤ C d`; `h ∘ q = q'` near the boundary of the source, `h = id` near the boundary of
the target and outside; `h` is conformal almost everywhere on the filled Julia set.
-/
theorem close {p : ℂ → ℂ} {R ρ ρ₁ s s₁ : ℝ} (P : Pair p R ρ) (h1 : ρ < ρ₁) (h1' : ρ₁ < 1)
    (hs0 : 0 < s₁) (hs1' : (1 + ρ₁) / 2 ≤ s₁ ^ 2) (hss : s₁ < s) (hs1 : 1 < s)
    (hsR : s < R) :
    ∃ d₀ > 0,
      ∀ (q q' : ℂ → ℂ) (y : ℂ),
        y ∈ M →
          DifferentiableOn ℂ q (ball 0 R) →
            DifferentiableOn ℂ q' (ball 0 R) →
              (∀ w ∈ ball (0 : ℂ) R, ‖q w - p w‖ ≤ d₀) →
                (∀ w ∈ ball (0 : ℂ) R, ‖q' w - p w‖ ≤ d₀) →
                  PCls q ρ₁ y →
                    PCls q' ρ₁ y →
                      ∀ d,
                        0 < d →
                          d < d₀ →
                            (∀ w ∈ ball (0 : ℂ) R, ‖q' w - q w‖ ≤ d) →
                              ∃ (h : ℂ ≃ₜ ℂ) (b : BeltramiCoeff),
                                IsQCAnalytic h b ∧
                                  b.normInf ≤ d / d₀ ∧
                                    (∀ z : ℂ, ρ₁ ≤ ‖z‖ → h z = z) ∧
                                      (∀ w : ℂ, s₁ ≤ ‖w‖ → ‖w‖ < s → h (q w) = q' w) ∧
                                        (∀ w : ℂ,
                                            ‖w‖ < s →
                                              ∃ w' : ℂ,
                                                ‖w'‖ < s ∧
                                                  h (q w) = q' w' ∧ w' ^ 2 = h (w ^ 2)) ∧
                                          ∀ᵐ z, z ∈ Kp q → DifferentiableAt ℂ h z :=
  by
  have hs2 : ρ₁ < s₁ ^ 2 := by linarith
  set R' := (s + R) / 2 with hR'
  set ρ' := (ρ + ρ₁) / 2 with hρ'
  obtain ⟨κ₀, hκ, hpert⟩ :=
    P.pert (R' := R') (ρ' := ρ') (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨d₁, hd₁, htub⟩ := tubing P h1 h1' hs1 hsR
  refine ⟨min κ₀ d₁, lt_min hκ hd₁, fun q q' y hy hq hq' b1 b2 c1 c2 d hd0 hd hb => ?_⟩
  have pp :
    ∀ q : ℂ → ℂ,
      DifferentiableOn ℂ q (ball 0 R) →
        (∀ w ∈ ball (0 : ℂ) R, ‖q w - p w‖ ≤ min κ₀ d₁) → Pair q R' ρ' :=
    fun q hq b =>
    by
    have :=
      hpert (fun w => q w - p w) (hq.sub P.diff) fun w hw =>
        (b w hw).trans (min_le_left _ _)
    simpa using this
  have Q := pp q hq b1; have Q' := pp q' hq' b2
  have cc : ∀ {q : ℂ → ℂ}, PCls q ρ₁ y → PCls q ρ' y := fun ⟨K, h, C, l⟩ =>
    ⟨K, h, C.mono (by linarith), l⟩
  obtain ⟨h₀, b, hb1, hb2, a1, a2⟩ :=
    htub q q' hq hq' (fun w hw => (b1 w hw).trans (min_le_right _ _))
      (fun w hw => (b2 w hw).trans (min_le_right _ _)) d hd0
      (hd.trans_le (min_le_right _ _)) hb
  have hdd : d / d₁ ≤ d / min κ₀ d₁ :=
    div_le_div_of_nonneg_left hd0.le (lt_min hκ hd₁) (min_le_right _ _)
  have hd1 : d / min κ₀ d₁ < 1 := (div_lt_one (lt_min hκ hd₁)).2 hd
  obtain ⟨φ, L, L', K, k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
    core Q Q' hy (cc c1) (cc c2) (ρ₁ := ρ₁) (by linarith) hs0 hs2 (by linarith)
      (by linarith) (geometric hb1) (fun w hw => a1 w (mem_ball_zero_iff.2 (hw.trans hss)))
      a2
  have hdil :=
    core_dil Q Q' hs0 (by linarith) (by linarith) (by positivity) k1 k2 k3 k4 k5 k6 k7
      (bel_of hb1 (hb2.trans hdd)) k8
  obtain ⟨b', hb', hbn⟩ := of_bel k1 (by positivity) hd1 hdil
  have hsR' : ball (0 : ℂ) s ⊆ ball 0 R' := ball_subset_ball (by linarith)
  have hid : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → φ z = z := fun z hz =>
    by
    rw [k7 z, a2 z hz]
    rintro ⟨w, hw, rfl⟩
    linarith [Q.bd w (hsR' (ball_subset_ball hss.le hw))]
  have hbd : ∀ w : ℂ, s₁ ≤ ‖w‖ → ‖w‖ < s → φ (q w) = q' w := fun w hw hw' =>
    by
    rw [k7, a1 w (mem_ball_zero_iff.2 hw')]
    rintro ⟨v, hv, e⟩
    rw [Q.inj (hsR' (ball_subset_ball hss.le hv)) (hsR' (mem_ball_zero_iff.2 hw')) e] at hv
    exact absurd (mem_ball_zero_iff.1 hv) (not_lt.2 hw)
  refine ⟨φ, b', hb', hbn, hid, hbd, fun w hw => ?_, k8⟩
  by_cases hw1 : ‖w‖ < s₁
  · have h2 : φ (q w) ∈ q' '' ball 0 s₁ := by rw [← k6]; exact mem_image_of_mem φ (mem_image_of_mem
    q (mem_ball_zero_iff.2 hw1))
    obtain ⟨w', hw', e⟩ := h2
    have hw'' := mem_ball_zero_iff.1 hw'
    refine ⟨w', hw''.trans hss, e.symm, ?_⟩
    have h3 := k5 (q w)
    rw [← e, Qm, Qm, k3 w hw1, k4 w' hw''] at h3
    exact h3.symm
  · rw [not_lt] at hw1
    refine ⟨w, hw, hbd w hw1 hw, (hid _ ?_).symm⟩
    rw [norm_pow]; nlinarith

end MLC.Dh
