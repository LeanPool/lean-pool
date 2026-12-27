/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnED

/-! # Continuity of the straightening, VIII: weak limits

Paper proof: `notes-review/TunCont-proof.md`, Lemma 6.3. `weak`: let `h n → h'` be
`K`-quasiconformal, `h n` conformal almost everywhere on `T n`, and `H n` homeomorphisms with
dilatation tending to `1`, the identity outside the unit disk, `H n (S) ⊆ T n`. Then `h'` is
conformal almost everywhere on `S`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit MLC.FinOrb NoWanderingDomains

lemma ae_bd {D : ℂ → ℂ} {b : BeltramiCoeff} (hb : IsQCAnalytic D b) :
    ∀ᵐ z, ‖dzbar D z‖ ≤ b.normInf * ‖dz D z‖ :=
  by
  have h1 : eLpNormEssSup b.μ volume ≠ ⊤ := (b.bound.trans ENNReal.one_lt_top).ne
  filter_upwards [eNorm_ae_le_eLpNormEssSup b.μ volume, hb.2.2] with z hz h2
  rw [h2, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [BeltramiCoeff.normInf, ← toReal_eNorm]
  exact ENNReal.toReal_mono h1 hz

/--
**the weak limit**: if the coefficients of `u n` tend to `0` on `S`, the coefficient of the limit
is `0` on `S`
-/
theorem weak0 {S : Set ℂ} {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {K : ℝ} {κ : ℕ → ℝ} (hS : IsCompact S)
    (hu : ∀ n, IsQCGeometric (u n) K) (hl : TendstoLocallyUniformly u g atTop)
    (hg : Continuous g) (hgd : ∀ᵐ z, DifferentiableAt ℝ g z) (hκ : Tendsto κ atTop (𝓝 0))
    (hκ0 : ∀ n, 0 ≤ κ n) (hb : ∀ n, ∀ᵐ x, x ∈ S → ‖dzbar (u n) x‖ ≤ κ n * ‖dz (u n) x‖) :
    ∀ᵐ x, x ∈ S → dzbar g x = 0 :=
  by
  obtain ⟨φ, X, Y, hφ, hW, mX, mY, X2, Y2, wX, wY, hE⟩ :=
    exists_subseq_weakGradient_package hu hl hg
  have hSm := hS.measurableSet
  have hLI : ∀ {X : ℂ → ℂ}, MemLpLocOn X 2 univ → LocallyIntegrableOn X univ :=
    fun {X} hX => by
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro C hC
    have : IsFiniteMeasure (volume.restrict C) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    exact memLp_one_iff_integrable.1 ((hX C (subset_univ _) hC).mono_exponent (by norm_num))
  have hx := fderiv_ae_eq_weakDirDeriv hW.1 (hLI X2) hgd (Or.inl rfl) hg.locallyIntegrable
  have hy := fderiv_ae_eq_weakDirDeriv hW.2 (hLI Y2) hgd (Or.inr rfl) hg.locallyIntegrable
  set w : ℂ → ℂ := fun z => X z + I * Y z with hw
  have w2 : MemLp w 2 (volume.restrict S) :=
    (X2 S (subset_univ _) hS).add ((Y2 S (subset_univ _) hS).const_mul I)
  have cw2 : MemLp (fun z => conj (w z)) 2 (volume.restrict S) := w2.star
  set ψ : ℂ → ℂ := S.indicator fun z => conj (w z) with hψ
  have ψ2 : MemLp ψ 2 volume := (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 cw2
  have ψc : HasCompactSupport ψ :=
    HasCompactSupport.intro hS fun z hz => indicator_of_notMem hz _
  have e1 : ∀ A : ℂ → ℂ, ∫ z, A z * ψ z = ∫ z in S, A z * conj (w z) := fun A =>
    by
    rw [← integral_indicator hSm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S
    · simp only [hψ, indicator_of_mem hz]
    · simp only [hψ, indicator_of_notMem hz, mul_zero]
        -- the partial derivatives of the approximants
  have qX : ∀ n, MemLpLocOn (partialX (u n)) 2 univ := fun n => by
    rw [show partialX (u n) = fun w => (fderiv ℝ (u n) w) 1 from
        funext fun w => partialX_def _ w];
    exact (hu n).forwardW12Data.2.2.1
  have qY : ∀ n, MemLpLocOn (partialY (u n)) 2 univ := fun n => by
    rw [show partialY (u n) = fun w => (fderiv ℝ (u n) w) I from
        funext fun w => partialY_def _ w];
    exact (hu n).forwardW12Data.2.2.2.1
  have pX : ∀ n, MemLp (partialX (u n)) 2 (volume.restrict S) := fun n =>
    qX n S (subset_univ _) hS
  have pY : ∀ n, MemLp (partialY (u n)) 2 (volume.restrict S) := fun n =>
    qY n S (subset_univ _) hS
  have hsum :
    ∀ {A B : ℂ → ℂ},
      MemLp A 2 (volume.restrict S) →
        MemLp B 2 (volume.restrict S) →
          (∫ z, A z * ψ z) + I * ∫ z, B z * ψ z = ∫ z in S, (A z + I * B z) * conj (w z) :=
    fun {A B} hA hB => by
    rw [e1, e1, ← integral_const_mul]
    refine
      (integral_add (f := fun z => A z * conj (w z)) (g := fun z => I * (B z * conj (w z)))
            (hA.integrable_mul cw2) ((hB.integrable_mul cw2).const_mul I)).symm.trans
        ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change A z * conj (w z) + I * (B z * conj (w z)) = (A z + I * B z) * conj (w z); ring
  have hlim := (wX ψ ψ2 ψc).add ((wY ψ ψ2 ψc).const_mul I)
  rw [hsum (X2 S (subset_univ _) hS) (Y2 S (subset_univ _) hS)] at hlim
  replace hlim :=
    hlim.congr fun k =>
      hsum (pX (φ k))
        (pY (φ k))
          -- the pairings tend to `0`
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M, hM⟩ := hE r
  have iw : Integrable (fun z => ‖w z‖ ^ 2) (volume.restrict S) :=
    w2.integrable_norm_pow two_ne_zero
  have hbd :
    ∀ k,
      ‖∫ z in S, (partialX (u (φ k)) z + I * partialY (u (φ k)) z) * conj (w z)‖ ≤
        κ (φ k) * (M + M + ∫ z in S, ‖w z‖ ^ 2) :=
    fun k => by
    have iX := (pX (φ k)).integrable_norm_pow two_ne_zero
    have iY := (pY (φ k)).integrable_norm_pow two_ne_zero
    have big :
      ∀ {A : ℂ → ℂ},
        MemLpLocOn A 2 univ → ∫ z in S, ‖A z‖ ^ 2 ≤ ∫ z in closedBall 0 r, ‖A z‖ ^ 2 :=
      fun {A} hA =>
      setIntegral_mono_set
        ((hA _ (subset_univ _) (isCompact_closedBall _ _)).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun z => by positivity) (ae_of_all _ hr)
    have b1 := (big (qX (φ k))).trans (hM k).1
    have b2 := (big (qY (φ k))).trans (hM k).2
    refine
      (norm_integral_le_of_norm_le (((iX.add iY).add iw).const_mul (κ (φ k))) ?_).trans ?_
    · rw [ae_restrict_iff' hSm]
      filter_upwards [hb (φ k)] with z hz hzS
      have h1 := hz hzS
      have h2 : partialX (u (φ k)) z + I * partialY (u (φ k)) z = 2 * dzbar (u (φ k)) z :=
        by rw [partialX_def, partialY_def, dzbar]; ring
      have h3 : ‖dz (u (φ k)) z‖ ≤ (‖partialX (u (φ k)) z‖ + ‖partialY (u (φ k)) z‖) / 2 :=
        by
        have : dz (u (φ k)) z = (partialX (u (φ k)) z - I * partialY (u (φ k)) z) / 2 := by
          rw [partialX_def, partialY_def, dz]; ring
        rw [this, norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) two_pos.le
        rw [norm_mul, norm_I, one_mul]
      rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, RCLike.norm_conj]
      simp only [Pi.add_apply]
      have h4 := hκ0 (φ k)
      have h5 :
        ‖dzbar (u (φ k)) z‖ ≤
          κ (φ k) * ((‖partialX (u (φ k)) z‖ + ‖partialY (u (φ k)) z‖) / 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 h4)
      have h6 :
        2 * ((‖partialX (u (φ k)) z‖ + ‖partialY (u (φ k)) z‖) / 2) * ‖w z‖ ≤
          ‖partialX (u (φ k)) z‖ ^ 2 + ‖partialY (u (φ k)) z‖ ^ 2 + ‖w z‖ ^ 2 :=
        by
        nlinarith [sq_nonneg (‖partialX (u (φ k)) z‖ - ‖w z‖),
          sq_nonneg (‖partialY (u (φ k)) z‖ - ‖w z‖), sq_nonneg ‖partialX (u (φ k)) z‖,
          sq_nonneg ‖partialY (u (φ k)) z‖]
      calc
        2 * ‖dzbar (u (φ k)) z‖ * ‖w z‖ ≤
            2 * (κ (φ k) * ((‖partialX (u (φ k)) z‖ + ‖partialY (u (φ k)) z‖) / 2)) *
              ‖w z‖ :=
          by gcongr
        _ =
            κ (φ k) *
              (2 * ((‖partialX (u (φ k)) z‖ + ‖partialY (u (φ k)) z‖) / 2) * ‖w z‖) :=
          by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 h4
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hκ0 _)
      have i1 := integral_add (iX.add iY) iw
      have i2 := integral_add iX iY
      refine (i1.trans (congrArg (· + _) i2)).le.trans ?_
      linarith
  have h0 :=
    tendsto_nhds_unique hlim
      (squeeze_zero_norm hbd
        (by simpa using (hκ.comp hφ.tendsto_atTop).mul_const (M + M + ∫ z in S, ‖w z‖ ^ 2)))
  have h1 : ∫ z in S, ‖w z‖ ^ 2 = 0 :=
    by
    have e2 : (∫ z in S, (X z + I * Y z) * conj (w z)) = ((∫ z in S, ‖w z‖ ^ 2 : ℝ) : ℂ) :=
      by
      refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun z => ‖w z‖ ^ 2))
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change w z * conj (w z) = _
      rw [mul_conj, normSq_eq_norm_sq]; rfl
    rw [e2] at h0; exact_mod_cast h0
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z => by positivity) iw).1 h1
  rw [EventuallyEq, ae_restrict_iff' hSm] at h2
  filter_upwards [h2, hx, hy] with z h3 h4 h5 hz
  have h6 : w z = 0 := by have := h3 hz; simpa using this
  rw [dzbar, h4, h5, show X z + I * Y z = 0 from h6, mul_zero]

/--
homeomorphisms with dilatation tending to `1` that are the identity outside the unit disk tend to
the identity, along a subsequence
-/
lemma to_id {H : ℕ → ℂ ≃ₜ ℂ} {b : ℕ → BeltramiCoeff} (hH : ∀ n, IsQCAnalytic (H n) (b n))
    (hb : Tendsto (fun n => (b n).normInf) atTop (𝓝 0)) (hf : ∀ n z, 1 ≤ ‖z‖ → H n z = z) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        (∀ n, (b (φ n)).normInf ≤ 1 / 2) ∧
          TendstoLocallyUniformly (fun k => (H (φ k) : ℂ → ℂ)) (fun z => z) atTop :=
  by
  have hsub :
    ∀ k : ℝ,
      0 < k →
        k < 1 →
          ∀ (σ : ℕ → ℕ),
            StrictMono σ →
              ∃ (φ : ℕ → ℕ) (G : ℂ → ℂ),
                StrictMono φ ∧
                  (∀ n, (b (σ (φ n))).normInf ≤ k) ∧
                    IsQCGeometric G ((1 + k) / (1 - k)) ∧
                      TendstoLocallyUniformly (fun n => (H (σ (φ n)) : ℂ → ℂ)) G atTop :=
    fun k k0 k1 σ hσ =>
    by
    obtain ⟨N, hN⟩ :=
      eventually_atTop.1 (hσ.tendsto_atTop.eventually (hb.eventually_le_const k0))
    obtain ⟨φ, G, h1, h2, h3⟩ :=
      exists_subseq_tendstoLocallyUniformly_isQCGeometric (fₙ := fun n => H (σ (n + N)))
        (p := 1) (q := 2) (fun n => geo_le (hH _) (hN _ (by omega)) k1) (by norm_num)
        (by norm_num : (1 : ℂ) ≠ 2) (fun n => hf _ _ (by norm_num))
        (fun n => hf _ _ (by norm_num))
    exact
      ⟨fun n => φ n + N, G, fun a b hab => Nat.add_lt_add_right (h1 hab) N, fun n =>
        hN _ (Nat.le_add_left _ _), h2, h3⟩
  obtain ⟨φ, G, h1, h2, h3, h4⟩ := hsub (1 / 2) (by norm_num) (by norm_num) id strictMono_id
  have hGc := h3.2.1.isHomeomorph.continuous
  have hcoe : ∀ k : ℝ, 0 < k → k < 1 → ∀ᵐ z, ‖dzbar G z‖ ≤ k * ‖dz G z‖ := fun k k0 k1 =>
    by
    obtain ⟨φ', G', a1, -, a3, a4⟩ := hsub k k0 k1 φ h1
    have e : G' = G :=
      funext fun z =>
        tendsto_nhds_unique
          (a4.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ z))
          ((h4.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ z)).comp
            a1.tendsto_atTop)
    rw [e] at a3
    obtain ⟨b', b1, b2⟩ := isQCAnalytic_of_isQCGeometric a3.1 a3
    have e2 : ((1 + k) / (1 - k) - 1) / ((1 + k) / (1 - k) + 1) = k :=
      by
      have : 1 - k ≠ 0 := by linarith
      field_simp; ring
    rw [e2] at b1
    filter_upwards [ae_bd b2] with z hz using
      hz.trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
  have hz0 : ∀ᵐ z, dzbar G z = 0 :=
    by
    have h5 :=
      ae_all_iff.2 fun n : ℕ =>
        hcoe (1 / (n + 2)) (by positivity)
          (by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])
    filter_upwards [h5] with z hz
    have h6 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2) * ‖dz G z‖) atTop (𝓝 0) :=
      by
      have :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using this.mul_const ‖dz G z‖
    exact norm_le_zero_iff.1 (ge_of_tendsto' h6 hz)
  have hG1 : ∀ z, 1 ≤ ‖z‖ → G z = z := fun z hz =>
    tendsto_nhds_unique
      (h4.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ z))
      (tendsto_const_nhds.congr fun n => (hf _ z hz).symm)
  obtain ⟨b', -, hb'⟩ := isQCAnalytic_of_isQCGeometric h3.1 h3
  obtain ⟨L, hL⟩ := mqc_global hb'
  have hhol : Differentiable ℂ G :=
    differentiableOn_univ.1
      (hL.holomorphic' isOpen_univ subset_rfl
        (ae_restrict_of_ae
          (by
            filter_upwards [IsQCAnalytic.ae_differentiableAt hb', hz0] with z a1 a2 using
              hol_of_dz a1 a2)))
  obtain ⟨a, c, -, e⟩ :=
    eq_affine_of_differentiable_of_injective hhol h3.2.1.isHomeomorph.injective
  have e1 := hG1 1 (by norm_num)
  have e2 := hG1 2 (by norm_num)
  rw [e] at e1 e2
  simp only at e1 e2
  have ha : a = 1 := by linear_combination e2 - e1
  have hc : c = 0 := by linear_combination 2 * e1 - e2
  have hGi : G = fun z => z := by rw [e, ha, hc]; funext z; ring
  rw [hGi] at h4
  exact ⟨φ, h1, h2, h4⟩

/-- **limits of maps that are conformal on sets that nearly contain a fixed set** -/
theorem weak {S : Set ℂ} {T : ℕ → Set ℂ} {h : ℕ → ℂ ≃ₜ ℂ} {h' : ℂ ≃ₜ ℂ} {H : ℕ → ℂ ≃ₜ ℂ}
    {b : ℕ → BeltramiCoeff} {K : ℝ} (hS : IsCompact S) (hh : ∀ n, IsQCGeometric (h n) K)
    (hh' : IsQCGeometric h' K)
    (hl : TendstoLocallyUniformly (fun n => (h n : ℂ → ℂ)) h' atTop)
    (hT : ∀ n, ∀ᵐ x, x ∈ T n → DifferentiableAt ℂ (h n) x)
    (hH : ∀ n, IsQCAnalytic (H n) (b n)) (hb : Tendsto (fun n => (b n).normInf) atTop (𝓝 0))
    (hf : ∀ n z, 1 ≤ ‖z‖ → H n z = z) (hST : ∀ n, H n '' S ⊆ T n) :
    ∀ᵐ x, x ∈ S → DifferentiableAt ℂ h' x :=
  by
  obtain ⟨φ, hφ, hφb, hφl⟩ := to_id hH hb hf
  have hg : ∀ n, IsQCGeometric (H (φ n)) 3 := fun n => by
    have := geo_le (hH (φ n)) (hφb n) (by norm_num); norm_num at this; exact this
  have hj := (loc_iff h'.continuous).1 hl
  have hj' := (loc_iff continuous_id).1 hφl
  have hd := ae_det hh'
  have h1 :=
    weak0 (u := fun n => h (φ n) ∘ H (φ n)) (g := h') (κ := fun n => (b (φ n)).normInf) hS
      (fun n => (hh _).comp (hg n))
      ((loc_iff h'.continuous).2 fun z =>
        (hj z).comp ((hφ.tendsto_atTop.comp tendsto_fst).prodMk (hj' z)))
      h'.continuous (hd.mono fun z h => h.1) (hb.comp hφ.tendsto_atTop)
      (fun n => (b _).normInf_nonneg) fun n =>
      by
      filter_upwards [ae_symm (D := (H (φ n)).symm) (symm_geometric (hg n)) (hT (φ n)),
        ae_det (hg n), ae_bd (hH (φ n))] with x a1 a2 a3 hx
      have a4 := a1 (hST _ (mem_image_of_mem _ hx))
      have a5 := comp_left (F := h (φ n)) (G := H (φ n)) a4 a2.1
      have a6 : dz (h (φ n) ∘ H (φ n)) x = deriv (h (φ n)) (H (φ n) x) * dz (H (φ n)) x := by
        simp only [dz]
        rw [show (h (φ n) ∘ H (φ n) : ℂ → ℂ) = fun u => h (φ n) (H (φ n) u) from rfl, a5, a5]
        ring
      have a7 : dzbar (h (φ n) ∘ H (φ n)) x = deriv (h (φ n)) (H (φ n) x) * dzbar (H (φ n)) x := by
        simp only [dzbar]
        rw [show (h (φ n) ∘ H (φ n) : ℂ → ℂ) = fun u => h (φ n) (H (φ n) u) from rfl, a5, a5]
        ring
      rw [a6, a7, norm_mul, norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left a3 (norm_nonneg _)
  filter_upwards [h1, hd] with x h2 h3 hx using hol_of_dz h3.1 (h2 hx)

end MLC.TnE
