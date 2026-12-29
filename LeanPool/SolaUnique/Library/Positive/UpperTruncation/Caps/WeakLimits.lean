/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.LocalSupersolutions
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence

/-!
# Weak limits of bounded supersolutions

Uniform energy bounds on balls give a weakly convergent subsequence,
whose limit agrees with the pointwise limit.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-- The integral of a dot product is bounded by Hölder's inequality. -/
theorem UT2_norm_integral_dot_le {n : ℕ} {μ : Measure (Fin n → ℝ)} {p q : ENNReal}
    [ENNReal.HolderTriple q p 1] {B D : (Fin n → ℝ) → (Fin n → ℝ)} (hB : MemLp B q μ)
    (hD : MemLp D p μ) :
    ‖∫ x, dot (B x) (D x) ∂μ‖ ≤ (((n : NNReal) : ENNReal) * eLpNorm B q μ * eLpNorm D p
        μ).toReal := by
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have e : ∫⁻ x, ENNReal.ofReal ‖dot (B x) (D x)‖ ∂μ = eLpNorm (fun x => dot (B x) (D x)) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (PLaplace.integrable_dot hB hD).aestronglyMeasurable]
    exact lintegral_congr fun x => ofReal_norm _
  rw [e]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    hB.eLpNorm_ne_top) hD.eLpNorm_ne_top)
    (PLaplace.eLpNorm_dot_le hB.aestronglyMeasurable hD.aestronglyMeasurable)

/-- `L^q` membership on a set `K` for a function vanishing off `K` gives membership on any `W`. -/
theorem UT2_memLp_of_restrict {n : ℕ} {F : Type*} [NormedAddCommGroup F] {q : ENNReal}
    {K W : Set (Fin n → ℝ)} (hK : MeasurableSet K) {f : (Fin n → ℝ) → F}
    (hf : MemLp f q (volume.restrict K)) (hf0 : ∀ x, x ∉ K → f x = 0) :
    MemLp f q (volume.restrict W) := by
  have e : K.indicator f = f := Set.indicator_eq_self.2 fun x hx => by
    by_contra h
    exact hx (hf0 x h)
  rw [← e]
  exact ((memLp_indicator_iff_restrict hK.nullMeasurableSet).2 hf).restrict W

/-- The weak limit in `W^{1,p}(W)` of elements whose values converge boundedly and pointwise on
`W` to `v` has value `v` (test the values against smooth compactly supported functions:
dominated convergence on one side, the weak limit on the other). -/
theorem UT2_weakLimit_value {n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ)))]
    {h : ℕ → (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ} {z : ℕ → SobolevSpace W p}
    {zl : SobolevSpace W p} {k : ℕ → ℕ} (hk : StrictMono k)
    (hconv : ∀ ℓ : StrongDual ℝ (SobolevSpace W p),
      Tendsto (fun j => ℓ (z (k j))) atTop (𝓝 (ℓ zl)))
    (hzv : ∀ j, (⇑(z j).value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (W : Set (Fin n → ℝ))] h j)
    (hhW : ∀ j, AEStronglyMeasurable (h j) (volume.restrict (W : Set (Fin n → ℝ))))
    (hvm : AEStronglyMeasurable v (volume.restrict (W : Set (Fin n → ℝ))))
    (hvW : MemLp v (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    {C : ℝ} (hbdW : ∀ j, ∀ x ∈ (W : Set (Fin n → ℝ)), |h j x| ≤ C)
    (hlimW : ∀ x ∈ (W : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (v x))) :
    (⇑zl.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (W : Set (Fin n → ℝ))] v := by
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hWm : MeasurableSet (W : Set (Fin n → ℝ)) := W.isOpen.measurableSet
  have hloc : LocallyIntegrableOn (fun x => zl.value x - v x) (W : Set (Fin n → ℝ)) volume :=
    IntegrableOn.locallyIntegrableOn (((Lp.memLp zl.value).sub hvW).integrable hp1')
  have key := W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun g hg hgc hgW => ?_)
  · rw [EventuallyEq, ae_restrict_iff' hWm]
    filter_upwards [key] with x hx hxW
    exact sub_eq_zero.1 (hx hxW)
  have hgm : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (W : Set (Fin n → ℝ))) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  obtain ⟨ℓ, hℓ⟩ := PLaplace.exists_value_functional hp1 hgm
  obtain ⟨Cg, hCg⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have h1 := hconv ℓ
  simp only [hℓ] at h1
  have e1 : ∀ j, ∫ x in (W : Set (Fin n → ℝ)), (z (k j)).value x * g x =
      ∫ x in (W : Set (Fin n → ℝ)), h (k j) x * g x := fun j =>
    integral_congr_ae ((hzv (k j)).mono fun x hx => by simp only [hx])
  have h2 : Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)), h (k j) x * g x) atTop
      (𝓝 (∫ x in (W : Set (Fin n → ℝ)), v x * g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * Cg)
      (fun j => (hhW (k j)).mul hg.continuous.aestronglyMeasurable)
      (integrable_const _) (fun j => ?_) ?_
    · filter_upwards [ae_restrict_mem hWm] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hbdW (k j) x hx) (hCg x) (norm_nonneg _)
        ((abs_nonneg _).trans (hbdW (k j) x hx))
    · filter_upwards [ae_restrict_mem hWm] with x hx
      exact ((hlimW x hx).comp hk.tendsto_atTop).mul_const _
  have heq : ∫ x in (W : Set (Fin n → ℝ)), zl.value x * g x =
      ∫ x in (W : Set (Fin n → ℝ)), v x * g x :=
    tendsto_nhds_unique (h1.congr e1) h2
  have i1 : Integrable (fun x => zl.value x * g x) (volume.restrict (W : Set (Fin n → ℝ))) :=
    (((Lp.memLp zl.value).integrable hp1').norm.mul_const Cg).mono'
      ((Lp.aestronglyMeasurable _).mul hg.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hCg x) (norm_nonneg _))
  have i2 : Integrable (fun x => v x * g x) (volume.restrict (W : Set (Fin n → ℝ))) :=
    ((hvW.integrable hp1').norm.mul_const Cg).mono'
      (hvm.mul hg.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hCg x) (norm_nonneg _))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (W : Set (Fin n → ℝ)))
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hgW h')), zero_smul])]
  calc ∫ x in (W : Set (Fin n → ℝ)), g x • (zl.value x - v x)
      = ∫ x in (W : Set (Fin n → ℝ)), (zl.value x * g x - v x * g x) := by
        congr 1
        funext x
        rw [smul_eq_mul]
        ring
    _ = 0 := by rw [integral_sub i1 i2, heq, sub_self]

/-- **The energy bound.** Supersolutions in `D` with values in `[m, M]` have gradients
bounded in `Lᵖ(B(x0, 2r))` uniformly, when `B̄(x0, 4r) ⊆ D` (`UT2_energy_le_of_isSupersolution`
with a cutoff equal to `1` on `B(x0, 2r)`). -/
theorem UT2_ball_energy (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) (D : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ) (hν : 0 < ν)
    (hS : StructureOn D p ν (κ * ν) b)
    (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsup : ∀ j, IsSupersolution D p b (h j) (H j))
    (m M : ℝ) (hbd : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ h j x ∧ h j x ≤ M)
    (x0 : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x0 (4 * r) ⊆ D) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ j, eLpNorm (fun x => len (H j x)) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x0 (2 * r))) ≤ ENNReal.ofReal (C0 ^ (1 / p)) := by
  obtain ⟨hp2, hpn⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  set W : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x0 (2 * r), Metric.isOpen_ball⟩
    with hW
  have hWD : (W : Set (Fin n → ℝ)) ⊆ D := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have hclW : closure (W : Set (Fin n → ℝ)) ⊆ Metric.closedBall x0 (2 * r) :=
    Metric.closure_ball_subset_closedBall
  have hWc : IsCompact (closure (W : Set (Fin n → ℝ))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclW
  have hWcD : closure (W : Set (Fin n → ℝ)) ⊆ D :=
    hclW.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have hWm : MeasurableSet (W : Set (Fin n → ℝ)) := W.isOpen.measurableSet
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  have hjet : ∀ j, MemSobolevLoc D p hp1.le (h j) (H j) := fun j => by
    obtain ⟨_, hj, _⟩ := hsup j
    exact hj
  have hHW : ∀ j, MemLp (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    fun j => (hjet j).2.1 W hWc hWcD
  obtain ⟨A, hA, hE⟩ := UT2_energy_le_of_isSupersolution n p κ ⟨hp2, hpn⟩ hκ
  let η : ContDiffBump x0 := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  have hηK : IsCompact (tsupport (η : (Fin n → ℝ) → ℝ)) := η.hasCompactSupport
  have hηts : tsupport (η : (Fin n → ℝ) → ℝ) ⊆ D := by
    rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_closedBall (by change 3 * r ≤ 4 * r; linarith)).trans hball
  have hη1 : ∀ x ∈ (W : Set (Fin n → ℝ)), η x = 1 := fun x hx =>
    η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hDηc : Continuous fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr hp0.le
  have hDηs : HasCompactSupport fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine HasCompactSupport.intro hηK fun x hx => ?_
    have hx' : x ∉ tsupport (fderiv ℝ (η : (Fin n → ℝ) → ℝ)) := fun h' =>
      hx (tsupport_fderiv_subset ℝ h')
    have h0 : (fun i => fderiv ℝ η x (Pi.single i 1)) = 0 := by
      funext i
      simp [image_eq_zero_of_notMem_tsupport hx']
    rw [h0, PLaplace.len_zero, Real.zero_rpow hp0.ne']
  set C0 : ℝ := A * ((M + 1 - m) ^ p *
    ∫ x in (D : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) with hC0
  have henergy : ∀ j, ∫ x in (W : Set (Fin n → ℝ)), len (H j x) ^ p ≤ C0 := by
    intro j
    have hE' := hE D b ν hν hS (h j) (H j) (hsup j) M (fun x hx => (hbd j x hx).2) η
      η.contDiff η.hasCompactSupport hηts (fun x => η.nonneg)
    have hHK : MemLp (H j) (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
      PLaplace.memLp_of_isCompact (hjet j).2.1 hηK hηts
    have hint1 : IntegrableOn (fun x => η x ^ p * len (H j x) ^ p) (D : Set (Fin n → ℝ)) := by
      have h1 := (PLaplace.memLp_len hHK).integrable_norm_rpow hpq ENNReal.ofReal_ne_top
      have h2 : IntegrableOn (fun x => η x ^ p * ‖len (H j x)‖ ^ (ENNReal.ofReal p).toReal)
          (tsupport η) :=
        IntegrableOn.continuousOn_mul (g := fun x => η x ^ p)
          ((η.continuous).rpow_const fun _ => Or.inr hp0.le).continuousOn h1 hηK
      have h3 : IntegrableOn (fun x => η x ^ p * len (H j x) ^ p) (tsupport η) :=
        h2.congr_fun (fun x _ => by
          dsimp only
          rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)])
          hηK.measurableSet
      exact h3.of_forall_sdiff_eq_zero hDm fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx.2, Real.zero_rpow hp0.ne', zero_mul]
    have hlow : ∫ x in (W : Set (Fin n → ℝ)), len (H j x) ^ p ≤
        ∫ x in (D : Set (Fin n → ℝ)), η x ^ p * len (H j x) ^ p := by
      calc ∫ x in (W : Set (Fin n → ℝ)), len (H j x) ^ p
          = ∫ x in (W : Set (Fin n → ℝ)), η x ^ p * len (H j x) ^ p :=
            setIntegral_congr_fun hWm fun x hx => by
              simp only [hη1 x hx, Real.one_rpow, one_mul]
        _ ≤ ∫ x in (D : Set (Fin n → ℝ)), η x ^ p * len (H j x) ^ p :=
            setIntegral_mono_set hint1 (ae_of_all _ fun x =>
              mul_nonneg (Real.rpow_nonneg η.nonneg _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))
              (ae_of_all _ hWD)
    have hup : ∫ x in (D : Set (Fin n → ℝ)),
          (M + 1 - h j x) ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p ≤
        (M + 1 - m) ^ p *
          ∫ x in (D : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ ((hDηc.integrable_of_hasCompactSupport hDηs).const_mul
        _).restrict ?_
      · filter_upwards [ae_restrict_mem hDm] with x hx
        exact mul_nonneg (Real.rpow_nonneg (by linarith [(hbd j x hx).2]) _)
          (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
      · filter_upwards [ae_restrict_mem hDm] with x hx
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith [(hbd j x hx).2]) (by linarith [(hbd j x hx).1])
            hp0.le) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    calc ∫ x in (W : Set (Fin n → ℝ)), len (H j x) ^ p
        ≤ ∫ x in (D : Set (Fin n → ℝ)), η x ^ p * len (H j x) ^ p := hlow
      _ ≤ A * ∫ x in (D : Set (Fin n → ℝ)),
            (M + 1 - h j x) ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := hE'
      _ ≤ C0 := mul_le_mul_of_nonneg_left hup hA.le
  have hC0' : 0 ≤ C0 := (setIntegral_nonneg hWm fun x _ =>
    Real.rpow_nonneg (PLaplace.len_nonneg (H 0 x)) p).trans (henergy 0)
  refine ⟨C0, hC0', fun j => ?_⟩
  change eLpNorm (fun x => len (H j x)) (ENNReal.ofReal p)
    (volume.restrict (W : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (C0 ^ (1 / p))
  rw [(PLaplace.memLp_len (hHW j)).eLpNorm_eq_integral_rpow_norm hpq ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.ofReal_le_ofReal
  have e : ∫ x in (W : Set (Fin n → ℝ)), ‖len (H j x)‖ ^ p =
      ∫ x in (W : Set (Fin n → ℝ)), len (H j x) ^ p := by
    congr 1
    funext x
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  rw [e, one_div]
  exact Real.rpow_le_rpow (setIntegral_nonneg hWm fun x _ =>
    Real.rpow_nonneg (PLaplace.len_nonneg _) _) (henergy j) (inv_nonneg.2 hp0.le)

/-- **The weak limit.** For a sequence of supersolutions in `D`, bounded between `m`
and `M`, below `v` and converging pointwise to `v`, on the ball `W = B(x0, 2r)` (with
`B̄(x0, 4r) ⊆ D`): the gradients are bounded in `Lᵖ(W)` (`UT2_ball_energy`), a subsequence
converges weakly in `W^{1,p}(W)` by reflexivity, the limit is `v` with some weak gradient `G`, and
the
gradients of the subsequence converge to `G` weakly against `L^{p'}(W)` coordinatewise. -/
theorem UT2_ball_weakLimit (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) (D : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ) (hν : 0 < ν)
    (hS : StructureOn D p ν (κ * ν) b)
    (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsup : ∀ j, IsSupersolution D p b (h j) (H j))
    (m M : ℝ) (hbd : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ h j x ∧ h j x ≤ M)
    (v : (Fin n → ℝ) → ℝ)
    (hlim : ∀ x ∈ (D : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (v x)))
    (hle : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x)
    (x0 : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x0 (4 * r) ⊆ D) :
    ∃ (G : (Fin n → ℝ) → (Fin n → ℝ)) (k : ℕ → ℕ) (C0 : ℝ), StrictMono k ∧
      MemLp v (ENNReal.ofReal p) (volume.restrict (Metric.ball x0 (2 * r))) ∧
      MemLp G (ENNReal.ofReal p) (volume.restrict (Metric.ball x0 (2 * r))) ∧
      HasWeakGradient ⟨Metric.ball x0 (2 * r), Metric.isOpen_ball⟩ v G ∧
      (∀ j, eLpNorm (H j) (ENNReal.ofReal p) (volume.restrict (Metric.ball x0 (2 * r))) ≤
        ENNReal.ofReal (C0 ^ (1 / p))) ∧
      ∀ (i : Fin n) (g : (Fin n → ℝ) → ℝ),
        MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Metric.ball x0 (2 * r))) →
        Tendsto (fun j => ∫ x in Metric.ball x0 (2 * r), H (k j) x i * g x) atTop
          (𝓝 (∫ x in Metric.ball x0 (2 * r), G x i * g x)) := by
  obtain ⟨hp2, hpn⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hΛ : 0 ≤ κ * ν := by positivity
  have hpq : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1.le
  set W : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x0 (2 * r), Metric.isOpen_ball⟩
    with hW
  set V : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x0 r, Metric.isOpen_ball⟩ with hV
  have hWD : (W : Set (Fin n → ℝ)) ⊆ D := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have hVW : (V : Set (Fin n → ℝ)) ⊆ W := Metric.ball_subset_ball (by linarith)
  have hclW : closure (W : Set (Fin n → ℝ)) ⊆ Metric.closedBall x0 (2 * r) :=
    Metric.closure_ball_subset_closedBall
  have hWc : IsCompact (closure (W : Set (Fin n → ℝ))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclW
  have hWcD : closure (W : Set (Fin n → ℝ)) ⊆ D :=
    hclW.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have hWm : MeasurableSet (W : Set (Fin n → ℝ)) := W.isOpen.measurableSet
  have hVm : MeasurableSet (V : Set (Fin n → ℝ)) := V.isOpen.measurableSet
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  have hWfin : volume (W : Set (Fin n → ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hWfin
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hSW : StructureOn W p ν (κ * ν) b := PLaplace.structureOn_mono hS hWD
  -- pointwise facts
  have hvbd : ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ v x ∧ v x ≤ M := fun x hx =>
    ⟨ge_of_tendsto (hlim x hx) (Eventually.of_forall fun j => (hbd j x hx).1),
      le_of_tendsto (hlim x hx) (Eventually.of_forall fun j => (hbd j x hx).2)⟩
  have hhv : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x := hle
  have hjet : ∀ j, MemSobolevLoc D p hp1.le (h j) (H j) := fun j => by
    obtain ⟨_, hj, _⟩ := hsup j
    exact hj
  have hhW : ∀ j, MemLp (h j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    fun j => (hjet j).1 W hWc hWcD
  have hHW : ∀ j, MemLp (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    fun j => (hjet j).2.1 W hWc hWcD
  have hwW : ∀ j, HasWeakGradient W (h j) (H j) := fun j =>
    PLaplace.hasWeakGradient_mono (hjet j).2.2 hWD
  obtain ⟨C0, -, hlenW⟩ := UT2_ball_energy n p κ ⟨hp2, hpn⟩ hκ D b ν hν hS h H hsup m M hbd
    x0 r hr hball
  have hHWn : ∀ j, eLpNorm (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (C0 ^ (1 / p)) := fun j =>
    (eLpNorm_mono_ae (hHW j).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
      exact PLaplace.norm_le_len _)).trans (hlenW j)
  set Rv : ENNReal := (volume.restrict (W : Set (Fin n → ℝ))) Set.univ ^
    (ENNReal.ofReal p).toReal⁻¹ * ENNReal.ofReal (max |m| |M|) with hRv
  have hRvt : Rv ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)) ENNReal.ofReal_ne_top
  have hhWn : ∀ j, eLpNorm (h j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) ≤
      Rv := fun j => eLpNorm_le_of_ae_bound (hhW j).aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem hWm] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (hbd j x (hWD hx)).1 (hbd j x (hWD hx)).2)
  -- Step B: the Sobolev elements and their weak limit
  have hz := fun j => PLaplace.exists_sobolev_of_weakGradient_memLp (hhW j) (hHW j) (hwW j)
  choose z hzv hzg hzn using hz
  have hzb : ∀ j, ‖z j‖ ≤ Rv.toReal + (ENNReal.ofReal (C0 ^ (1 / p))).toReal := fun j =>
    (hzn j).trans (add_le_add (ENNReal.toReal_mono hRvt (hhWn j))
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlenW j)))
  obtain ⟨zl, k, hk, hconv⟩ := exists_weakly_convergent_subseq (reflexive_w1p W p hp1) z
    ⟨_, hzb⟩
  -- Step C: the limit is `v` with gradient `G`
  have hvm : AEStronglyMeasurable v (volume.restrict (W : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hhW j).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem hWm] with x hx
      exact hlim x (hWD hx))
  have hvW : MemLp v (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    MemLp.of_bound hvm (max |m| |M|) (by
      filter_upwards [ae_restrict_mem hWm] with x hx
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs (hvbd x (hWD hx)).1 (hvbd x (hWD hx)).2)
  have hval : (⇑zl.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (W : Set (Fin n → ℝ))] v :=
    UT2_weakLimit_value hp1 hk hconv hzv (fun j => (hhW j).aestronglyMeasurable) hvm hvW
      (fun j x hx => abs_le_max_abs_abs (hbd j x (hWD hx)).1 (hbd j x (hWD hx)).2)
      (fun x hx => hlim x (hWD hx))
  set G : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (EuclideanSpace.equiv (Fin n) ℝ) (zl.grad x)
    with hG
  have hGc : ∀ x i, G x i = zl.grad x i := fun x i => rfl
  have hGW : MemLp G (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) := by
    refine (Lp.memLp zl.grad).norm.mono'
      ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable zl.grad)) (Eventually.of_forall fun x => ?_)
    calc ‖G x‖ ≤ len (G x) := PLaplace.norm_le_len _
      _ = ‖zl.grad x‖ := (PLaplace.norm_symm_eq_len (G x)).symm
  have hgradW : HasWeakGradient W v G := by
    have h0 : HasWeakGradient W (⇑zl.value) (fun x i => zl.grad x i) := zl.property
    exact PLaplace.hasWeakGradient_congr_ae_coord h0 hval (ae_of_all _ fun x i => rfl)
  refine ⟨G, k, C0, hk, hvW, hGW, hgradW, hHWn, fun i g hg => ?_⟩
  have hg' : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (W : Set (Fin n → ℝ))) := hg
  obtain ⟨ℓ, hℓ⟩ := PLaplace.exists_grad_functional (W := W) hp1 i hg'
  have h1 := hconv ℓ
  simp only [hℓ] at h1
  have e1 : ∀ j, ∫ x in (W : Set (Fin n → ℝ)), (z (k j)).grad x i * g x =
      ∫ x in (W : Set (Fin n → ℝ)), H (k j) x i * g x := fun j =>
    integral_congr_ae ((hzg (k j)).mono fun x hx => by simp only [hx i])
  exact h1.congr e1

end PLaplace.Positive

end
