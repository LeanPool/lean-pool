/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.LevelMeasures
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.ConstantMass
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Trunc: Limiting Data -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

open scoped ZeroAtInfty

private noncomputable def truncSmoothTestC₀ {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) : C₀(P.carrier Ω, ℝ) :=
  match P with
  | .dirichlet => Testing.rr4TestC0 φ hφ
  | .neumann =>
    letI : CompactSpace (Problem.carrier .neumann Ω) :=
      isCompact_iff_compactSpace.1 hb.isCompact_closure
    ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
      ⟨fun x => φ x, (show ContDiff ℝ ∞ φ from hφ).continuous.comp continuous_subtypeVal⟩

private theorem truncSmoothTestC₀_apply {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) (x : P.carrier Ω) :
    truncSmoothTestC₀ P Ω hb φ hφ x = φ x := by
  cases P <;> rfl

private theorem truncTendsto_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → StrongDual ℝ E) (L : StrongDual ℝ E) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ᶠ k in atTop, ‖T k‖ ≤ M)
    {D : Set E} (hD : Dense D)
    (hconv : ∀ f ∈ D, Tendsto (fun k => T k f) atTop (𝓝 (L f)))
    (ψ : E) : Tendsto (fun k => T k ψ) atTop (𝓝 (L ψ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf, hfD⟩ := Metric.dense_iff.1 hD ψ
    (ε / (2 * (M + ‖L‖ + 1))) (by positivity)
  have hd : dist f ψ < ε / (2 * (M + ‖L‖ + 1)) := hf
  filter_upwards [hT, Metric.tendsto_nhds.1 (hconv f hfD) (ε / 2) (half_pos hε)]
    with k hk hfk
  have h₁ : dist (T k ψ) (T k f) ≤ M * dist f ψ := by
    rw [dist_eq_norm, ← map_sub, dist_comm, dist_eq_norm]
    exact ((T k).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h₂ : dist (L f) (L ψ) ≤ ‖L‖ * dist f ψ := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact L.le_opNorm _
  have h₃ : (M + ‖L‖) * dist f ψ ≤ ε / 2 := by
    calc
      _ ≤ (M + ‖L‖) * (ε / (2 * (M + ‖L‖ + 1))) :=
        mul_le_mul_of_nonneg_left hd.le (by positivity)
      _ = ε / 2 * ((M + ‖L‖) / (M + ‖L‖ + 1)) := by rw [div_mul_eq_div_div_swap]; ring
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = _ := mul_one _
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

private theorem truncTVReal_le {X : Type*} [MeasurableSpace X] {m : SignedMeasure X} {M : ℝ}
    (h : m.totalVariation Set.univ ≤ ENNReal.ofReal M) :
    m.totalVariation.real Set.univ ≤ max M 0 := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq ENNReal.toReal_ofReal'

/-- `lem:trunc#limiting-data`: representation of the limiting flux and convergence along all real
heights. -/
theorem lem_trunc.limiting_data {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hgrad : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    (hflux : Integrable (fun x => a x (G x)) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
∃ μ : SignedMeasure ↥(P.carrier Ω),
          μ.totalVariation Set.univ ≤ ENNReal.ofReal M₀ ∧
          -- (eq:T-mu)
          (∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
            Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)),
                dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) ∧
          -- `m_k → μ` vaguely on `Ω`, respectively weakly on `closure Ω`
          (∀ φ : C_c(↥(P.carrier Ω), ℝ),
            Tendsto (fun k : ℝ => ∫ᵛ x, φ x ∂<•(m k)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) ∧
          (P = Problem.neumann → μ Set.univ = 0) := by
  classical
  have := locallyCompactSpace_problemCarrier P Ω
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have hre := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
    u _hu M₀ _hT).2.1 m _hm
  let J := fun φ : (Fin n → ℝ) → ℝ =>
    fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
  have hJ (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) : Integrable (J φ) dx := by
    have hc : ContDiff ℝ ∞ φ := by
      cases P
      · exact hφ.1
      · exact hφ
    have hcont := continuous_smoothGradient hc
    obtain ⟨C, hC⟩ := (hΩb.isCompact_closure.image hcont.norm).bddAbove
    have hmeas : AEStronglyMeasurable (J φ) dx := continuous_dot.comp_aestronglyMeasurable
      (hflux.aestronglyMeasurable.prodMk
        ((continuous_pi fun i => (hc.continuous_fderiv (by simp)).clm_apply
          (continuous_const (y := Pi.single i 1))).aestronglyMeasurable))
    refine (hflux.norm.const_mul ((Real.sqrt n) * C)).mono' hmeas ?_
    have hΩ : ∀ᵐ x ∂dx, x ∈ (Ω : Set (Fin n → ℝ)) :=
      ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [hΩ] with x hx
    rw [Real.norm_eq_abs]
    calc
      _ ≤ len (a x (G x)) * len (fun i => fderiv ℝ φ x (Pi.single i 1)) := abs_dot_le _ _
      _ ≤ (Real.sqrt n * ‖a x (G x)‖) * C := by
        have hCx : len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ C := by
          rw [← ofLp_smoothGradient, ← norm_ofLp_eq_len]
          exact hC ⟨x, subset_closure hx, rfl⟩
        exact mul_le_mul (len_le_sqrt_mul_norm _) hCx (len_nonneg _) (by positivity)
      _ = _ := by ring
  have hJlim (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      Tendsto (fun k : ℝ => ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) atTop
        (𝓝 (∫ x, J φ x ∂dx)) := by
    let F := fun (k : ℝ) => fun x => if |u x| < k then J φ x else 0
    have hF (k : ℝ) (hk : 0 < k) :
        (∫ x, F k x ∂dx) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k) := by
      obtain ⟨w, hw, _⟩ := _hT k hk
      rw [← (_hm k hk φ hφ).2 _ hw]
      apply integral_congr_ae
      filter_upwards [hgrad k hk _ hw, _ha0] with x hx hzero
      dsimp [F, J]
      rw [hx]
      by_cases h : |u x| < k
      · simp [h]
      · simp [h, hzero, dot]
    have hmeas (k : ℝ) : AEStronglyMeasurable (F k) dx := by
      change AEStronglyMeasurable ({x | |u x| < k}.indicator (J φ)) dx
      exact (hJ φ hφ).aestronglyMeasurable.indicator₀
        (nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable _hu.aemeasurable)
            aemeasurable_const)
    apply Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖J φ x‖) (Eventually.of_forall hmeas) ?_ (hJ φ hφ).norm ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk using hF k hk
    · exact Eventually.of_forall fun k => Eventually.of_forall fun x => by
        dsimp [F]
        split <;> simp
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
        (by filter_upwards [eventually_gt_atTop |u x|] with k hk; simp [F, hk])
  let X := ↥(P.carrier Ω)
  let A := smoothTestSubmodule P Ω hΩb
  have hA := dense_smooth_testSpace P Ω hΩb
  choose L hL using (Radon.c0Action_bijective (X := X)).1
  have hLnorm : ∀ᶠ k in atTop, ‖L (m k)‖ ≤ max M₀ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [Radon.norm_c0Action _ _ (hL (m k))]
    exact truncTVReal_le (hre k hk).1
  have hconv : ∀ f ∈ A, ∃ l : ℝ, Tendsto (fun k : ℝ => L (m k) f) atTop (𝓝 l) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, hφ, hfφ⟩ := hf
      exact ⟨_, by simpa only [hL, hfφ] using hJlim φ hφ⟩
    | zero => exact ⟨0, by simpa only [map_zero] using tendsto_const_nhds⟩
    | add f g _ _ hf hg =>
      obtain ⟨l, hl⟩ := hf
      obtain ⟨l', hl'⟩ := hg
      exact ⟨l + l', by simpa only [map_add] using hl.add hl'⟩
    | smul c f _ hf =>
      obtain ⟨l, hl⟩ := hf
      exact ⟨c * l, by simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul hl⟩
  choose l hl using fun f : A => hconv f f.property
  let T : A →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun f g => tendsto_nhds_unique (hl (f + g))
        (by simpa only [Submodule.coe_add, map_add] using (hl f).add (hl g))
      map_smul' := fun c f => tendsto_nhds_unique (hl (c • f))
        (by simpa only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply] using
          tendsto_const_nhds.mul (hl f)) }
  have hT (f : A) : |T f| ≤ (M₀.toNNReal : ℝ) * ‖(f : C₀(X, ℝ))‖ := by
    rw [Real.coe_toNNReal', ← Real.norm_eq_abs]
    apply le_of_tendsto (hl f).norm
    filter_upwards [hLnorm] with k hk
    exact ((L (m k)).le_opNorm f).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  obtain ⟨σ, hσ, hσM, _⟩ := Radon.existsUnique_of_dense_tests A hA T M₀.toNNReal hT
  have hσTV : σ.totalVariation Set.univ ≤ ENNReal.ofReal M₀ := by
    calc
      _ = ENNReal.ofReal (σ.totalVariation.real Set.univ) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (M₀.toNNReal : ℝ) := ENNReal.ofReal_le_ofReal hσM
      _ = _ := by simp
  have hVague (f : C₀(X, ℝ)) :
      Tendsto (fun k : ℝ => L (m k) f) atTop (𝓝 (L σ f)) := by
    apply truncTendsto_of_dense (fun k => L (m k)) (L σ) (le_max_right _ _) hLnorm hA ?_ f
    intro g hg
    let v : A := ⟨g, hg⟩
    rw [hL σ g, show (∫ᵛ x, g x ∂<•σ) = T v from hσ v]
    exact hl v
  have hEq (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      (∫ x, J φ x ∂dx) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ := by
    have h := hVague (truncSmoothTestC₀ P Ω hΩb φ hφ)
    simp only [hL] at h
    change Tendsto (fun k : ℝ => ∫ᵛ x, truncSmoothTestC₀ P Ω hΩb φ hφ x ∂<•(m k))
      atTop (𝓝 (∫ᵛ x, truncSmoothTestC₀ P Ω hΩb φ hφ x ∂<•σ)) at h
    simp_rw [truncSmoothTestC₀_apply] at h
    exact tendsto_nhds_unique (hJlim φ hφ) h
  refine ⟨σ, hσTV, ?_, ?_, ?_⟩
  · intro φ hφ
    refine ⟨hJ φ hφ, ?_, hEq φ hφ⟩
    let f := truncSmoothTestC₀ P Ω hΩb φ hφ
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    refine Integrable.of_bound ?_ ‖f‖ (Eventually.of_forall fun x => ?_)
    · have heq : (fun x : X => φ (x : Fin n → ℝ)) = fun x => f x :=
        funext fun x => (truncSmoothTestC₀_apply P Ω hΩb φ hφ x).symm
      rw [heq]
      exact f.continuous.aestronglyMeasurable
    · rw [← truncSmoothTestC₀_apply P Ω hΩb φ hφ x,
        ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x
  · intro f
    convert (hVague
      (⟨f.toContinuousMap, f.hasCompactSupport.is_zero_at_infty⟩ : C₀(X, ℝ))) using 1
    · funext k
      rw [hL]
      rfl
    · rw [hL]
      rfl
  · intro hP
    have hconst : P.IsSmoothTest Ω (fun _ => 1) := by
      cases hP
      exact (show ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ)) from contDiff_const)
    have h := hEq (fun _ => 1) hconst
    simp [J, dot] at h
    simpa only [M5_integral_one] using h.symm

end PLaplace.Paper

end
