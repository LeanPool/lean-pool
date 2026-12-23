/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampLimits

/-!
# Positive and negative level identities

Apply the one-sided ramps to obtain the signed identities on the two
sides and split the corresponding measure integrals.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-- On `{U ≥ k}` (route steps 4–5): for every smooth test `ψ`,
`∫_{U ≥ k} ψ dα = ∫_{U ≥ k} ψ dμd + ∫ ψ dμp - ∫_{u ≥ k} a(x,G)·Dψ`, and `∫_{U ≥ k} ψ dα ≥ 0`
when `ψ ≥ 0` (ramp identity and ramp action with the upper ramps; the strip term has the sign
of the ramp's derivative). -/
theorem DL1_up_identity {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)))
    (hSI : Integrable ({x | |u x| < k}.indicator (fun x => dot (a x (G x))
      (fun i => fderiv ℝ ψ x (Pi.single i 1)))) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator
        (fun x => ψ (x : Fin n → ℝ)) x ∂<•α =
      (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator
        (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd) +
        (∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
        ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ u x}.indicator
          (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
    ((∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator
        (fun x => ψ (x : Fin n → ℝ)) x ∂<•α) := by
  obtain ⟨hε0, hεk, hεlim⟩ := DL1_eps hk
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) := hP.1.1
  have hU : Measurable U := hP.1.2.2.1
  obtain ⟨Cψ, hψC, -⟩ := DL1_bounds hψ hψc
  have hpos : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ dot (a x (G x)) (G x) := by
    filter_upwards [hcoer] with x hx
    exact (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) p)).trans (hx (G x))
  have hab : ∀ j : ℕ, k - k / ((j : ℝ) + 2) < k := fun j => by linarith [hε0 j]
  have hM : ∀ j : ℕ, ∀ t : ℝ, k ≤ t → DL1_up k (k / ((j : ℝ) + 2)) t =
      DL1_up k (k / ((j : ℝ) + 2)) k := fun j t ht => by
    rw [DL1_up, DL1_up, DL1_cut_of_ge (hab j) ht, DL1_cut_of_ge (hab j) le_rfl]
  have hm : ∀ j : ℕ, ∀ t : ℝ, t ≤ -k → DL1_up k (k / ((j : ℝ) + 2)) t =
      DL1_up k (k / ((j : ℝ) + 2)) (-k) := fun j t ht => by
    rw [DL1_up, DL1_up, DL1_cut_of_le (hab j) (by linarith [hεk j]),
      DL1_cut_of_le (hab j) (by linarith [hεk j])]
  have hk1 : ∀ j : ℕ, DL1_up k (k / ((j : ℝ) + 2)) k = 1 := fun j => by
    rw [DL1_up, DL1_cut_of_ge (hab j) le_rfl]
  have hk0 : ∀ j : ℕ, DL1_up k (k / ((j : ℝ) + 2)) (-k) = 0 := fun j => by
    rw [DL1_up, DL1_cut_of_le (hab j) (by linarith [hεk j])]
  have hF : ∀ ν' : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      Tendsto (fun j : ℕ => ∫ᵛ x, DL1_up k (k / ((j : ℝ) + 2))
        ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•ν')
        atTop (𝓝 (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤
          U (x : Fin n → ℝ)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•ν')) := by
    intro ν'
    refine DL1_tendsto_vint ν' (fun j => ?_) (C := Cψ) (fun j x => ?_) (fun x => ?_)
    · exact ((DL1_lipschitz_cut (hab j)).continuous.measurable.comp
        (DL1_measurable_clamp hU k)).mul (hψ.continuous.measurable.comp measurable_subtype_coe)
    · rw [abs_mul, DL1_up, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (DL1_cut_le_one _ _ _)).trans (hψC x)
    · have := DL1_lim_up hk (U (x : Fin n → ℝ)) (ψ x)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      exact this
  constructor
  · -- the identity
    have hstep : ∀ j : ℕ,
        ∫ᵛ x, DL1_up k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α =
        (∫ᵛ x, DL1_up k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•μd) +
          ((∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ u x}.indicator
            (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) := by
      intro j
      have h := DL1_ramp_identity hP hk α hαd hαw (DL1_lipschitz_cut (hab j)) (hM j) (hm j)
        hψ hψc hψs
      have hT : (∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ |u x|}.indicator
          (fun x => DL1_up k (k / ((j : ℝ) + 2)) (u x) *
            dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) =
          ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ u x}.indicator
            (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases h1 : k ≤ u x
        · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |u x|} from h1.trans (le_abs_self _)),
            Set.indicator_of_mem (show x ∈ {x | k ≤ u x} from h1), DL1_up,
            DL1_cut_of_ge (hab j) h1, one_mul]
        · rw [Set.indicator_of_notMem (show x ∉ {x | k ≤ u x} from h1)]
          by_cases h2 : k ≤ |u x|
          · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |u x|} from h2), DL1_up,
              DL1_cut_of_le (hab j) (by
                rcases le_abs'.1 h2 with h3 | h3
                · linarith [hεk j]
                · exact absurd h3 h1), zero_mul]
          · rw [Set.indicator_of_notMem (show x ∉ {x | k ≤ |u x|} from h2)]
      have h' : DL1_up k (k / ((j : ℝ) + 2)) = DL1_cut (k - k / ((j : ℝ) + 2)) k := rfl
      rw [← h', hk1, hk0, hT] at h
      rw [h]
      ring
    have h1 := (hF α).congr hstep
    have h2 := (hF μd).add_const ((∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure
      ↥(Problem.dirichlet.carrier Ω))) - ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ u x}.indicator
        (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x)
    rw [tendsto_nhds_unique h1 h2]
    ring
  · -- the sign
    intro hψ0
    set B : ℕ → (Fin n → ℝ) → ℝ := fun j x => DL1_up k (k / ((j : ℝ) + 2)) (u x) *
      {x | |u x| < k}.indicator (fun x => dot (a x (G x))
        (fun i => fderiv ℝ ψ x (Pi.single i 1))) x with hB
    have hBi : ∀ j, Integrable (B j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
      hSI.bdd_mul (((DL1_lipschitz_cut (hab j)).continuous.measurable.comp_aemeasurable
        hum).aestronglyMeasurable) (c := 1) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, DL1_up, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
          exact DL1_cut_le_one _ _ _)
    have hle : ∀ j : ℕ, ∫ x in (Ω : Set (Fin n → ℝ)), B j x ≤
        ∫ᵛ x, DL1_up k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α := by
      intro j
      obtain ⟨-, hIS, hE⟩ := DL1_ramp_action hP.1 α hαd hαw hk le_rfl
        (DL1_lipschitz_cut (hab j)) hψ hψc hψs
      have h' : DL1_up k (k / ((j : ℝ) + 2)) = DL1_cut (k - k / ((j : ℝ) + 2)) k := rfl
      rw [h', hE]
      refine integral_mono_ae (hBi j) hIS ?_
      filter_upwards [hpos, DL1_grad_zero_level hP.1 (k - k / ((j : ℝ) + 2)),
        DL1_grad_zero_level hP.1 k] with x hx0 h1 h2
      by_cases hx : |u x| < k
      · simp only [hB]
        rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
          Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx), h']
        have hA : 0 ≤ deriv (DL1_cut (k - k / ((j : ℝ) + 2)) k) (u x) * ψ x *
            dot (a x (G x)) (G x) := by
          by_cases hG : G x = 0
          · simp [hG, dot]
          · have e1 : u x ≠ k - k / ((j : ℝ) + 2) := fun h => hG (h1 h)
            have e2 : u x ≠ k := fun h => hG (h2 h)
            have hd := (DL1_hasDerivAt_cut (hab j) e1 e2).deriv
            have hd0 : 0 ≤ deriv (DL1_cut (k - k / ((j : ℝ) + 2)) k) (u x) := by
              rw [hd]
              split_ifs
              · exact inv_nonneg.2 (by linarith [hε0 j])
              · exact le_rfl
            exact mul_nonneg (mul_nonneg hd0 (hψ0 x)) hx0
        linarith
      · simp only [hB]
        rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
          Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), mul_zero]
    have hB0 : Tendsto (fun j : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)), B j x) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ω : Set (Fin n → ℝ))) (F := B) (f := fun _ => (0 : ℝ))
        (fun x => ‖{x | |u x| < k}.indicator (fun x => dot (a x (G x))
          (fun i => fderiv ℝ ψ x (Pi.single i 1))) x‖) (fun j => (hBi j).aestronglyMeasurable)
        hSI.norm (fun j => Eventually.of_forall fun x => by
          simp only [hB]
          rw [norm_mul, Real.norm_eq_abs, DL1_up, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (DL1_cut_le_one _ _ _))
        (Eventually.of_forall fun x => by
          by_cases hx : |u x| < k
          · have hev : ∀ᶠ j : ℕ in atTop, k / ((j : ℝ) + 2) < k - u x :=
              hεlim.eventually (gt_mem_nhds (by linarith [(abs_lt.1 hx).2]))
            refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
            simp only [hB]
            rw [DL1_up, DL1_cut_of_le (hab j) (by linarith), zero_mul]
          · refine DL1_tendsto_of_eq fun j => ?_
            simp only [hB]
            rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), mul_zero])
      rwa [integral_zero] at h
    exact le_of_tendsto_of_tendsto' hB0 (hF α) hle

/-- On `{U ≤ -k}`: for every smooth test `ψ`,
`∫_{U ≤ -k} ψ dα = ∫_{U ≤ -k} ψ dμd - ∫ ψ dμm - ∫_{u ≤ -k} a(x,G)·Dψ`, and `∫_{U ≤ -k} ψ dα ≤ 0`
when `ψ ≥ 0` (the lower ramps; mirror of `DL1_up_identity`). -/
theorem DL1_down_identity {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)))
    (hSI : Integrable ({x | |u x| < k}.indicator (fun x => dot (a x (G x))
      (fun i => fderiv ℝ ψ x (Pi.single i 1)))) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)}.indicator
        (fun x => ψ (x : Fin n → ℝ)) x ∂<•α =
      (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤
        ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd) -
        (∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) -
        ∫ x in (Ω : Set (Fin n → ℝ)), {x | u x ≤ -k}.indicator
          (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
    ((∀ x, 0 ≤ ψ x) →
      ∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤
        ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•α ≤ 0) := by
  obtain ⟨hε0, hεk, hεlim⟩ := DL1_eps hk
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) := hP.1.1
  have hU : Measurable U := hP.1.2.2.1
  obtain ⟨Cψ, hψC, -⟩ := DL1_bounds hψ hψc
  have hpos : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ dot (a x (G x)) (G x) := by
    filter_upwards [hcoer] with x hx
    exact (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) p)).trans (hx (G x))
  have hab : ∀ j : ℕ, k - k / ((j : ℝ) + 2) < k := fun j => by linarith [hε0 j]
  have hL : ∀ j : ℕ, ∃ K : NNReal, LipschitzWith K (DL1_down k (k / ((j : ℝ) + 2))) :=
    fun j => ⟨_, (DL1_lipschitz_cut (hab j)).comp LipschitzWith.id.neg⟩
  have hM : ∀ j : ℕ, ∀ t : ℝ, k ≤ t → DL1_down k (k / ((j : ℝ) + 2)) t =
      DL1_down k (k / ((j : ℝ) + 2)) k := fun j t ht => by
    rw [DL1_down, DL1_down, DL1_cut_of_le (hab j) (by linarith [hεk j]),
      DL1_cut_of_le (hab j) (by linarith [hεk j])]
  have hm : ∀ j : ℕ, ∀ t : ℝ, t ≤ -k → DL1_down k (k / ((j : ℝ) + 2)) t =
      DL1_down k (k / ((j : ℝ) + 2)) (-k) := fun j t ht => by
    rw [DL1_down, DL1_down, DL1_cut_of_ge (hab j) (by linarith),
      DL1_cut_of_ge (hab j) (by linarith)]
  have hk1 : ∀ j : ℕ, DL1_down k (k / ((j : ℝ) + 2)) (-k) = 1 := fun j => by
    rw [DL1_down, neg_neg, DL1_cut_of_ge (hab j) le_rfl]
  have hk0 : ∀ j : ℕ, DL1_down k (k / ((j : ℝ) + 2)) k = 0 := fun j => by
    rw [DL1_down, DL1_cut_of_le (hab j) (by linarith [hεk j])]
  have hF : ∀ ν' : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      Tendsto (fun j : ℕ => ∫ᵛ x, DL1_down k (k / ((j : ℝ) + 2))
        ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•ν')
        atTop (𝓝 (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤
          ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•ν')) := by
    intro ν'
    refine DL1_tendsto_vint ν' (fun j => ?_) (C := Cψ) (fun j x => ?_) (fun x => ?_)
    · obtain ⟨K, hK⟩ := hL j
      exact (hK.continuous.measurable.comp (DL1_measurable_clamp hU k)).mul
        (hψ.continuous.measurable.comp measurable_subtype_coe)
    · rw [abs_mul, DL1_down, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (DL1_cut_le_one _ _ _)).trans (hψC x)
    · have := DL1_lim_down hk (U (x : Fin n → ℝ)) (ψ x)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      exact this
  constructor
  · -- the identity
    have hstep : ∀ j : ℕ,
        ∫ᵛ x, DL1_down k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α =
        (∫ᵛ x, DL1_down k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•μd) +
          (-(∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ x in (Ω : Set (Fin n → ℝ)), {x | u x ≤ -k}.indicator
            (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) := by
      intro j
      obtain ⟨K, hK⟩ := hL j
      have h := DL1_ramp_identity hP hk α hαd hαw hK (hM j) (hm j) hψ hψc hψs
      have hT : (∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ |u x|}.indicator
          (fun x => DL1_down k (k / ((j : ℝ) + 2)) (u x) *
            dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) =
          ∫ x in (Ω : Set (Fin n → ℝ)), {x | u x ≤ -k}.indicator
            (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases h1 : u x ≤ -k
        · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |u x|} from by
              change k ≤ |u x|
              rw [abs_of_neg (by linarith)]
              linarith),
            Set.indicator_of_mem (show x ∈ {x | u x ≤ -k} from h1), DL1_down,
            DL1_cut_of_ge (hab j) (by linarith), one_mul]
        · rw [Set.indicator_of_notMem (show x ∉ {x | u x ≤ -k} from h1)]
          by_cases h2 : k ≤ |u x|
          · rw [Set.indicator_of_mem (show x ∈ {x | k ≤ |u x|} from h2), DL1_down,
              DL1_cut_of_le (hab j) (by
                rcases le_abs'.1 h2 with h3 | h3
                · exact absurd h3 h1
                · linarith [hεk j]), zero_mul]
          · rw [Set.indicator_of_notMem (show x ∉ {x | k ≤ |u x|} from h2)]
      rw [hk1, hk0, hT] at h
      rw [h]
      ring
    have h1 := (hF α).congr hstep
    have h2 := (hF μd).add_const (-(∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure
      ↥(Problem.dirichlet.carrier Ω))) - ∫ x in (Ω : Set (Fin n → ℝ)), {x | u x ≤ -k}.indicator
        (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x)
    rw [tendsto_nhds_unique h1 h2]
    ring
  · -- the sign
    intro hψ0
    set B : ℕ → (Fin n → ℝ) → ℝ := fun j x => DL1_down k (k / ((j : ℝ) + 2)) (u x) *
      {x | |u x| < k}.indicator (fun x => dot (a x (G x))
        (fun i => fderiv ℝ ψ x (Pi.single i 1))) x with hB
    have hBi : ∀ j, Integrable (B j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
      obtain ⟨K, hK⟩ := hL j
      exact hSI.bdd_mul ((hK.continuous.measurable.comp_aemeasurable
        hum).aestronglyMeasurable) (c := 1) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, DL1_down, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
          exact DL1_cut_le_one _ _ _)
    have hle : ∀ j : ℕ, ∫ᵛ x, DL1_down k (k / ((j : ℝ) + 2)) ((max ((-k : ℝ) : EReal)
          (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•α ≤
        ∫ x in (Ω : Set (Fin n → ℝ)), B j x := by
      intro j
      obtain ⟨K, hK⟩ := hL j
      obtain ⟨-, hIS, hE⟩ := DL1_ramp_action hP.1 α hαd hαw hk le_rfl hK hψ hψc hψs
      rw [hE]
      refine integral_mono_ae hIS (hBi j) ?_
      filter_upwards [hpos, DL1_grad_zero_level hP.1 (-(k - k / ((j : ℝ) + 2))),
        DL1_grad_zero_level hP.1 (-k)] with x hx0 h1 h2
      by_cases hx : |u x| < k
      · simp only [hB]
        rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
          Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
        have hA : deriv (DL1_down k (k / ((j : ℝ) + 2))) (u x) * ψ x *
            dot (a x (G x)) (G x) ≤ 0 := by
          by_cases hG : G x = 0
          · simp [hG, dot]
          · have e1 : -u x ≠ k - k / ((j : ℝ) + 2) := fun h => hG (h1 (by linarith))
            have e2 : -u x ≠ k := fun h => hG (h2 (by linarith))
            have hd : HasDerivAt (DL1_down k (k / ((j : ℝ) + 2)))
                ((if k - k / ((j : ℝ) + 2) < -u x ∧ -u x < k then
                  (k - (k - k / ((j : ℝ) + 2)))⁻¹ else 0) * -1) (u x) :=
              (DL1_hasDerivAt_cut (hab j) e1 e2).comp (u x) (hasDerivAt_neg (u x))
            have hd0 : deriv (DL1_down k (k / ((j : ℝ) + 2))) (u x) ≤ 0 := by
              rw [hd.deriv]
              split_ifs
              · have : 0 ≤ (k - (k - k / ((j : ℝ) + 2)))⁻¹ :=
                  inv_nonneg.2 (by linarith [hε0 j])
                linarith
              · simp
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd0 (hψ0 x)) hx0
        linarith
      · simp only [hB]
        rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
          Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), mul_zero]
    have hB0 : Tendsto (fun j : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)), B j x) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ω : Set (Fin n → ℝ))) (F := B) (f := fun _ => (0 : ℝ))
        (fun x => ‖{x | |u x| < k}.indicator (fun x => dot (a x (G x))
          (fun i => fderiv ℝ ψ x (Pi.single i 1))) x‖) (fun j => (hBi j).aestronglyMeasurable)
        hSI.norm (fun j => Eventually.of_forall fun x => by
          simp only [hB]
          rw [norm_mul, Real.norm_eq_abs, DL1_down, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (DL1_cut_le_one _ _ _))
        (Eventually.of_forall fun x => by
          by_cases hx : |u x| < k
          · have hev : ∀ᶠ j : ℕ in atTop, k / ((j : ℝ) + 2) < k + u x :=
              hεlim.eventually (gt_mem_nhds (by linarith [(abs_lt.1 hx).1]))
            refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
            simp only [hB]
            rw [DL1_down, DL1_cut_of_le (hab j) (by linarith), zero_mul]
          · refine DL1_tendsto_of_eq fun j => ?_
            simp only [hB]
            rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), mul_zero])
      rwa [integral_zero] at h
    exact le_of_tendsto_of_tendsto' (hF α) hB0 hle

/-- A finite signed measure vanishes on a measurable set of zero total variation. -/
theorem DL1_apply_eq_zero {X : Type*} [MeasurableSpace X] (s : SignedMeasure X) {A : Set X}
    (hA : MeasurableSet A) (h : s.totalVariation A = 0) : s A = 0 := by
  have hs : s = s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition.symm
  rw [SignedMeasure.totalVariation, add_apply] at h
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  rw [hs, sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def, h1, h2,
    ENNReal.toReal_zero, sub_zero]

theorem DL1_clamp_of_ge {m : ℝ} (hm : 0 < m) {e : EReal} (he : (m : EReal) ≤ e) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) e)).toReal = m := by
  rw [min_eq_left he, max_eq_right (EReal.coe_le_coe_iff.2 (by linarith : -m ≤ m)),
    EReal.toReal_coe]

theorem DL1_clamp_of_le {m : ℝ} (hm : 0 < m) {e : EReal} (he : e ≤ ((-m : ℝ) : EReal)) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) e)).toReal = -m := by
  rw [min_eq_right (he.trans (EReal.coe_le_coe_iff.2 (by linarith : -m ≤ m))), max_eq_left he,
    EReal.toReal_coe]

/-- Splitting a signed integral of `h(T_k U)` along `{U ≥ k}`, `{U ≤ -k}`, `{-k < U < k}`. -/
theorem DL1_vint_split {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {U : (Fin n → ℝ) → EReal} (hU : Measurable U)
    (ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) {k : ℝ} (hk : 0 < k) {h : ℝ → ℝ}
    {K : NNReal} (hh : LipschitzWith K h) :
    ∫ᵛ x, h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) ∂<•ν =
      h k * ν {x | (k : EReal) ≤ U (x : Fin n → ℝ)} +
        h (-k) * ν {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} +
        ∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
          U (x : Fin n → ℝ) < (k : EReal)}.indicator
          (fun x => h ((max ((-k : ℝ) : EReal) (min (k : EReal)
            (U (x : Fin n → ℝ)))).toReal)) x ∂<•ν := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hUX : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => U (x : Fin n → ℝ)) :=
    hU.comp measurable_subtype_coe
  have mS0 : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} :=
    (measurableSet_lt measurable_const hUX).inter (measurableSet_lt hUX measurable_const)
  have mSup : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) ≤ U (x : Fin n → ℝ)} := measurableSet_le measurable_const hUX
  have mSdn : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} := measurableSet_le hUX measurable_const
  have hB : ∀ t : ℝ, |t| ≤ k → |h t| ≤ |h 0| + K * k := by
    intro t ht
    have h1 := hh.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : |h t| ≤ |h 0| + |h t - h 0| := by
      have := abs_add_le (h 0) (h t - h 0)
      rwa [add_sub_cancel] at this
    nlinarith [K.coe_nonneg]
  have hm : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) =>
      h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal)) :=
    hh.continuous.measurable.comp (DL1_measurable_clamp hU k)
  have hi1 : ν.Integrable ({x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator fun _ => h k) :=
    show Integrable _ ν.variation from (integrable_const _).indicator mSup
  have hi2 : ν.Integrable ({x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)}.indicator fun _ => h (-k)) :=
    show Integrable _ ν.variation from (integrable_const _).indicator mSdn
  have hi3 : ν.Integrable ({x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)}.indicator
      (fun x => h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal))) := by
    refine show Integrable _ ν.variation from
      ((integrable_const (|h 0| + K * k)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)).indicator mS0
    rw [Real.norm_eq_abs]
    exact hB _ (DL1_abs_clamp_le hk _)
  have hpt : (fun x : ↥(Problem.dirichlet.carrier Ω) =>
      h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal)) =
      fun x => ({x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator
        (fun _ => h k) x + {x : ↥(Problem.dirichlet.carrier Ω) |
          U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)}.indicator (fun _ => h (-k)) x) +
        {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
          U (x : Fin n → ℝ) < (k : EReal)}.indicator
          (fun x => h ((max ((-k : ℝ) : EReal) (min (k : EReal)
            (U (x : Fin n → ℝ)))).toReal)) x := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h1 : (k : EReal) ≤ U (x : Fin n → ℝ)
    · have h2 : ¬ U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal) := fun h2 => by
        have := EReal.coe_le_coe_iff.1 (h1.trans h2)
        linarith
      have h3 : ¬ (((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)) :=
        fun h3 => absurd h3.2 (not_lt.2 h1)
      simp only [h1, h2, h3, ↓reduceIte, add_zero, DL1_clamp_of_ge hk h1]
    · by_cases h2 : U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)
      · have h3 : ¬ (((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
            U (x : Fin n → ℝ) < (k : EReal)) := fun h3 => absurd h3.1 (not_lt.2 h2)
        simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add, DL1_clamp_of_le hk h2]
      · have h3 : ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal) :=
          ⟨not_le.1 h2, not_le.1 h1⟩
        simp only [h1, h2, h3, and_self, ↓reduceIte, zero_add]
  have hi12 : ν.Integrable (fun x => {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator (fun _ => h k) x +
      {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)}.indicator
        (fun _ => h (-k)) x) := hi1.add hi2
  conv_lhs => rw [hpt]
  rw [VectorMeasure.integral_fun_add hi12 hi3,
    VectorMeasure.integral_fun_add hi1 hi2, VectorMeasure.integral_indicator_const _ mSup,
    VectorMeasure.integral_indicator_const _ mSdn]
  simp [mul_comm]

end PLaplace.DMOP
