/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Poincare
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit

/-! # Def DMOP: Sobolev Consequence -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]
  {v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}

local notation "μ[" U "]" => volume.restrict (U : Set (Fin n → ℝ))

private theorem eventually_lt_truncationHeight (t : ℝ) :
    ∀ᶠ j : ℕ in atTop, |t| < (j : ℝ) + 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop |t|)]
    with j hj
  change |t| < (j : ℝ) at hj
  linarith

private theorem gradient_eq_of_truncations
    (hG : ∀ (k : ℝ) (hk : 0 < k), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[μ[Ω]] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[μ[Ω]] {x | |v x| < k}.indicator G)
    (hH : ∀ (k : ℝ) (hk : 0 < k), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[μ[Ω]] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[μ[Ω]] {x | |v x| < k}.indicator H) :
    G =ᵐ[μ[Ω]] H := by
  have heq : ∀ j : ℕ, {x | |v x| < (j : ℝ) + 1}.indicator G =ᵐ[μ[Ω]]
      {x | |v x| < (j : ℝ) + 1}.indicator H := by
    intro j
    have hj : 0 < (j : ℝ) + 1 := by positivity
    obtain ⟨w, -, hwv, hwg⟩ := hG _ hj
    obtain ⟨z, -, hzv, hzg⟩ := hH _ hj
    exact hwg.symm.trans ((sobolev_ofLp_grad_ae_eq (hwv.trans hzv.symm)).trans hzg)
  filter_upwards [ae_all_iff.2 heq] with x hx
  obtain ⟨j, hj⟩ := (eventually_lt_truncationHeight (v x)).exists
  simpa only [Set.indicator_of_mem (show x ∈ {y | |v y| < (j : ℝ) + 1} from hj)] using hx j

omit [Fact (1 ≤ p)] in
private theorem memLp_gradient_of_moments (hp : 2 < p) (hpn : p < n) {s : ℝ}
    (hss : s < sStar n p hp hpn)
    (hm : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q) μ[Ω])
    (hG : AEStronglyMeasurable (fun x => WithLp.toLp 2 (G x)) μ[Ω])
    [IsFiniteMeasure μ[Ω]] :
    MemLp (fun x => WithLp.toLp 2 (G x)) (ENNReal.ofReal s) μ[Ω] := by
  have hp₁ : 0 < p - 1 := by linarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  let t : ℝ := max s (p - 1)
  have ht : t < sStar n p hp hpn :=
    max_lt hss (sStar_spec n p hp hpn).1
  have hq₁ : 1 ≤ t / (p - 1) := (le_div_iff₀ hp₁).2 (by simp [t])
  have hq : t / (p - 1) < (n : ℝ) / ((n : ℝ) - 1) := by
    apply (div_lt_iff₀ hp₁).2
    simpa only [sStar, div_mul_eq_mul_div, mul_comm (p - 1)] using ht
  have hd : ENNReal.ofReal t / ENNReal.ofReal (p - 1) = ENNReal.ofReal (t / (p - 1)) :=
    (ENNReal.ofReal_div_of_pos hp₁).symm
  have hg : MemLp (fun x => WithLp.toLp 2 (G x)) (ENNReal.ofReal t) μ[Ω] := by
    apply (memLp_norm_rpow_iff hG (ENNReal.ofReal_pos.2 hp₁).ne' ENNReal.ofReal_ne_top).1
    rw [hd, ENNReal.toReal_ofReal hp₁.le]
    simpa only [norm_toLp_eq_len] using hm _ hq₁ hq
  exact hg.mono_exponent (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- `def:DMOP#sobolev-consequence`. For every `1 ≤ s < s*`, a DMOP solution
belongs to `W₀^{1,s}(Ω)`, its generalized gradient is its distributional gradient, and its
positive real truncations converge strongly in `W₀^{1,s}(Ω)` as the height tends to infinity.
The truncation identities specify which representatives `G` describe the generalized gradient. -/
theorem def_DMOP.sobolev_consequence
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ)
    (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ∀ (k : ℝ) (hk : 0 < k), ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[μ[Ω]] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[μ[Ω]] {x | |v x| < k}.indicator G)
    (s : ℝ) [Fact (1 ≤ s)] (hss : s < sStar n p hp hpn) :
    ∃ w : zeroTraceSubspace Ω s,
      (w : SobolevSpace Ω s).value =ᵐ[μ[Ω]] v ∧
      HasWeakGradient Ω v G ∧
      (∀ (k : ℝ) (hk : 0 < k), ∃ z : zeroTraceSubspace Ω s,
        IsTruncationOf k hk (w : SobolevSpace Ω s) (z : SobolevSpace Ω s)) ∧
      ∀ z : ℝ → zeroTraceSubspace Ω s,
        (∀ (k : ℝ) (hk : 0 < k),
          IsTruncationOf k hk (w : SobolevSpace Ω s) (z k : SobolevSpace Ω s)) →
        Tendsto z atTop (𝓝 w) := by
  obtain ⟨-, -, -, G₀, -, -, -, -, hG₀, hmoment, -⟩ := hv
  have hGG₀ := gradient_eq_of_truncations hG hG₀
  have hs : s ≤ p := (hss.trans (sStar_spec n p hp hpn).2).le
  let : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let g : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun x => WithLp.toLp 2 (G x)
  have htrunc (k : ℝ) (hk : 0 < k) : ∃ z : zeroTraceSubspace Ω s,
      (z : SobolevSpace Ω s).value =ᵐ[μ[Ω]] (fun x => trunc k hk (v x)) ∧
      (z : SobolevSpace Ω s).grad =ᵐ[μ[Ω]] (fun x => if |v x| < k then g x else 0) := by
    obtain ⟨u, hu, huv, hug⟩ := hG k hk
    obtain ⟨z, hz, hzv, hzg⟩ := DMOP.DE1_zeroTrace_lower hΩb hs u hu
    refine ⟨⟨z, hz⟩, hzv.trans huv, ?_⟩
    filter_upwards [hzg, hug] with x hxz hxu
    rw [hxz]
    apply WithLp.ofLp_injective
    by_cases h : |v x| < k
    · simp only [Set.indicator_of_mem (show x ∈ {y | |v y| < k} from h)] at hxu
      simpa only [ite_eq_left h, g, WithLp.ofLp_toLp] using hxu
    · simpa only [ite_eq_right h, WithLp.ofLp_zero,
        Set.indicator_of_notMem (show x ∉ {y | |v y| < k} from h)] using hxu
  let k : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hk (j : ℕ) : 0 < k j := by dsimp [k]; positivity
  choose z hzv hzg using fun j => htrunc (k j) (hk j)
  have hvalEv : ∀ᵐ x ∂μ[Ω],
      ∀ᶠ j in atTop, v x = (z j : SobolevSpace Ω s).value x := by
    filter_upwards [ae_all_iff.2 hzv] with x hx
    filter_upwards [eventually_lt_truncationHeight (v x)] with j hj
    exact ((hx j).trans (T6_trunc_eq_self (k j) (hk j) hj.le)).symm
  have hgradEv : ∀ᵐ x ∂μ[Ω],
      ∀ᶠ j in atTop, g x = (z j : SobolevSpace Ω s).grad x := by
    filter_upwards [ae_all_iff.2 hzg] with x hx
    filter_upwards [eventually_lt_truncationHeight (v x)] with j hj
    exact ((hx j).trans (ite_eq_left hj)).symm
  have hgmeas : AEStronglyMeasurable g μ[Ω] :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => Lp.aestronglyMeasurable
      (z j : SobolevSpace Ω s).grad) (hgradEv.mono fun _ hx => tendsto_const_nhds.congr' hx)
  have hg := memLp_gradient_of_moments hp hpn hss
    (fun q hq₁ hq => (hmoment q hq₁ hq).ae_eq
      (hGG₀.symm.mono fun _ hx => congrArg (fun y => len y ^ (p - 1)) hx)) hgmeas
  have hgrad : Tendsto (fun j => (z j : SobolevSpace Ω s).grad) atTop (𝓝 (hg.toLp g)) := by
    refine T6_tendsto_Lp_of_dominated ENNReal.ofReal_ne_top _ _ (Eventually.of_forall fun j =>
        ?_) ?_
    · filter_upwards [hzg j, hg.coeFn_toLp] with x hz' hg'
      rw [hz', hg']
      exact T6_norm_ite_sub_le _ _
    · filter_upwards [hgradEv, hg.coeFn_toLp] with x hx hg'
      rw [hg']
      exact tendsto_const_nhds.congr' hx
  obtain ⟨c, hc, hP⟩ := eq_poincare Ω hΩb hΩc hΩL s
  have hnorm (u : zeroTraceSubspace Ω s) :
      ‖u‖ ≤ (c + 1) * ‖(u : SobolevSpace Ω s).grad‖ := by
    have h := (hP p hp hpn hs).1 _ u.property
    have hle : ‖(u : SobolevSpace Ω s).value‖ ≤ c * ‖(u : SobolevSpace Ω s).grad‖ := by
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (show 0 ≤ c by linarith),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h
    calc ‖u‖ ≤ ‖(u : SobolevSpace Ω s).value‖ + ‖(u : SobolevSpace Ω s).grad‖ :=
          sobolev_norm_le_add _
      _ ≤ c * ‖(u : SobolevSpace Ω s).grad‖ + ‖(u : SobolevSpace Ω s).grad‖ :=
          add_le_add hle le_rfl
      _ = _ := by ring
  have hzC : CauchySeq z := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hc' : 0 < c + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hgrad.cauchySeq)
      (ε / (c + 1)) (div_pos hε hc')
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i hi j hj
    rw [dist_eq_norm, lt_div_iff₀ hc', mul_comm] at h
    rw [dist_eq_norm]
    exact (hnorm (z i - z j)).trans_lt h
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hzC
  have hwS : Tendsto (fun j => (z j : SobolevSpace Ω s)) atTop (𝓝 (w : SobolevSpace Ω s)) :=
    (continuous_subtype_val.tendsto w).comp hw
  have hwgrad := (continuous_sobolev_grad.tendsto (w : SobolevSpace Ω s)).comp hwS
  have hweq : (w : SobolevSpace Ω s).grad = hg.toLp g := tendsto_nhds_unique hwgrad hgrad
  have hwg : (w : SobolevSpace Ω s).grad =ᵐ[μ[Ω]] g := hweq ▸ hg.coeFn_toLp
  obtain ⟨σ, hσ, hσval⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      ((continuous_sobolev_value.tendsto (w : SobolevSpace Ω s)).comp hwS)).exists_seq_tendsto_ae
  have hwv : (w : SobolevSpace Ω s).value =ᵐ[μ[Ω]] v := by
    filter_upwards [hvalEv, hσval] with x hx hσx
    exact tendsto_nhds_unique hσx (tendsto_const_nhds.congr' (hσ.tendsto_atTop.eventually hx))
  have hwG : (fun x => WithLp.ofLp ((w : SobolevSpace Ω s).grad x)) =ᵐ[μ[Ω]] G :=
    hwg.mono fun x hx => congrArg (WithLp.ofLp (p := 2)) hx
  refine ⟨w, hwv, hasWeakGradient_congr_ae (w : SobolevSpace Ω s).2 hwv hwG, ?_, ?_⟩
  · intro j hj
    obtain ⟨u, huv, hug⟩ := htrunc j hj
    refine ⟨u, ?_, ?_⟩
    · filter_upwards [hwv, huv] with x hx hu
      rw [hu, hx]
    · filter_upwards [hwv, hwg, hug] with x hx hg' hu
      rw [hu, hx, hg']
  · intro u hu
    rw [tendsto_subtype_rng]
    exact tendsto_truncW (w : SobolevSpace Ω s) (fun j => (u j : SobolevSpace Ω s)) hu

end PLaplace.Paper
