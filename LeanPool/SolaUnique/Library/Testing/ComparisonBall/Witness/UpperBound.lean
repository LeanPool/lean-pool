/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.InteriorBounds
public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.BandEnergy

/-!
# The upper bound for the comparison witness

The zero-trace exterior maximum argument and the interior estimates give
the global pointwise upper bound on the ball.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### The upper bound -/

/-- The zero-trace exterior maximum argument: if `u ≤ M` a.e. on the shell
`3R/2 < |y - x₀| < 2R`, then `u ≤ M` a.e. on `|y - x₀| > 7R/4`. Test the product identity with
the ramp `(min(u, 2M) - M)₊` and `φ = 1 - ψ`, `ψ` a radial cutoff equal to `1` on `B̄(x₀, 13R/8)`
and to `0` off `B(x₀, 7R/4)`: the right side vanishes (`φ = 0` on the support of `μ`), the
cross term vanishes (`Dψ` lives in the shell), so `G = 0` on `{M < u < 2M, φ > 0}`; the
zero-trace function `(min(u, 2M) - M)₊ φ` then has zero gradient and vanishes by Poincaré. -/
theorem KB2_exterior (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν)
    (hΛ : 0 < Λ) (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (hb : Positive.StructureOn (euclidBall x₀ (4 * R)) p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hfin : IsFiniteMeasure μ)
    (hsupp : μ.support ⊆ {y | (y : Fin n → ℝ) ∈ euclidBall x₀ R})
    (hn2 : 2 ≤ n) (hp1 : 1 < p)
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet (euclidBall x₀ (4 * R))
      (KB2_isBounded_ball rfl) μ.toSignedMeasure μd μp μm)
    (hT : DMOP.IsTail hn2 (euclidBall x₀ (4 * R)) (KB2_isBounded_ball rfl) p hp1 b μd μp μm u G U)
    {M : ℝ} (hM : 0 < M)
    (hshell : ∀ᵐ y ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      3 * R / 2 < len (y - x₀) → len (y - x₀) < 2 * R → u y ≤ M) :
    ∀ᵐ y ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      7 * R / 4 < len (y - x₀) → u y ≤ M := by
  have hΩb : Bornology.IsBounded (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) := KB2_isBounded_ball rfl
  have hΩv : volume (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩv
  have hpf : 1 ≤ p := Fact.out
  have h2M : 0 < 2 * M := by linarith
  obtain ⟨hnnu, hμm, hprod⟩ := DMOP.nonneg_product_on_ball hn2 _ (KB2_isBounded_ball rfl) p hp1
    hpn.le x₀ (4 * R) (by linarith) rfl b ν Λ (fun _ => 0) hb.2.1 hν hΛ MemLp.zero'
    (KB2_field hb hm) ⟨μ, hfin⟩ μd μp μm hd hT
  obtain ⟨E, hE, hEpol, hEp⟩ := hd.2.2.2.1
  obtain ⟨hμp, hμd⟩ := KB2_split μ μd μp μm hd.1 hμm hE (hd.2.1 E hE hEpol) hEp
  have hvi : ∀ f : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) → ℝ,
      ∫ᵛ x, f x ∂<•μd = ∫ x, f x ∂(μ.restrict Eᶜ) := fun f => by
    rw [hμd]
    exact VectorMeasure.integral_toSignedMeasure
  -- The cutoff.
  have ha0 : (0 : ℝ) ≤ 13 * R / 8 := by positivity
  have hab : 13 * R / 8 < 7 * R / 4 := by linarith
  have hψc := KB2_bump_contDiff x₀ (13 * R / 8) (7 * R / 4)
  have hψcs := KB2_bump_hasCompactSupport x₀ ha0 hab
  have hψs : tsupport (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) ⊆
      (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) :=
    (KB2_tsupport_bump x₀ ha0 hab).trans fun y (hy : len (y - x₀) ≤ 7 * R / 4) =>
      show len (y - x₀) < 4 * R by linarith
  have hφS : ∀ (s : ℝ) (hs : 1 ≤ s), MemSobolev (euclidBall x₀ (4 * R)) s hs
      (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y)
      (fun y => (0 : Fin n → ℝ) -
        fun i => fderiv ℝ (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) y (Pi.single i 1)) :=
    fun s hs => ⟨(memLp_const 1).sub (hψc.continuous.memLp_of_hasCompactSupport hψcs),
      (memLp_const (0 : Fin n → ℝ)).sub
        ((KB2_grad_smooth hψc hψcs).1.memLp_of_hasCompactSupport (KB2_grad_smooth hψc hψcs).2),
      PLaplace.hasWeakGradient_sub (KB2_hasWeakGradient_const 1)
          (PLaplace.hasWeakGradient_of_contDiff hψc)⟩
  have hφb : MemLp (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y) ⊤
      (volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) :=
    (memLp_top_const 1).sub (hψc.continuous.memLp_of_hasCompactSupport hψcs)
  have hφ0 : ∀ y, 0 ≤ 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y := fun y =>
    sub_nonneg.2 (KB2_bump_le_one _ _ _ _)
  have hφ1 : ∀ y, 7 * R / 4 ≤ len (y - x₀) → 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y = 1 :=
    fun y hy => by rw [KB2_bump_of_ge ha0 hab hy, sub_zero]
  have hφz : ∀ y, len (y - x₀) ≤ 13 * R / 8 → 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y = 0 :=
    fun y hy => by rw [KB2_bump_of_le ha0 hab hy, sub_self]
  have hGφ0 : ∀ y, (len (y - x₀) < 13 * R / 8 ∨ 7 * R / 4 < len (y - x₀)) →
      ((0 : Fin n → ℝ) - fun i => fderiv ℝ (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) y
        (Pi.single i 1)) = 0 := fun y hy => by
    funext i
    simp [KB2_fderiv_bump ha0 hab hy i]
  -- The zero-trace element `(min(u, 2M) - M)₊ φ`.
  obtain ⟨v2, hv20, hv2v, hv2g, -⟩ := hT.1.2.2.2.2 (2 * M) h2M
  obtain ⟨v1, hv10, hv1v, -, -⟩ := hT.1.2.2.2.2 M hM
  obtain ⟨z, hz0, hzv⟩ := KB2_mem_zero_comp_mul hΩv v2 (KB2_ramp_lipschitz M) (B := M)
    (fun t => by rw [abs_of_nonneg (KB2_ramp_nonneg hM.le t)]; exact KB2_ramp_le M t) hψc hψcs hψs
  have hZ0 : v2 - v1 - z ∈ zeroTraceSubspace (euclidBall x₀ (4 * R)) p :=
    sub_mem (sub_mem hv20 hv10) hz0
  have hZv : (v2 - v1 - z).value =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      fun x => KB2_ramp M (u x) * (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y) x := by
    have hsub : (v2 - v1 - z).value = v2.value - v1.value - z.value := rfl
    filter_upwards [hv2v, hv1v, hnnu, hzv, Lp.coeFn_sub (v2.value - v1.value) z.value,
      Lp.coeFn_sub v2.value v1.value] with x h1 h2 h3 h4 h5 h6
    rw [hsub, h5, Pi.sub_apply, h6, Pi.sub_apply, h4, h1, h2, KB2_ramp_trunc hM h2M h3,
      KB2_ramp_trunc_eq hM h2M]
    ring
  -- The product identity.
  obtain ⟨hI1, -, -, -, hId⟩ := hprod ((n : ℝ) + 1) (by linarith)
    (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y)
    (fun y => (0 : Fin n → ℝ) -
      fun i => fderiv ℝ (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) y (Pi.single i 1))
    (KB2_ramp M) (2 * M) h2M (hφS _ _) hφb (continuous_const.sub hψc.continuous).continuousOn
    ⟨1, KB2_ramp_lipschitz M⟩
    (fun t ht => by rw [KB2_ramp_of_ge hM.le ht, KB2_ramp_of_ge hM.le le_rfl])
    (fun t ht => by rw [KB2_ramp_of_le hM.le (by linarith), KB2_ramp_of_le hM.le (by linarith)])
    ⟨_, hZ0, hZv⟩
  -- The right side vanishes: `φ = 0` on the support of `μ`.
  have hφμ : ∀ᵐ y : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) ∂μ,
      1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) (y : Fin n → ℝ) = 0 := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    exact hφz _ (le_of_lt ((show len ((y : Fin n → ℝ) - x₀) < R from hsupp hy).trans
      (by linarith)))
  have e1 : ∀ (s : Set ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
      (g : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) → ℝ),
      ∫ x, g x * (1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) (x : Fin n → ℝ)) ∂(μ.restrict s) = 0 :=
    fun s g => integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_of_ae hφμ] with y hy
      rw [Pi.zero_apply, hy, mul_zero])
  have e2 : ∀ (s : Set ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R)))),
      ∫ x, (1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) (x : Fin n → ℝ)) ∂(μ.restrict s) = 0 :=
    fun s => integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_of_ae hφμ] with y hy
      rw [Pi.zero_apply, hy])
  rw [hvi, hμp, e1, e2, mul_zero, add_zero] at hId
  -- The cross term vanishes: `Dψ` lives in the shell, where the ramp of `u` is zero.
  have hsec : ∫ x in (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), KB2_ramp M (u x) *
      dot (b x (G x)) ((fun y => (0 : Fin n → ℝ) -
        fun i => fderiv ℝ (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) y (Pi.single i 1)) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hshell] with x h1
    rw [Pi.zero_apply]
    by_cases hx : len (x - x₀) < 13 * R / 8 ∨ 7 * R / 4 < len (x - x₀)
    · rw [hGφ0 x hx]
      simp [dot]
    · rw [not_or, not_lt, not_lt] at hx
      rw [KB2_ramp_of_le hM.le (h1 (by linarith [hx.1]) (by linarith [hx.2])), zero_mul]
  rw [hsec, add_zero] at hId
  -- Hence `G = 0` where `M < u < 2M` and `φ ≠ 0`.
  have hFnn : 0 ≤ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      fun x => deriv (KB2_ramp M) (u x) * (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y) x *
        dot (b x (G x)) (G x) := by
    filter_upwards [hb.2.2] with x hx
    exact mul_nonneg (mul_nonneg (KB2_ramp_mono M).deriv_nonneg (hφ0 x))
      (le_trans (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (hx (G x)).1)
  have hF0 := (integral_eq_zero_iff_of_nonneg_ae hFnn hI1).1 hId
  have hG0 : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      M < u x → u x < 2 * M → 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) x ≠ 0 → G x = 0 := by
    filter_upwards [hF0, hb.2.2] with x h0 hx h1 h2 h3
    rw [Pi.zero_apply, KB2_deriv_ramp h1 h2, one_mul] at h0
    have hd0 : dot (b x (G x)) (G x) = 0 := (mul_eq_zero.1 h0).resolve_left h3
    have hle : ν * len (G x) ^ p ≤ 0 := hd0 ▸ (hx (G x)).1
    refine KB2_eq_zero_of_len_le (not_lt.1 fun hpos => ?_)
    have := mul_pos hν (Real.rpow_pos_of_pos hpos p)
    linarith
  -- The gradient of the zero-trace element vanishes.
  have hv2S := KB2_memSobolev_of v2
  have hrbd : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      ‖(KB2_ramp M ∘ ⇑v2.value) x‖ ≤ M := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (KB2_ramp_nonneg hM.le _)]
    exact KB2_ramp_le _ _
  have hrm : AEStronglyMeasurable (KB2_ramp M ∘ ⇑v2.value)
      (volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) :=
    (KB2_ramp_lipschitz M).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hJ := lipschitz_comp_jet hpf hv2S (KB2_ramp_lipschitz M) (MemLp.of_bound hrm M hrbd)
  have hP := bounded_mul_jet hpf hJ (hφS p hpf) (MemLp.of_bound hrm M hrbd) hφb
  have hZS := KB2_memSobolev_of (v2 - v1 - z)
  have hval : ⇑(v2 - v1 - z).value =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      fun x => (KB2_ramp M ∘ ⇑v2.value) x *
        (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y) x := by
    filter_upwards [hZv, hv2v] with x h1 h2
    rw [h1, Function.comp_apply, h2, KB2_ramp_trunc_eq hM h2M]
  have hgrad := weakGradient_ae_eq
    (fun i => KB2_locallyIntegrableOn_comp hpf (KB2_memLpLoc_of_memLp hpf hZS.2.1) i)
    (fun i => KB2_locallyIntegrableOn_comp hpf (KB2_memLpLoc_of_memLp hpf hP.1.2.1) i)
    fun i φt hφt hct hst => by
      have h1 := (hZS.2.2 i φt hφt hct hst).2.2
      have h2 := (hP.1.2.2 i φt hφt hct hst).2.2
      have h1' : ∫ x in (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
          (KB2_ramp M ∘ ⇑v2.value) x * (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y) x *
            fderiv ℝ φt x (Pi.single i 1) =
          -∫ x in (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), (v2 - v1 - z).grad x i * φt x := by
        rw [← h1]
        refine integral_congr_ae ?_
        filter_upwards [hval] with x hx
        rw [hx]
      exact neg_inj.1 (h1'.symm.trans h2)
  have hHf : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      (KB2_ramp M ∘ ⇑v2.value) x • ((fun y => (0 : Fin n → ℝ) -
        fun i => fderiv ℝ (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) y (Pi.single i 1)) x) +
      (fun y => 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) y) x •
        (deriv (KB2_ramp M) (v2.value x) • fun i => v2.grad x i) = 0 := by
    filter_upwards [hv2v, hv2g, hnnu, hG0, hshell] with x h1 h2 h3 h4 h5
    have hg2 : (fun i => v2.grad x i) = {x | |u x| < 2 * M}.indicator G x := by
      rw [← h2]
    simp only [Function.comp_apply]
    rw [h1, hg2, KB2_ramp_trunc_eq hM h2M]
    have t1 : KB2_ramp M (u x) • ((0 : Fin n → ℝ) -
        fun i => fderiv ℝ (KB2_bump x₀ (13 * R / 8) (7 * R / 4)) x (Pi.single i 1)) = 0 := by
      by_cases hx : len (x - x₀) < 13 * R / 8 ∨ 7 * R / 4 < len (x - x₀)
      · rw [hGφ0 x hx, smul_zero]
      · rw [not_or, not_lt, not_lt] at hx
        rw [KB2_ramp_of_le hM.le (h5 (by linarith [hx.1]) (by linarith [hx.2])), zero_smul]
    have t2 : (1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) x) • (deriv (KB2_ramp M)
        (trunc (2 * M) h2M (u x)) • {x | |u x| < 2 * M}.indicator G x) = 0 := by
      by_cases hu2 : |u x| < 2 * M
      · have htr : trunc (2 * M) h2M (u x) = u x := by
          unfold trunc
          rw [abs_lt] at hu2
          rw [min_eq_left hu2.2.le, max_eq_right hu2.1.le]
        rw [htr, Set.indicator_of_mem (show x ∈ {x | |u x| < 2 * M} from hu2)]
        rcases lt_trichotomy (u x) M with hlt | heq | hgt
        · rw [KB2_deriv_ramp_of_lt hM.le hlt, zero_smul, smul_zero]
        · rw [heq, KB2_deriv_ramp_self hM, zero_smul, smul_zero]
        · by_cases hφx : 1 - KB2_bump x₀ (13 * R / 8) (7 * R / 4) x = 0
          · rw [hφx, zero_smul]
          · rw [h4 hgt (lt_of_abs_lt hu2) hφx, smul_zero, smul_zero]
      · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < 2 * M} from hu2), smul_zero,
          smul_zero]
    rw [t1, t2, add_zero]
  have hgrad0 : (v2 - v1 - z).grad =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      0 := by
    filter_upwards [hgrad, hHf] with x h1 h2
    rw [Pi.zero_apply]
    ext i
    have := congrFun (h1.trans h2) i
    simpa using this
  -- Poincaré in `W^{1,p}_0`: the element vanishes.
  obtain ⟨Cp, hCp⟩ := norm_le_grad_of_memW10_boundedOpen (by omega : 1 ≤ n) p
    (euclidBall x₀ (4 * R)) hΩb
  have hP0 := hCp ⟨_, hZ0⟩
  simp only at hP0
  rw [eLpNorm_congr_ae hgrad0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero] at hP0
  have hZ00 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (by linarith)).ne').1 hP0
  filter_upwards [hZ00, hZv] with x h1 h2 hx
  rw [h1, Pi.zero_apply, hφ1 x hx.le, mul_one] at h2
  by_contra hcon
  exact (KB2_ramp_pos hM (not_le.1 hcon)).ne h2

/-- The upper bound `w ≤ L₀ + C W^μ(·, r)` on `B(x₀, 4R)`. -/
theorem KB2_upper (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν)
    (hΛ : 0 < Λ) (C₂ C : ℝ) (hC₂ : 0 ≤ C₂) (hC : C₂ ≤ C)
    (hWU : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn Q p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → euclidBall x (3 * R) ≤ Q →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure (euclidBall x (3 * R))),
        Positive.IsSuperharmonic (euclidBall x (3 * R)) p b u →
        Positive.IsRieszMeasure (euclidBall x (3 * R)) b u μ →
        (∀ y ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        u x ≤ (C₂ : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), u y) +
          (wolff p (by linarith) (μ.map Subtype.val) x (2 * R) : EReal)))
    (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 < R) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (hb : Positive.StructureOn (euclidBall x₀ (4 * R)) p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hfin : IsFiniteMeasure μ)
    (hsupp : μ.support ⊆ {y | (y : Fin n → ℝ) ∈ euclidBall x₀ R})
    (hn2 : 2 ≤ n) (hp1 : 1 < p)
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet (euclidBall x₀ (4 * R))
      (KB2_isBounded_ball rfl) μ.toSignedMeasure μd μp μm)
    (hT : DMOP.IsTail hn2 (euclidBall x₀ (4 * R)) (KB2_isBounded_ball rfl) p hp1 b μd μp μm u G U)
    (w : (Fin n → ℝ) → EReal)
    (hw : w = fun x => ⨆ r : {r : ℝ // 0 < r}, essInf (fun x => ((u x : ℝ) : EReal))
      (volume.restrict ((euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
    (hsh : Positive.IsSuperharmonic (euclidBall x₀ (4 * R)) p b w)
    (hri : Positive.IsRieszMeasure (euclidBall x₀ (4 * R)) b w μ)
    (hnn : ∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), 0 ≤ w x)
    (hwae : w =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      (fun x => ((u x : ℝ) : EReal)))
    (r : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
      w x ≤ ((ENNReal.ofReal L₀ +
        ENNReal.ofReal C * wolff p (by linarith) (μ.map Subtype.val) x r : ENNReal) : EReal) := by
  have hΩb : Bornology.IsBounded (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) := KB2_isBounded_ball rfl
  have hΩv : volume (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  have hfinQ : @IsFiniteMeasure ↥(euclidBall x₀ (4 * R)) _ μ := hfin
  obtain ⟨N, hN⟩ := KB2_inf_ball_le hT.1.1 hwae hΩv (half_pos hr)
  -- Inside `B(x₀, 2R)`: the Wolff upper bound on `B(x, 3r/2)` with the restricted Riesz measure.
  have hint : ∀ x, len (x - x₀) < 2 * R →
      w x ≤ ((ENNReal.ofReal (C₂ * N) +
        ENNReal.ofReal C₂ * wolff p (by linarith) (μ.map Subtype.val) x r : ENNReal) : EReal) := by
    intro x hx2
    have hTQ : (euclidBall x (3 * (r / 2)) : Set (Fin n → ℝ)) ⊆ euclidBall x₀ (4 * R) :=
      fun y (hy : len (y - x) < 3 * (r / 2)) => show len (y - x₀) < 4 * R by
        have := PLaplace.len_sub_le y x x₀
        linarith
    have hball : (euclidBall x (r / 2) : Set (Fin n → ℝ)) ⊆ euclidBall x₀ (4 * R) :=
      fun y (hy : len (y - x) < r / 2) => hTQ (show len (y - x) < 3 * (r / 2) by linarith)
    have hshT := KB2_isSuperharmonic_restrict hsh hTQ hri.1
    obtain ⟨hriT, hle⟩ := KB2_isRieszMeasure_restrict hfinQ hri hTQ
    have key := hWU _ b hb hm x (r / 2) (half_pos hr) hTQ w _ hshT hriT
      (fun y hy => hnn y (hTQ hy))
    rw [show 2 * (r / 2) = r by ring] at key
    have hinf := hN x hball
    have hW := KB2_wolff_mono hp1 hle x r
    have h1 : (⨅ y : (euclidBall x (r / 2) : Set (Fin n → ℝ)), w y) +
        (wolff p (by linarith) ((Measure.comap Subtype.val (μ.map Subtype.val) :
          Measure (euclidBall x (3 * (r / 2)))).map Subtype.val) x r : EReal) ≤
        ((ENNReal.ofReal N + wolff p (by linarith) (μ.map Subtype.val) x r : ENNReal) : EReal) := by
      rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (Nat.cast_nonneg N)]
      exact add_le_add hinf (EReal.coe_ennreal_le_coe_ennreal_iff.2 hW)
    refine key.trans ((mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hC₂)).trans (le_of_eq ?_))
    rw [show (C₂ : EReal) = ((ENNReal.ofReal C₂ : ENNReal) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC₂], ← EReal.coe_ennreal_mul, mul_add,
      ← ENNReal.ofReal_mul hC₂]
  -- On the shell `3R/2 ≤ |y - x₀|` the potential is bounded.
  have hK := KB2_wolff_bound_lt_top (m := μ.map Subtype.val) (r := r) hp1 (half_pos hR)
  set K := ((μ.map Subtype.val) Set.univ / ENNReal.ofReal (R / 2) ^ ((n : ℝ) - p)) ^
    (1 / (p - 1)) / ENNReal.ofReal (R / 2) * ENNReal.ofReal r with hKdef
  have hWsh : ∀ y, 3 * R / 2 ≤ len (y - x₀) →
      wolff p (by linarith) (μ.map Subtype.val) y r ≤ K := fun y hy =>
    KB2_wolff_bound hp1 hpn fun t ht => by
      rw [Measure.map_apply measurable_subtype_coe
        (show MeasurableSet {z : Fin n → ℝ | len (z - y) < t} from
          (euclidBall y t).isOpen.measurableSet)]
      refine measure_mono_null (t := (μ.support)ᶜ)
        (fun z hz => show z ∉ μ.support from fun hzs => ?_)
        (Measure.measure_compl_support (μ := μ))
      have h1 : len ((z : Fin n → ℝ) - x₀) < R := hsupp hzs
      have h2 : len ((z : Fin n → ℝ) - y) < t := hz
      have h3 := PLaplace.len_sub_le y (z : Fin n → ℝ) x₀
      have h4 := PLaplace.len_sub_comm y (z : Fin n → ℝ)
      linarith
  have hM : 0 < C₂ * N + C₂ * K.toReal + 1 := by positivity
  have hshell : ∀ᵐ y ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      3 * R / 2 < len (y - x₀) → len (y - x₀) < 2 * R → u y ≤ C₂ * N + C₂ * K.toReal + 1 := by
    filter_upwards [hwae] with y hy h1 h2
    have h3 := hint y h2
    rw [hy] at h3
    have hle2 : ((ENNReal.ofReal (C₂ * N) +
        ENNReal.ofReal C₂ * wolff p (by linarith) (μ.map Subtype.val) y r : ENNReal) : EReal) ≤
        ((ENNReal.ofReal (C₂ * N + C₂ * K.toReal) : ENNReal) : EReal) := by
      rw [EReal.coe_ennreal_le_coe_ennreal_iff, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hC₂, ENNReal.ofReal_mul hC₂, ENNReal.ofReal_toReal hK.ne]
      gcongr
      exact hWsh y h1.le
    have h4 := h3.trans hle2
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_le_coe_iff] at h4
    linarith
  -- Outside `B(x₀, 2R)`: the zero-trace exterior maximum argument.
  have hext := KB2_exterior p ν Λ hp hpn hν hΛ x₀ R hR b μ hb hm hfin hsupp hn2 hp1 μd μp μm u G U
    hd hT hM hshell
  refine ⟨C₂ * N + (C₂ * N + C₂ * K.toReal + 1), by positivity, fun x hx => ?_⟩
  by_cases hx2 : len (x - x₀) < 2 * R
  · refine (hint x hx2).trans ?_
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)
  · have hwx : w x ≤ ((C₂ * N + C₂ * K.toReal + 1 : ℝ) : EReal) := by
      rw [hw]
      exact KB2_envelope_le hx ((isOpen_lt continuous_const (KB2_continuous_len_sub x₀)).mem_nhds
        (show 7 * R / 4 < len (x - x₀) by linarith [not_lt.1 hx2])) hext
    refine hwx.trans ?_
    have hCN : 0 ≤ C₂ * (N : ℝ) := by positivity
    calc ((C₂ * N + C₂ * K.toReal + 1 : ℝ) : EReal) =
        ((ENNReal.ofReal (C₂ * N + C₂ * K.toReal + 1) : ENNReal) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hM.le]
      _ ≤ _ := EReal.coe_ennreal_le_coe_ennreal_iff.2
          ((ENNReal.ofReal_le_ofReal (by linarith)).trans le_self_add)

end PLaplace.Testing
