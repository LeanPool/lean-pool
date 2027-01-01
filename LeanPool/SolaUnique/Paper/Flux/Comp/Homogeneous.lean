/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Density
import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity

/-! # Comp: Homogeneous -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem sq_len {n : ℕ} (y : Fin n → ℝ) : len y ^ 2 = dot y y :=
  Real.sq_sqrt (dot_self_nonneg y)

private theorem ball_lipschitz {n : ℕ} (a : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    IsLipschitzDomain (euclidBall a R : Set (Fin n → ℝ)) := by
  intro x hx
  have hxR : len (x - a) = R := by
    have hc : x ∈ closure (euclidBall a R : Set (Fin n → ℝ)) := frontier_subset_closure hx
    have hle : len (x - a) ≤ R :=
      closure_minimal (fun y hy => le_of_lt (show len (y - a) < R from hy))
        (isClosed_le (continuous_len_sub a) continuous_const) hc
    have hn : x ∉ (euclidBall a R : Set (Fin n → ℝ)) := by
      rw [frontier, (euclidBall a R).isOpen.interior_eq] at hx
      exact hx.2
    exact hle.antisymm (le_of_not_gt hn)
  let e := R⁻¹ • (a - x)
  have he : len e = 1 := by
    rw [len_smul_of_nonneg (inv_nonneg.mpr hR.le), len_sub_comm, hxR, inv_mul_cancel₀ hR.ne']
  have hxe : x - a = (-R) • e := by
    rw [show (-R) • e = ((-R) * R⁻¹) • (a - x) from smul_smul _ _ _,
      neg_mul, mul_inv_cancel₀ hR.ne', neg_one_smul, neg_sub]
  let q (y : Fin n → ℝ) := min (len y) (R / 2)
  let d (y : Fin n → ℝ) := Real.sqrt (R ^ 2 - q y ^ 2)
  have hq (y : Fin n → ℝ) : 0 ≤ q y ∧ q y ≤ R / 2 :=
    ⟨le_min (len_nonneg _) (by positivity), min_le_right _ _⟩
  have hd (y : Fin n → ℝ) : d y ^ 2 = R ^ 2 - q y ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [(hq y).1, (hq y).2, mul_nonneg (sub_nonneg.mpr (hq y).2)
      (show 0 ≤ R / 2 + q y by linarith [(hq y).1])]
  have hdmin (y : Fin n → ℝ) : R / 2 ≤ d y := by
    have h := (hq y).2
    have := Real.sqrt_nonneg (R ^ 2 - q y ^ 2)
    change 0 ≤ d y at this
    nlinarith [hd y, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ R / 2 + q y by linarith [(hq y).1])]
  refine ⟨e, he, R / 2, R / 2, 1, by positivity, by positivity, zero_le_one,
    fun y => R - d y, ?_, ?_, ?_⟩
  · simp [d, q, len_zero, min_eq_left (show 0 ≤ R / 2 by positivity),
      Real.sqrt_sq hR.le]
  · intro y z _ _
    have hqdiff : |q y - q z| ≤ len (y - z) := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp [len_nonneg]))
      rw [len_eq_euclideanNorm y, len_eq_euclideanNorm z, len_eq_euclideanNorm (y - z),
        WithLp.toLp_sub]
      exact abs_norm_sub_norm_le _ _
    have hmul : |d z - d y| * (d z + d y) = |q y - q z| * (q y + q z) := by
      rw [← abs_of_nonneg (show 0 ≤ d z + d y by linarith [hdmin y, hdmin z]),
        ← abs_mul, ← abs_of_nonneg (add_nonneg (hq y).1 (hq z).1), ← abs_mul]
      congr 1
      nlinarith [hd y, hd z]
    rw [show R - d y - (R - d z) = d z - d y by ring, one_mul]
    apply le_of_mul_le_mul_right _ hR
    calc
      _ ≤ |d z - d y| * (d z + d y) :=
        mul_le_mul_of_nonneg_left (by linarith [hdmin y, hdmin z]) (abs_nonneg _)
      _ = |q y - q z| * (q y + q z) := hmul
      _ ≤ len (y - z) * R :=
        mul_le_mul hqdiff (by linarith [(hq y).2, (hq z).2])
          (add_nonneg (hq y).1 (hq z).1) (len_nonneg _)
  · intro y t hy0 hy ht
    have hsum : (x + y + t • e) - a = y + (t - R) • e := by
      rw [show (x + y + t • e) - a = y + (t • e + (x - a)) by abel,
        hxe, ← add_smul]
      ring_nf
    have hsq : len (y + (t - R) • e) ^ 2 = len y ^ 2 + (t - R) ^ 2 := by
      rw [sq_len, sq_len]
      have hee : dot e e = 1 := by rw [← sq_len, he, one_pow]
      have hy' : dot e y = 0 := by
        have hsym : dot e y = dot y e := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rwa [hsym]
      have hexpand : ∀ c : ℝ, dot (y + c • e) (y + c • e) =
          dot y y + c * dot y e + c * dot e y + c ^ 2 * dot e e := by
        intro c
        simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hexpand, hy0, hy', hee]
      ring
    have hd' : d y ^ 2 = R ^ 2 - len y ^ 2 := by simpa [q, min_eq_left hy.le] using hd y
    have ht' : 0 ≤ R - t := by linarith [(abs_lt.mp ht).2]
    have hs : len (y + (t - R) • e) < R ↔ len (y + (t - R) • e) ^ 2 < R ^ 2 :=
      (sq_lt_sq₀ (len_nonneg _) hR.le).symm
    change len ((x + y + t • e) - a) < R ↔ R - d y < t
    rw [hsum, hs, hsq]
    have hd0 : 0 ≤ d y := by linarith [hdmin y]
    constructor
    · intro h
      have hh : (R - t) ^ 2 < d y ^ 2 := by linarith [show (R - t) ^ 2 = (t - R) ^ 2 by ring]
      have := (sq_lt_sq₀ ht' hd0).1 hh
      linarith
    · intro h
      have hh := (sq_lt_sq₀ ht' hd0).2 (show R - t < d y by linarith)
      linarith [show (R - t) ^ 2 = (t - R) ^ 2 by ring]

private theorem graph_eq_of_value {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u v : SobolevSpace B p}
    (h : u.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] v.value) : u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

/-- `lem:comp#homogeneous`: for each approximant,
there is a unique homogeneous solution with its trace on the interior ball. The Sobolev solution
can be tested against all zero-trace Sobolev functions. Uniqueness is up to a.e. equality of
the value and weak gradient. -/
theorem lem_comp.homogeneous {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
    (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (i : Fin I) (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (hBQ : {y | len (y - x₀) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) (j : ℕ) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    let B := euclidBall x₀ R
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    let hb := IsCenteredField.mono (D := B) (fun y (hy : len (y - x₀) < R) => hBQ hy.le) hL.1
    ∃ H : SobolevSpace B p,
      (∃ w ∈ zeroTraceSubspace B p, w.value =ᵐ[μ] fun x => H.value x - vSeq i j x) ∧
      IsLocalWeakSolution B p hp hpn b hb H.value .eq ∧
      (∀ z : zeroTraceSubspace B p,
        Integrable (fun x => dot (b x (WithLp.ofLp (H.grad x)))
          (WithLp.ofLp ((z : SobolevSpace B p).grad x))) μ ∧
        ∫ x, dot (b x (WithLp.ofLp (H.grad x)))
          (WithLp.ofLp ((z : SobolevSpace B p).grad x)) ∂μ = 0) ∧
      ∀ (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev B p (one_lt_two.trans hp).le h Dh →
        (∃ w ∈ zeroTraceSubspace B p, w.value =ᵐ[μ] fun x => h x - vSeq i j x) →
        IsLocalWeakSolution B p hp hpn b hb h .eq →
        h =ᵐ[μ] H.value ∧ Dh =ᵐ[μ] fun x => WithLp.ofLp (H.grad x) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  intro B μ hb
  have hp1 : 1 < p := one_lt_two.trans hp
  have hB : (B : Set (Fin n → ℝ)) ⊆ Q := fun y (hy : len (y - x₀) < R) => hBQ hy.le
  have hclB : closure (B : Set (Fin n → ℝ)) ⊆ Q :=
    (closure_minimal (fun y hy => le_of_lt (show len (y - x₀) < R from hy))
      (isClosed_le (continuous_len_sub x₀) continuous_const)).trans hBQ
  have hBb : Bornology.IsBounded (B : Set (Fin n → ℝ)) :=
    Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ R)
  have hBc : IsConnected (B : Set (Fin n → ℝ)) :=
    ⟨⟨x₀, mem_euclidBall_self x₀ hR⟩, X7_isPreconnected_euclidBall x₀ R⟩
  have hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)) := ball_lipschitz x₀ hR
  obtain ⟨Dv, hDv, _⟩ := hL.2
  have hv : MemSobolev B p hp1.le (vSeq i j) (Dv i j) :=
    ⟨(hDv i j).1 B hBb.isCompact_closure hclB,
      (hDv i j).2.1 B hBb.isCompact_closure hclB,
      hasWeakGradient_restrict hB (hDv i j).2.2 (Filter.EventuallyEq.rfl)
        (ae_of_all _ fun _ _ => rfl)⟩
  obtain ⟨G, hG, _⟩ := exists_sobolev_of_memSobolev hp1.le hv
  obtain ⟨ν, Λ, hcar, hν, hν1, hΛ, hcent⟩ := hb
  have hνΛ : ν < Λ + 1 := by linarith
  have hg : SatisfiesGrowth B p hp hpn ν (Λ + 1) hν hνΛ b := by
    filter_upwards [hcent] with x hx z z₁ z₂
    refine ⟨(hx z z₁ z₂).1.trans ?_, (hx z z₁ z₂).2⟩
    nlinarith [Real.rpow_nonneg (len_nonneg z) (p - 1)]
  let g : TraceSpace B hBb hBL p := Submodule.Quotient.mk G
  obtain ⟨H, ⟨hHtr, hH⟩, hHuniq⟩ :=
    (energylem.dirichlet B p hBb hBc hBL hp hpn ν (Λ + 1) hν hνΛ b hcar hg 0 g).2
  have hH0 (z : zeroTraceSubspace B p) := hH z
  have hHtrace : H - G ∈ zeroTraceSubspace B p := (Submodule.Quotient.eq _).mp hHtr
  refine ⟨H, ⟨H - G, hHtrace, ?_⟩, ?_, hH0, ?_⟩
  · have e : (H - G).value = H.value - G.value := rfl
    rw [e]
    filter_upwards [Lp.coeFn_sub H.value G.value, hG] with x hx hxG
    simp only [hx, Pi.sub_apply, hxG]
  · refine ⟨_, memSobolevLoc_of_sobolevSpace hp1.le H, ?_⟩
    intro φ hφ hc hs
    obtain ⟨z, _, hzg⟩ := exists_zeroTrace_test (p := p) hφ hc hs
    have e : (fun x => dot (b x (WithLp.ofLp (H.grad x)))
        (WithLp.ofLp ((z : SobolevSpace B p).grad x))) =ᵐ[μ]
        fun x => dot (b x (WithLp.ofLp (H.grad x))) (fun k => fderiv ℝ φ x (Pi.single k 1)) :=
      hzg.mono fun x hx => congrArg (dot (b x (WithLp.ofLp (H.grad x)))) (funext hx)
    exact (integral_congr_ae e).symm.trans (hH0 z).2
  · intro h Dh hh htr hsol
    obtain ⟨U, hU, hUg⟩ := exists_sobolev_of_memSobolev hp1.le hh
    obtain ⟨w, hw, hwv⟩ := htr
    have hUw : U - G = w := by
      apply graph_eq_of_value
      have e : (U - G).value = U.value - G.value := rfl
      rw [e]
      filter_upwards [Lp.coeFn_sub U.value G.value, hU, hG, hwv] with x hx hxU hxG hxw
      simp only [hx, Pi.sub_apply, hxU, hxG, hxw]
    have hUtr : Submodule.Quotient.mk U = g :=
      (Submodule.Quotient.eq _).mpr (hUw ▸ hw)
    obtain ⟨D, hD, hsm⟩ := hsol
    have hDDh := ae_eq_of_hasWeakGradient hD.2.2 hh.2.2
      (locallyIntegrableOn_of_memLpLoc hD.2.1) (locallyIntegrableOn_of_memLpLoc (hr := hp1.le)
        (fun V _ hV => hh.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV)
            le_rfl)))
    rw [inf_idem] at hDDh
    have hgrad := hUg.trans hDDh.symm
    have hgrow : ∀ᵐ x ∂μ, 0 ≤ (0 : (Fin n → ℝ) → ℝ) x ∧
        ∀ ξ : Fin n → ℝ, len (b x ξ) ≤ Λ * len ξ ^ (p - 1) + (0 : (Fin n → ℝ) → ℝ) x := by
      filter_upwards [hcent] with x hx
      exact ⟨le_rfl, fun ξ => by simpa using (hx ξ ξ ξ).1⟩
    obtain ⟨ℓ, hℓ⟩ := exists_dual_of_flux hp1 hcar (zero_lt_one.trans_le hΛ) (MemLp.zero) hgrow U
    have hUz (z : zeroTraceSubspace B p) : ℓ z = 0 := by
      obtain ⟨φ, Z, hZ, hlim⟩ := exists_tendsto_smoothTest B p z
      have hzero (k : ℕ) : ℓ (Z k) = 0 := by
        rw [← (hℓ _).2]
        refine (integral_congr_ae ?_).trans (hsm (φ k) (hZ k).1 (hZ k).2.1 (hZ k).2.2.1)
        filter_upwards [hgrad, (hZ k).2.2.2.2] with x hx hzx
        rw [hx, hzx]
      exact tendsto_nhds_unique ((ℓ.continuous.tendsto z).comp hlim)
        (by simpa only [Function.comp_def, hzero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    have hUH : U = H := hHuniq U ⟨hUtr, fun z => ⟨(hℓ z).1, (hℓ z).2.trans (hUz z)⟩⟩
    subst U
    exact ⟨hU.symm, hUg.symm⟩

end PLaplace.Paper

end
