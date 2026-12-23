/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Potential.RealPowerEnergy

/-!
# The logarithmic Caccioppoli estimate

`log_energy_le`: for `2 < p < n` and `κ ≥ 1` there is `A > 0` such that for every open `Q`, field
`b` with `StructureOn Q p ν (κν) b`, nonnegative weak supersolution `(v, G)` in `Q`, `δ > 0` and
nonnegative smooth `η` with compact support in `Q`,
`∫_Q η^p (|G| / (v + δ))^p ≤ A ∫_Q |∇η|^p`; the constant is `A = (2pκ/(p-1))^p`, written as
`2 p κ s^(1-p) / (p - 1)` with `s = (p - 1) / (2 p κ)`. Only `p > 1` and `κ > 0` are used.

Route. Let `T` be a thickening of `tsupport η` with compact closure in `Q`.
* Test function: `φ = η^p F(v)` with `F t = (max t (-δ/2) + δ)^(1-p)`, a bounded positive
  Lipschitz function (`Z1_F_pos`, `Z1_F_le`, `Z1_F_lipschitz`) with
  `F'(t) = (1-p)(t+δ)^(-p)` for `t ≥ 0` (`Z1_F_deriv`). `F ∘ v` is a local jet by
  `lipschitz_comp_locJet`, `η^p` is a local jet by integration by parts (`PLaplace.rpow_locJet`),
  and
  their product `φ` is a local jet with gradient `Φ = η^p F'(v) G + p η^(p-1) F(v) ∇η` by
  `bounded_mul_locJet`. Both vanish off `tsupport η`.
* Sign extension (`PLaplace.integral_dot_signedPower_nonneg`): the mollifications `ρₖ ⋆ φ` are
nonnegative smooth tests with
  compact support in `Q`, with gradient `ρₖ ⋆ Φ` (`Z1_fderiv_mollify`); `ρₖ ⋆ Φ → Φ` in `Lᵖ`
  (`Z1_tendsto_mollify`), and the flux is bounded by `κν |G|^(p-1) ∈ L^{p'}(T)`, so Hölder
  gives convergence of the pairings in `L¹(Q)` and `∫_Q b(x,G) · Φ ≥ 0`. The limit pairing is
  measurable as an a.e. limit along a subsequence.
* Expansion and absorption (`Z1_core`): coercivity on the `G`-term, growth and Cauchy–Schwarz
  (`PLaplace.dot_le`) on the `∇η`-term, and `a^(p-1) b ≤ s a^p + s^(1-p) b^p`
  (`PLaplace.young_mul_rpow`).

`Z1_mollify_eq_zero` controls the support of the mollification of a function vanishing
off `K`. `Z1_fderiv_mollify` commutes mollification with differentiation for a weak-gradient
pair `(φ, Φ)` on the coordinate carrier.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

section Z1Helpers

open Filter Topology Metric
open scoped Convolution ENNReal

/-- The outer function `F t = (max t (-δ/2) + δ)^(1-p)` is positive. -/
theorem Z1_F_pos {p δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < (max t (-(δ / 2)) + δ) ^ (1 - p) :=
  Real.rpow_pos_of_pos (by linarith [le_max_right t (-(δ / 2))]) _

/-- The outer function is bounded by `(δ/2)^(1-p)`. -/
theorem Z1_F_le {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) (t : ℝ) :
    (max t (-(δ / 2)) + δ) ^ (1 - p) ≤ (δ / 2) ^ (1 - p) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [le_max_right t (-(δ / 2))])
    (by linarith)

/-- The outer function is globally Lipschitz. -/
theorem Z1_F_lipschitz {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∃ K : NNReal, LipschitzWith K (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ (1 - p)) := by
  have hC : 0 ≤ (p - 1) * (δ / 2) ^ (-p) := mul_nonneg (by linarith) (by positivity)
  have hL : LipschitzOnWith (Real.toNNReal ((p - 1) * (δ / 2) ^ (-p)))
      (fun u : ℝ => (u + δ) ^ (1 - p)) (Set.Ici (-(δ / 2))) := by
    refine (convex_Ici _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun u => 1 * (1 - p) * (u + δ) ^ (1 - p - 1)) (fun u hu => ?_) (fun u hu => ?_)
    · have hu' : 0 < u + δ := by
        have : -(δ / 2) ≤ u := hu
        linarith
      exact ((hasDerivAt_id' u).add_const δ |>.rpow_const (Or.inl hu'.ne')).hasDerivWithinAt
    · have hu' : δ / 2 ≤ u + δ := by
        have : -(δ / 2) ≤ u := hu
        linarith
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC, Real.norm_eq_abs,
        show (1 : ℝ) - p - 1 = -p by ring, one_mul, abs_mul,
        abs_of_nonpos (by linarith : (1 : ℝ) - p ≤ 0),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < u + δ) _), neg_sub]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hu' (by linarith)) (by linarith)
  refine ⟨Real.toNNReal ((p - 1) * (δ / 2) ^ (-p)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hx : max x (-(δ / 2)) ∈ Set.Ici (-(δ / 2)) := le_max_right _ _
  have hy : max y (-(δ / 2)) ∈ Set.Ici (-(δ / 2)) := le_max_right _ _
  calc dist ((max x (-(δ / 2)) + δ) ^ (1 - p)) ((max y (-(δ / 2)) + δ) ^ (1 - p))
      ≤ Real.toNNReal ((p - 1) * (δ / 2) ^ (-p)) * dist (max x (-(δ / 2))) (max y (-(δ / 2))) :=
        hL.dist_le_mul _ hx _ hy
    _ ≤ Real.toNNReal ((p - 1) * (δ / 2) ^ (-p)) * dist x y := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.dist_eq, Real.dist_eq]
        exact abs_max_sub_max_le_abs x y (-(δ / 2))

/-- The derivative of the outer function on the nonnegative half-line. -/
theorem Z1_F_deriv {p δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ (1 - p)) t = (1 - p) * (t + δ) ^ (-p) := by
  have hev : (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ (1 - p)) =ᶠ[𝓝 t]
      fun u => (u + δ) ^ (1 - p) := by
    filter_upwards [Ioi_mem_nhds (show -(δ / 2) < t by linarith)] with u hu
    rw [max_eq_left (le_of_lt hu)]
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_id' t).add_const δ).rpow_const (p := 1 - p)
    (Or.inl (by linarith : (0 : ℝ) < t + δ).ne')
  rw [h.deriv, show (1 : ℝ) - p - 1 = -p by ring, one_mul]

/-- The logarithmic Caccioppoli estimate with an explicit constant: for `p > 1`, `κ > 0` and
`s > 0` with `p κ s = (p - 1) / 2`,
`∫_Q η^p (|G| / (v + δ))^p ≤ (2 p κ s^(1-p) / (p - 1)) ∫_Q |∇η|^p`. Test with
`φ = η^p F(v)`, `F t = (max t (-δ/2) + δ)^(1-p)`, extend the sign by
`PLaplace.integral_dot_signedPower_nonneg`, and absorb with
the Young-type bound `PLaplace.young_mul_rpow`. -/
theorem Z1_core {n : ℕ} {p κ s : ℝ} (hp1 : 1 < p) (hκ0 : 0 < κ) (hs0 : 0 < s)
    (hps : p * κ * s = (p - 1) / 2) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hS : StructureOn Q p ν (κ * ν) b) {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) :
    (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * (len (G x) / (v x + δ)) ^ p) ≤
      2 * p * κ * s ^ (1 - p) / (p - 1) *
        ∫ x in (Q : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  have h := (PLaplace.realPower_energy_le (q := 0) hp1 hκ0 (by linarith) hs0
    (by simpa using hps) hν hS.2.2 hsup hv0 hδ hη hηc hηQ hη0).2
  simp only [add_zero, neg_zero, Real.rpow_zero, one_mul] at h
  have hleft :
      (fun x => η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-p))) =ᵐ[
        volume.restrict (Q : Set (Fin n → ℝ))]
      (fun x => η x ^ p * (len (G x) / (v x + δ)) ^ p) := by
    filter_upwards [hv0] with x hx
    have hpos : 0 ≤ v x + δ := by linarith
    rw [max_eq_left (by linarith : -(δ / 2) ≤ v x),
      Real.div_rpow (PLaplace.len_nonneg _) hpos, Real.rpow_neg hpos, div_eq_mul_inv]
  rwa [integral_congr_ae hleft] at h

end Z1Helpers

/-- The logarithmic Caccioppoli estimate: for `2 < p < n`, `κ ≥ 1` there is `A > 0` such that for
every structural field on `Q`, nonnegative weak supersolution `(v, G)` in `Q`, `δ > 0` and
nonnegative smooth `η` with compact support in `Q`,
`∫_Q η^p (|G| / (v + δ))^p ≤ A ∫_Q |Dη|^p`. -/
theorem log_energy_le (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSupersolution Q p b v G →
      (∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) →
      ∀ (δ : ℝ), 0 < δ → ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * (len (G x) / (v x + δ)) ^ p) ≤
          A * ∫ x in (Q : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  obtain ⟨hp2, -⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 < κ := by linarith
  have hpk : 0 < 2 * p * κ := mul_pos (mul_pos two_pos hp0) hκ0
  have hs0 : 0 < (p - 1) / (2 * p * κ) := div_pos (by linarith) hpk
  have hps : p * κ * ((p - 1) / (2 * p * κ)) = (p - 1) / 2 := by
    rw [mul_div_assoc', div_eq_div_iff hpk.ne' two_ne_zero]
    ring
  refine ⟨2 * p * κ * ((p - 1) / (2 * p * κ)) ^ (1 - p) / (p - 1),
    div_pos (mul_pos hpk (Real.rpow_pos_of_pos hs0 _)) (by linarith), ?_⟩
  intro Q b ν hν hS v G hsup hv0 δ hδ η hη hηc hηQ hη0
  exact Z1_core hp1 hκ0 hs0 hps hν hS hsup hv0 hδ hη hηc hηQ hη0

end PLaplace.Positive

end
