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
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy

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
  have hp0 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hpm : 0 < p - 1 := sub_pos.2 hp1
  obtain ⟨-, -, hstruct⟩ := hS
  obtain ⟨hp1', hvG, hsignG⟩ := hsup
  -- the patch `T = thickening d (tsupport η)`, relatively compact in `Q`
  have hK : IsCompact (tsupport η) := hηc
  obtain ⟨d₀, hd₀, hd₀Q⟩ := hK.exists_thickening_subset_open Q.isOpen hηQ
  have hd : 0 < d₀ / 2 := half_pos hd₀
  have hVQ : closure (thickening (d₀ / 2) (tsupport η)) ⊆ (Q : Set (Fin n → ℝ)) :=
    (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_subset_thickening' hd₀ (half_lt_self hd₀) _).trans hd₀Q)
  have hdQ : thickening (d₀ / 2) (tsupport η) ⊆ (Q : Set (Fin n → ℝ)) :=
    subset_closure.trans hVQ
  have hVc : IsCompact (closure (thickening (d₀ / 2) (tsupport η))) :=
    hK.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hVm : MeasurableSet (thickening (d₀ / 2) (tsupport η)) := isOpen_thickening.measurableSet
  have hKT : tsupport η ⊆ thickening (d₀ / 2) (tsupport η) := self_subset_thickening hd _
  let W : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨thickening (d₀ / 2) (tsupport η), isOpen_thickening⟩
  -- the outer function
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (max t (-(δ / 2)) + δ) ^ (1 - p) := ⟨_, rfl⟩
  have hFpos : ∀ t, 0 < F t := fun t => by rw [hF]; exact Z1_F_pos hδ t
  have hFle : ∀ t, F t ≤ (δ / 2) ^ (1 - p) := fun t => by rw [hF]; exact Z1_F_le hp1 hδ t
  have hFv : ∀ t, 0 ≤ t → F t = (t + δ) ^ (1 - p) := fun t ht => by
    subst hF
    simp only [max_eq_left (show -(δ / 2) ≤ t by linarith)]
  have hFd : ∀ t, 0 ≤ t → deriv F t = (1 - p) * (t + δ) ^ (-p) := fun t ht => by
    rw [hF]
    exact Z1_F_deriv hδ ht
  obtain ⟨KF, hKF⟩ : ∃ K : NNReal, LipschitzWith K F := by
    rw [hF]
    exact Z1_F_lipschitz hp1 hδ
  -- the test `φ = η^p F(v)` and its gradient
  have hw := lipschitz_comp_locJet hp1' hvG hKF
  have hηp := PLaplace.rpow_locJet (Q := Q) hp1' hη hηc
  have hηpc : Continuous fun x => η x ^ p :=
    hη.continuous.rpow_const fun _ => Or.inr (by linarith)
  have hηps : HasCompactSupport fun x => η x ^ p :=
    hηc.comp_left (g := fun t : ℝ => t ^ p) (Real.zero_rpow hp0)
  have bu : ∀ V' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V' : Set (Fin n → ℝ))) →
      closure (V' : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp (fun x => η x ^ p) ⊤ (volume.restrict (V' : Set (Fin n → ℝ))) :=
    fun V' _ _ => (hηpc.memLp_of_hasCompactSupport hηps).restrict _
  have bv : ∀ V' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V' : Set (Fin n → ℝ))) →
      closure (V' : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp (F ∘ v) ⊤ (volume.restrict (V' : Set (Fin n → ℝ))) := fun V' hV' hV'Q =>
    memLp_top_of_bound (hw.1 V' hV' hV'Q).aestronglyMeasurable ((δ / 2) ^ (1 - p))
      (ae_of_all _ fun x => by
        change ‖F (v x)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (hFpos _)]
        exact hFle _)
  obtain ⟨hφjet, -⟩ := bounded_mul_locJet hp1' hηp hw bu bv
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hφ0 : ∀ x, 0 ≤ η x ^ p * (F ∘ v) x := fun x =>
    mul_nonneg (Real.rpow_nonneg (hη0 x) p) (hFpos (v x)).le
  have hφK : ∀ x, x ∉ tsupport η → η x ^ p * (F ∘ v) x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0, zero_mul]
  have hΦK : ∀ x, x ∉ tsupport η → η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1)) = 0 :=
    fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0, Real.zero_rpow hpm.ne']
      simp
  have hφm := PLaplace.memLp_of_restrict hVm (hφjet.1 W hVc hVQ)
    fun x hx => hφK x fun h => hx (hKT h)
  have hΦm := PLaplace.memLp_of_restrict hVm (hφjet.2.1 W hVc hVQ)
    fun x hx => hΦK x fun h => hx (hKT h)
  -- the majorant of the flux
  have hGV : MemLp G (ENNReal.ofReal p) (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    hvG.2.1 W hVc hVQ
  have hlenV : MemLp (fun x => len (G x)) (ENNReal.ofReal p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    refine (hGV.norm.const_mul (n : ℝ)).of_le
      (PLaplace.continuous_len.comp_aestronglyMeasurable hGV.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact PLaplace.len_le _
  have hgV : MemLp (fun x => κ * ν * len (G x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have h := hlenV.norm_rpow_div (ENNReal.ofReal (p - 1))
    have e1 : (fun x => ‖len (G x)‖ ^ (ENNReal.ofReal (p - 1)).toReal) =
        fun x => len (G x) ^ (p - 1) := by
      funext x
      rw [ENNReal.toReal_ofReal hpm.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    rw [e1, ← ENNReal.ofReal_div_of_pos hpm] at h
    exact h.const_mul (κ * ν)
  have hg : MemLp ((thickening (d₀ / 2) (tsupport η)).indicator
      fun x => κ * ν * len (G x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) volume :=
    (memLp_indicator_iff_restrict hVm.nullMeasurableSet).2 hgV
  have hβ : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      x ∈ thickening (d₀ / 2) (tsupport η) → len (b x (G x)) ≤
        (thickening (d₀ / 2) (tsupport η)).indicator
          (fun x => κ * ν * len (G x) ^ (p - 1)) x := by
    filter_upwards [hstruct] with x hx hxV
    rw [Set.indicator_of_mem hxV]
    exact (hx (G x)).2
  -- the sign of the pairing against the gradient of the test
  have hsg := PLaplace.integral_dot_signedPower_nonneg hp1 hK hd hdQ hφ0 hφK hΦK hφjet.2.2
      (hφm.locallyIntegrable hP1) hΦm hg
    hβ hsignG
  -- the two pieces of the pairing
  obtain ⟨J1, hJ1⟩ : ∃ J1 : (Fin n → ℝ) → ℝ,
      J1 = fun x => η x ^ p * (-deriv F (v x)) * dot (b x (G x)) (G x) := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2 : (Fin n → ℝ) → ℝ, J2 = fun x => η x ^ (p - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := ⟨_, rfl⟩
  have hJ1x : ∀ x, J1 x = η x ^ p * (-deriv F (v x)) * dot (b x (G x)) (G x) := fun x => by
    rw [hJ1]
  have hJ2x : ∀ x, J2 x = η x ^ (p - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := fun x => by
    rw [hJ2]
  have hexp : ∀ x, dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
      -J1 x + p * J2 x := fun x => by
    rw [PLaplace.dot_expand, hJ1x, hJ2x, Function.comp_apply]
    ring
  have hSK : ∀ x, x ∉ tsupport η → dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) = 0 :=
    fun x hx => by
      rw [hΦK x hx]
      simp [dot]
  -- move to the patch
  have hS_int : Integrable (fun x => dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    IntegrableOn.mono_set hsg.1 hdQ
  have hSμ : 0 ≤ ∫ x in thickening (d₀ / 2) (tsupport η), dot (b x (G x))
      (η x ^ p • (deriv F (v x) • G x) +
        (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      (fun x hx => hSK x fun h => hx.2 (hKT h))]
    exact hsg.2
  have hDη_int : Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    IntegrableOn.mono_set (hsignG η hη hηc hηQ hη0).1 hdQ
  have hηp1c : Continuous fun x => η x ^ (p - 1) :=
    hη.continuous.rpow_const fun _ => Or.inr hpm.le
  have hηp1s : HasCompactSupport fun x => η x ^ (p - 1) :=
    hηc.comp_left (g := fun t : ℝ => t ^ (p - 1)) (Real.zero_rpow hpm.ne')
  obtain ⟨C1, hC1⟩ := hηp1c.bounded_above_of_compact_support hηp1s
  have hJ2int : Integrable J2 (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    rw [hJ2]
    refine hDη_int.bdd_mul (c := C1 * (δ / 2) ^ (1 - p))
      (hηp1c.aestronglyMeasurable.mul (hw.1 W hVc hVQ).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul (hC1 x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC1 x))
    rw [Real.norm_eq_abs, abs_of_pos (hFpos _)]
    exact hFle _
  have hJ1int : Integrable J1 (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have e : J1 = fun x => p * J2 x - dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
        (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
      funext x
      rw [hexp x]
      ring
    rw [e]
    exact (hJ2int.const_mul p).sub hS_int
  have hSeq : ∫ x in thickening (d₀ / 2) (tsupport η), dot (b x (G x))
      (η x ^ p • (deriv F (v x) • G x) +
        (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
      -(∫ x in thickening (d₀ / 2) (tsupport η), J1 x) +
        p * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    calc _ = ∫ x in thickening (d₀ / 2) (tsupport η), (-J1 x + p * J2 x) :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = (∫ x in thickening (d₀ / 2) (tsupport η), -J1 x) +
            ∫ x in thickening (d₀ / 2) (tsupport η), p * J2 x :=
          integral_add hJ1int.neg (hJ2int.const_mul p)
      _ = _ := by rw [integral_neg, integral_const_mul]
  -- pointwise bounds on the patch
  have hv0T : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))), 0 ≤ v x :=
    ae_restrict_of_ae_restrict_of_subset hdQ hv0
  have hstT := ae_restrict_of_ae_restrict_of_subset hdQ hstruct
  have hlow : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))),
      0 ≤ η x ^ p * (len (G x) / (v x + δ)) ^ p ∧
        (p - 1) * ν * (η x ^ p * (len (G x) / (v x + δ)) ^ p) ≤ J1 x := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    refine ⟨mul_nonneg (Real.rpow_nonneg (hη0 x) p) (Real.rpow_nonneg (div_nonneg hl0 hU.le) p),
      ?_⟩
    rw [hJ1x x, hFd _ hvx, Real.div_rpow hl0 hU.le, Real.rpow_neg hU.le]
    have hA : 0 ≤ (p - 1) * η x ^ p * ((v x + δ) ^ p)⁻¹ :=
      mul_nonneg (mul_nonneg hpm.le (Real.rpow_nonneg (hη0 x) p))
        (inv_nonneg.2 (Real.rpow_nonneg hU.le p))
    calc (p - 1) * ν * (η x ^ p * (len (G x) ^ p / (v x + δ) ^ p))
        = ((p - 1) * η x ^ p * ((v x + δ) ^ p)⁻¹) * (ν * len (G x) ^ p) := by ring
      _ ≤ ((p - 1) * η x ^ p * ((v x + δ) ^ p)⁻¹) * dot (b x (G x)) (G x) :=
          mul_le_mul_of_nonneg_left (hx (G x)).1 hA
      _ = η x ^ p * -((1 - p) * ((v x + δ) ^ p)⁻¹) * dot (b x (G x)) (G x) := by ring
  have hup : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))),
      J2 x ≤ κ * ν * s * (η x ^ p * (len (G x) / (v x + δ)) ^ p) +
        κ * ν * s ^ (1 - p) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    have hD0 := PLaplace.len_nonneg (fun i => fderiv ℝ η x (Pi.single i 1))
    have hm0 : 0 ≤ η x ^ (p - 1) * (v x + δ) ^ (1 - p) :=
      mul_nonneg (Real.rpow_nonneg (hη0 x) _) (Real.rpow_nonneg hU.le _)
    have ha0 : 0 ≤ η x * (len (G x) / (v x + δ)) := mul_nonneg (hη0 x) (div_nonneg hl0 hU.le)
    have hκν : 0 ≤ κ * ν := mul_nonneg hκ0.le hν.le
    rw [hJ2x x, hFv _ hvx]
    calc η x ^ (p - 1) * (v x + δ) ^ (1 - p) *
          dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1))
        ≤ η x ^ (p - 1) * (v x + δ) ^ (1 - p) *
          (len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (PLaplace.dot_le _ _) hm0
      _ ≤ η x ^ (p - 1) * (v x + δ) ^ (1 - p) *
          (κ * ν * len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hx (G x)).2 hD0) hm0
      _ = κ * ν * ((η x * (len (G x) / (v x + δ))) ^ (p - 1) *
          len (fun i => fderiv ℝ η x (Pi.single i 1))) := by
          rw [Real.mul_rpow (hη0 x) (div_nonneg hl0 hU.le), Real.div_rpow hl0 hU.le,
            show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hU.le]
          ring
      _ ≤ κ * ν * (s * (η x * (len (G x) / (v x + δ))) ^ p +
          s ^ (1 - p) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) :=
          mul_le_mul_of_nonneg_left (PLaplace.young_mul_rpow hp1 hs0 ha0 hD0) hκν
      _ = κ * ν * s * (η x ^ p * (len (G x) / (v x + δ)) ^ p) +
          κ * ν * s ^ (1 - p) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
          rw [Real.mul_rpow (hη0 x) (div_nonneg hl0 hU.le)]
          ring
  -- integrability of the two sides
  have hvm : AEMeasurable v (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    (hvG.1 W hVc hVQ).aestronglyMeasurable.aemeasurable
  have he_meas : AEStronglyMeasurable (fun x => η x ^ p * (len (G x) / (v x + δ)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    ((hη.continuous.measurable.pow_const p).aemeasurable.mul
      ((hlenV.aestronglyMeasurable.aemeasurable.div (hvm.add_const δ)).pow_const
          p)).aestronglyMeasurable
  have he_int : Integrable (fun x => η x ^ p * (len (G x) / (v x + δ)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    refine (hJ1int.div_const ((p - 1) * ν)).mono' he_meas ?_
    filter_upwards [hlow] with x hx
    rw [Real.norm_of_nonneg hx.1, le_div_iff₀ (mul_pos hpm hν)]
    linarith [hx.2]
  have hB_cont : Continuous fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  have hB_supp : HasCompactSupport fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine (hηc.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot, Real.zero_rpow hp0]
  have hB_int : Integrable (fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    (hB_cont.integrable_of_hasCompactSupport hB_supp).integrableOn
  -- the integral inequalities
  have h1 : (p - 1) * ν * ∫ x in thickening (d₀ / 2) (tsupport η),
      η x ^ p * (len (G x) / (v x + δ)) ^ p ≤
      ∫ x in thickening (d₀ / 2) (tsupport η), J1 x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (he_int.const_mul _) hJ1int (hlow.mono fun x hx => hx.2)
  have h2 : (∫ x in thickening (d₀ / 2) (tsupport η), J1 x) ≤
      p * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    linarith [hSμ, hSeq]
  have h3 : (∫ x in thickening (d₀ / 2) (tsupport η), J2 x) ≤
      κ * ν * s * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * (len (G x) / (v x + δ)) ^ p) +
      κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (he_int.const_mul _) (hB_int.const_mul _)]
    exact integral_mono_ae hJ2int ((he_int.const_mul _).add (hB_int.const_mul _)) hup
  -- back to `Q`
  have hXQ : (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * (len (G x) / (v x + δ)) ^ p) =
      ∫ x in thickening (d₀ / 2) (tsupport η), η x ^ p * (len (G x) / (v x + δ)) ^ p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    change η x ^ p * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), Real.zero_rpow hp0, zero_mul]
  have hYQ : (∫ x in (Q : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      ∫ x in thickening (d₀ / 2) (tsupport η),
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    have h0 : fderiv ℝ η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT (tsupport_fderiv_subset ℝ h))
    change len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p = 0
    simp [h0, len, dot, Real.zero_rpow hp0]
  rw [hXQ, hYQ]
  -- absorb
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
  have h5 : p * (κ * ν * s * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * (len (G x) / (v x + δ)) ^ p) +
      κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      (p * κ * s) * ν * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * (len (G x) / (v x + δ)) ^ p) +
      p * κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by ring
  rw [h5, hps] at h4
  have h6 : ν * ((p - 1) * ∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * (len (G x) / (v x + δ)) ^ p) ≤
      ν * (2 * p * κ * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) := by
    linarith
  have h7 := le_of_mul_le_mul_left h6 hν
  rw [div_mul_eq_mul_div, le_div_iff₀ hpm]
  linarith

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
