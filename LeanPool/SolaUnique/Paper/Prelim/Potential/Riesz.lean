/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import Mathlib.MeasureTheory.Function.EssSup
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.Potential.CapPrecise
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Envelope
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint

/-!
# Riesz measure and the upper caps of a superharmonic function (`thm:potential#riesz`)

Part (p-b) of Proposition `thm:potential`:
"Let `u` be `b`-superharmonic in `Q`. Then `u(x) = ess liminf_{y→x} u(y)` holds for every `x ∈ Q`;
for every `k ∈ ℝ` the function `min{u, k}` belongs to `W^{1,p}_loc(Q)` and is a weak supersolution
in `Q`; `u ∈ W^{1,s}_loc(Q)` for every `1 ≤ s < s*`; and there exists a unique nonnegative Radon
measure `μ = μ[u]` on `Q`, the Riesz measure of `u`, such that `∫_Q b(x,Du)·Dφ dx = ∫_Q φ dμ`
holds for all `φ ∈ C_c^∞(Q)`. Moreover, for every `k ∈ ℝ` the function `min{u, k}` coincides
quasi everywhere in `Q` with its quasi continuous representative."

The clause (p-b) of `thm_potential`, word for word, for a centered field `b` in `Q`
(`IsCenteredField`; the constants `ν, Λ` are not used by this clause). As there:
`ess liminf_{y→x} u(y) = lim_{r→0} ess inf_{B_r(x)} u`; `u` is finite a.e. in `Q`, and
`u ∈ W^{1,s}_loc(Q)` with one weak gradient for all `s`; the Riesz measure is
`Positive.IsRieszMeasure` (a regular locally finite measure on `Q` with the identity for the
smooth tests); the last sentence is for every quasi continuous representative on `Q`.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ContDiff

namespace PLaplace.Paper

private theorem memLpLoc_gradient_sub_one {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLpLoc D p (by linarith) G) : MemLpLoc D (p - 1) (by linarith) G := by
  intro V hVc hVD
  let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  exact (hG V hVc hVD).mono_exponent (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))

private theorem centered_structure {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    (0 < ν ∧ ν ≤ Λ) ∧ Positive.StructureOn Q p ν Λ b ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
        0 < dot (b x z - b x w) (z - w)) := by
  have hνΛ : 0 < ν ∧ ν ≤ Λ := ⟨hb.2.1, hb.2.2.1.trans hb.2.2.2.1⟩
  have hstr : Positive.StructureOn Q p ν Λ b := by
    refine ⟨by linarith, hb.1, ?_⟩
    filter_upwards [(fieldlem Q p hp hpn ν Λ b hb).1, hb.2.2.2.2] with x hx hg
    exact fun z => ⟨hx.2 z, (hg z z z).1⟩
  have hmono : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
      0 < dot (b x z - b x w) (z - w) := by
    filter_upwards [hb.2.2.2.2] with x hx z w hzw
    have hlen : 0 < len (z - w) :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)).trans_le (norm_le_len _)
    exact (mul_pos hνΛ.1 (Real.rpow_pos_of_pos hlen _)).trans_le (hx z z w).2
  exact ⟨hνΛ, hstr, hmono⟩

private theorem positive_superharmonic {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hνΛ : 0 < ν ∧ ν ≤ Λ) (hstr : Positive.StructureOn Q p ν Λ b)
    (hmono : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z w : Fin n → ℝ, z ≠ w →
      0 < dot (b x z - b x w) (z - w))
    {hbc : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hbc u) : Positive.IsSuperharmonic Q p b u := by
  have hsuper : Positive.IsSuperharmonic Q p b u := by
    refine ⟨⟨ν, Λ, hνΛ.1, hνΛ.1.trans_le hνΛ.2, hstr, hmono⟩, hstr.1,
      hu.1, hu.2.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyt⟩ := hu.2.2.1 x hx
      exact ⟨y, hy, hu.1 y (connectedComponentIn_subset _ _ hy), hyt⟩
    · intro D hDc hDQ f hf hsol hbd
      obtain ⟨G, ⟨_, hG, hsub⟩, ⟨_, _, hsup⟩⟩ := hsol
      refine hu.2.2.2 D hDc hDQ f hf ⟨G, hG, ?_⟩ hbd
      intro φ hφ hc hφD
      obtain ⟨χ, hχ, hχc, hχD, hχrange, U, _, hU, _, hχone⟩ :=
        exists_smooth_cutoff_eq_one D.isOpen hc hφD
      obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
      let ψ : (Fin n → ℝ) → ℝ := fun x => max M 0 * χ x
      have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul hχ
      have hψc : HasCompactSupport ψ := hχc.mul_left
      have hψD : tsupport ψ ⊆ (D : Set (Fin n → ℝ)) :=
        tsupport_mul_subset_right.trans hχD
      have hψ0 : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (le_max_right _ _) (hχrange x).1
      have hadd0 : ∀ x, 0 ≤ (φ + ψ) x := by
        intro x
        by_cases hx : x ∈ tsupport φ
        · have hbnd : -max M 0 ≤ φ x :=
            (neg_le_neg ((hM x).trans (le_max_left _ _))).trans (neg_abs_le _)
          change 0 ≤ φ x + max M 0 * χ x
          rw [hχone x (hU hx), mul_one]
          linarith only [hbnd]
        · change 0 ≤ φ x + ψ x
          rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
          exact hψ0 x
      have haddD := (tsupport_add φ ψ).trans (Set.union_subset hφD hψD)
      have eψ := le_antisymm (hsub ψ hψ hψc hψD hψ0).2 (hsup ψ hψ hψc hψD hψ0).2
      have eadd := le_antisymm (hsub (φ + ψ) (hφ.add hψ) (hc.add hψc) haddD hadd0).2
        (hsup (φ + ψ) (hφ.add hψ) (hc.add hψc) haddD hadd0).2
      have hfint := integrable_flux
        (Positive.SR4_memLpLoc_flux (hνΛ.1.trans_le hνΛ.2).le
          (structureOn_mono hstr (subset_closure.trans hDQ))
          (memLpLoc_gradient_sub_one hp hG.2.1)) hφ hc hφD
      have he : (fun x => dot (b x (G x)) (fun i => fderiv ℝ (φ + ψ) x (Pi.single i 1))) =
          fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) +
            dot (b x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
        funext x
        rw [fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
        exact dot_add_right _ _ _
      rw [he, integral_add hfint (hsup ψ hψ hψc hψD hψ0).1, eψ, add_zero] at eadd
      exact eadd
  exact hsuper


/-- `thm:potential#riesz`: for `b`-superharmonic `u` in `Q`, the pointwise
identity `u = ess liminf u`, the upper caps are weak supersolutions, `u ∈ W^{1,s}_loc(Q)` for
`1 ≤ s < s*`, the Riesz measure exists and is unique, and the upper caps agree quasi everywhere
with their quasi continuous representatives. -/
theorem thm_potential.riesz {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∀ x ∈ (Q : Set (Fin n → ℝ)),
      Tendsto (fun r => essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
        (𝓝[>] 0) (𝓝 (u x))) ∧
    (∀ k : ℝ,
      IsLocalWeakSolution Q p hp hpn b hbc (fun x => (min (u x) (k : EReal)).toReal) .gt) ∧
    (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤) ∧
    (∃ G : (Fin n → ℝ) → (Fin n → ℝ), ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc Q s hs (fun x => (u x).toReal) G) ∧
    (∃! μ : Measure Q, Positive.IsRieszMeasure Q b u μ) ∧
    (∀ (k : ℝ) (f : (Fin n → ℝ) → ℝ), IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        (fun x => (min (u x) (k : EReal)).toReal) →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
        (fun x => f x = (min (u x) (k : EReal)).toReal)) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hsuper := positive_superharmonic hνΛ hstr hmono hu
  have huLower := Positive.eq_lowerRep_of_bSuper ⟨hp, hpn⟩ hνΛ hstr hmono hsuper
  obtain ⟨hfin, -⟩ := Positive.finiteAE_locLp_of_bSuper ⟨hp, hpn⟩ hνΛ hstr hmono hsuper
  obtain ⟨G, hG, -⟩ := Positive.exists_weakGradient_upperCaps ⟨hp, hpn⟩ hνΛ hstr hmono hsuper
  refine ⟨?_, ?_, hfin.mono (fun _ hx => hx.2), ⟨G, hG⟩,
    Positive.existsUnique_rieszMeasure ⟨hp, hpn⟩ hνΛ hstr hmono hsuper,
    thm_potential.cap_precise Q p hp hpn b ⟨ν, Λ, hb⟩ u hu⟩
  · intro x hx
    have hlim := Positive.tendsto_ballInf_lowerRep Q u hx
    have he := huLower hx
    change u x = ⨆ r : {r : ℝ // 0 < r},
      essInf u (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) at he
    rw [← he] at hlim
    refine hlim.congr' ?_
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp Q.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hsub : (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q :=
      (euclidBall_subset_ball x r).trans ((Metric.ball_subset_ball hr.2.le).trans hB)
    rw [Set.inter_eq_right.mpr hsub]
  · intro k
    obtain ⟨H, _, hH, hT⟩ := Positive.super_upperCap_of_bSuper ⟨hp, hpn⟩ hνΛ hstr hmono hsuper k
    exact ⟨H, hH, fun φ hφ hc hs h0 => (hT φ hφ hc hs h0).2⟩

end PLaplace.Paper

end
