/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FromCaps
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure

/-!
# Superharmonic representative of the upper caps (`thm:potential#representative-exists`)

Part (p-a) of Proposition `thm:potential`:
"Let `v : Q → ℝ` be a measurable function which is finite almost everywhere. Assume that for every
`k > 0` the function `min{v, k}` belongs to `W^{1,p}_loc(Q)` and is a weak supersolution in `Q`.
Then there exists a `b`-superharmonic function `u` in `Q` such that `u = v` almost everywhere."

The clause (p-a) of `thm_potential`, word for word, for a centered field `b` in `Q`
(`IsCenteredField`; the constants `ν, Λ` of `thm_potential` are not used by this clause). `v` is
real valued, so it is finite everywhere; measurable is `AEMeasurable` on `Q`. The weak
supersolution property `IsLocalWeakSolution … .gt` contains the membership in `W^{1,p}_loc(Q)`.
-/

@[expose] public section

open MeasureTheory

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


/-- `thm:potential#representative-exists`: a measurable `v` all of whose
upper caps `min{v, k}`, `k > 0`, are weak supersolutions in `Q` has a `b`-superharmonic
representative. -/
theorem thm_potential.representative_exists {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (v : (Fin n → ℝ) → ℝ)
    (hv : AEMeasurable v (volume.restrict (Q : Set (Fin n → ℝ))))
    (hcap : ∀ k : ℝ, 0 < k → IsLocalWeakSolution Q p hp hpn b hbc (fun x => min (v x) k) .gt) :
    ∃ u : (Fin n → ℝ) → EReal, IsSuperharmonic Q p hp hpn b hbc u ∧
      u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] fun x => (v x : EReal) := by
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hΛ : 0 ≤ Λ := (hνΛ.1.trans_le hνΛ.2).le
  have hcaps : ∀ k : ℝ, 0 < k → ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      Positive.IsSupersolution Q p b (fun x => (min (v x : EReal) (k : EReal)).toReal) G := by
    intro k hk
    obtain ⟨G, hG, hT⟩ := hcap k hk
    have hc : (fun x => (min (v x : EReal) (k : EReal)).toReal) = fun x => min (v x) k := by
      funext x
      rcases le_total (v x) k with h | h
      · rw [min_eq_left (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, min_eq_left h]
      · rw [min_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, min_eq_right h]
    rw [hc]
    have hF := Positive.SR4_memLpLoc_flux hΛ hstr (memLpLoc_gradient_sub_one hp hG.2.1)
    exact ⟨G, by linarith, hG, fun φ hφ hφc hφQ hφ0 =>
      ⟨integrable_flux hF hφ hφc hφQ, hT φ hφ hφc hφQ hφ0⟩⟩
  have hvE : AEMeasurable (fun x => (v x : EReal)) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    measurable_coe_real_ereal.comp_aemeasurable hv
  obtain ⟨hae, hu, -⟩ := Positive.lowerRep_of_upperCaps ⟨hp, hpn⟩ hνΛ hstr hmono hvE
    (ae_of_all _ fun x => ⟨EReal.coe_ne_bot (v x), EReal.coe_ne_top (v x)⟩) hcaps
  refine ⟨_, ⟨hu.2.2.1, hu.2.2.2.1, ?_, ?_⟩, hae⟩
  · intro x hx
    obtain ⟨y, hy, _, hyt⟩ := hu.2.2.2.2.1 x hx
    exact ⟨y, hy, hyt⟩
  · intro D hDc hDQ f hf hsol hbd
    obtain ⟨G, hG, hT⟩ := hsol
    have hsub : (D : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hDQ
    have hF := Positive.SR4_memLpLoc_flux hΛ (structureOn_mono hstr hsub)
      (memLpLoc_gradient_sub_one hp hG.2.1)
    exact hu.2.2.2.2.2 D hDc hDQ f hf ⟨G,
      ⟨by linarith, hG, fun φ hφ hc hs _ => ⟨integrable_flux hF hφ hc hs, (hT φ hφ hc hs).le⟩⟩,
      ⟨by linarith, hG, fun φ hφ hc hs _ => ⟨integrable_flux hF hφ hc hs, (hT φ hφ hc hs).ge⟩⟩⟩ hbd

end PLaplace.Paper

end
