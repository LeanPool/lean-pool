/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Precise
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure

/-!
# The upper caps of a superharmonic function are quasi everywhere precise
(`thm:potential#cap-precise`)

The last sentence of part (p-b) of Proposition `thm:potential`, from its proof: "Moreover, for every
`k ∈ ℝ` the function `min{u, k}` coincides quasi everywhere
in `Q` with its quasi continuous representative." The proof shows
`lim_{r→0} ⨍_{B_r(x)} |v(y) - v(x)| dy = 0` at every `x ∈ Q` for `v = min{u, k}` by the weak
Harnack inequality, and concludes by `(eq:lebesgue)` of Lemma `lem:qc`.

The last conjunct of the clause (p-b) of `thm_potential`, word for word, for a centered field `b`
in `Q` (`IsCenteredField`) and a `b`-superharmonic `u`: every quasi continuous representative `f`
on `Q` of `min{u, k}` equals it quasi everywhere in `Q`. Since `u ≠ -∞` on `Q`, `min{u, k}` is
real on `Q` and is read through `EReal.toReal`.
-/

@[expose] public section

open MeasureTheory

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


/-- `thm:potential#cap-precise`: for `b`-superharmonic `u` in `Q` and every
`k ∈ ℝ`, `min{u, k}` coincides quasi everywhere in `Q` with each of its quasi continuous
representatives. -/
theorem thm_potential.cap_precise {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ (k : ℝ) (f : (Fin n → ℝ) → ℝ), IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        (fun x => (min (u x) (k : EReal)).toReal) →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
        (fun x => f x = (min (u x) (k : EReal)).toReal) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro k f hf hae
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hsuper := positive_superharmonic hνΛ hstr hmono hu
  refine (Positive.upperCap_precise ⟨hp, hpn⟩ hνΛ hstr hmono hsuper k).2.2 f hae ?_
  intro D _ hD ε hε
  obtain ⟨S, hSo, hSc, hcont⟩ := hf ε hε
  exact ⟨S, hSo, hSc, hcont.mono (Set.sdiff_subset_sdiff_left (subset_closure.trans hD))⟩

end PLaplace.Paper

end
