/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Potential.CapEnergy
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn

import LeanPool.SolaUnique.Paper.Prelim.Finite.Local
import LeanPool.SolaUnique.Paper.Prelim.Potential.CapPrecise
import LeanPool.SolaUnique.Library.Common.Potential.SmoothCutoff
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Truncation

/-! # Potential: Full Representative -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem coe_clamp_toReal (a : EReal) (k : ℝ) :
    (((max ((-k : ℝ) : EReal) (min (k : EReal) a)).toReal : ℝ) : EReal) =
      max ((-k : ℝ) : EReal) (min (k : EReal) a) := by
  apply EReal.coe_toReal
  · exact (max_lt (EReal.coe_lt_top _) ((min_le_left _ _).trans_lt (EReal.coe_lt_top _))).ne
  · exact ((EReal.bot_lt_coe (-k)).trans_le (le_max_left _ _)).ne'

private theorem superharmonic_restrict {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {hbc : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hbc u)
    (hfin : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤)
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) :
    IsSuperharmonic D p hp hpn b (hbc.mono hDQ) u := by
  refine ⟨fun x hx => hu.1 x (hDQ hx), hu.2.1.mono hDQ, ?_, ?_⟩
  · intro x hx
    let E := connectedComponentIn (D : Set (Fin n → ℝ)) x
    have hE : IsOpen E := D.isOpen.connectedComponentIn
    have hEpos : 0 < volume E := hE.measure_pos volume ⟨x, mem_connectedComponentIn hx⟩
    have hfinE := ae_restrict_of_ae_restrict_of_subset
      ((connectedComponentIn_subset (D : Set (Fin n → ℝ)) x).trans hDQ) hfin
    by_contra! h
    have hFalse : ∀ᵐ y ∂volume.restrict E, False := by
      filter_upwards [hfinE, ae_restrict_mem hE.measurableSet] with y hy hyE
      exact hy (h y hyE)
    exact hEpos.ne' (by simpa using ae_iff.mp hFalse)
  · intro V hVc hVD f hf hsol hbd
    exact hu.2.2.2 V hVc (hVD.trans hDQ) f hf hsol hbd

private theorem eq_of_symmetric_caps (H : ℝ) {a b : EReal}
    (h : ∀ j : ℕ,
      (max ((-((j : ℝ) + H) : ℝ) : EReal) (min (((j : ℝ) + H : ℝ) : EReal) a)).toReal =
      (max ((-((j : ℝ) + H) : ℝ) : EReal) (min (((j : ℝ) + H : ℝ) : EReal) b)).toReal) :
    a = b := by
  have separate {v w : EReal} (hvw : v < w) : ∃ j : ℕ,
      (max ((-((j : ℝ) + H) : ℝ) : EReal) (min (((j : ℝ) + H : ℝ) : EReal) v)).toReal <
      (max ((-((j : ℝ) + H) : ℝ) : EReal) (min (((j : ℝ) + H : ℝ) : EReal) w)).toReal := by
    obtain ⟨c, hvc, hcw⟩ := EReal.lt_iff_exists_real_btwn.mp hvw
    obtain ⟨j, hj⟩ := exists_nat_gt (|c| - H)
    have hl : -((j : ℝ) + H) < c := by linarith only [hj, neg_abs_le c]
    have hr : c < (j : ℝ) + H := by linarith only [hj, le_abs_self c]
    refine ⟨j, EReal.coe_lt_coe_iff.mp ?_⟩
    rw [coe_clamp_toReal v _, coe_clamp_toReal w _]
    exact (max_lt (EReal.coe_lt_coe_iff.mpr hl) ((min_le_right _ _).trans_lt hvc)).trans
      ((lt_min (EReal.coe_lt_coe_iff.mpr hr) hcw).trans_le (le_max_right _ _))
  rcases lt_trichotomy a b with hab | hab | hba
  · obtain ⟨j, hj⟩ := separate hab
    exact (hj.ne (h j)).elim
  · exact hab
  · obtain ⟨j, hj⟩ := separate hba
    exact (hj.ne (h j).symm).elim

/-- `thm:potential#full-representative`. The representative supplied by
the local truncation lemma agrees with the superharmonic function and is finite quasi everywhere.
Every extended-real function with the prescribed quasi continuous symmetric caps agrees with it
quasi everywhere. -/
theorem thm_potential.full_representative {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    let Rep := fun ut : (Fin n → ℝ) → EReal =>
      ∀ (k : ℝ) (hk : 0 < k),
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ))
          (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) ∧
        (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)
          =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (u x).toReal)
    (∃ ut : (Fin n → ℝ) → EReal, Rep ut ∧
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x = ut x ∧ ut x ≠ ⊤ ∧ ut x ≠ ⊥)) ∧
    ∀ ut : (Fin n → ℝ) → EReal, Rep ut →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x = ut x) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro Rep
  have hp1 : 1 < p := by linarith
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨_, _, hfin, _, hR, _⟩ := riesz Q p hp hpn b ⟨ν, Λ, hb⟩ u hu
  obtain ⟨μ, hμ, -⟩ := hR
  obtain ⟨G, hG, -⟩ := hμ.2.2.2
  obtain ⟨htrunc, _, hbound⟩ := cap_energy Q p hp hpn ν Λ b hb u hu G hG
  obtain ⟨ut, hut, hutf⟩ := lem_finite.local p hp hpn Q (fun x => (u x).toReal) hG.1 htrunc
  have hfinite := (hutf fun K hK hKQ => by
    obtain ⟨C, _, hC⟩ := hbound K hK hKQ
    exact ⟨C, hC⟩).2
  have identify : ∀ z : (Fin n → ℝ) → EReal, Rep z →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x = z x) := by
    intro z hz
    let : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
    have hpatch : ∀ j : ℕ, ∃ D : TopologicalSpace.Opens (Fin n → ℝ),
        (Subtype.val : Q → Fin n → ℝ) '' compactCovering Q j ⊆ (D : Set (Fin n → ℝ)) ∧
        IsCompact (closure (D : Set (Fin n → ℝ))) ∧ closure (D : Set (Fin n → ℝ)) ⊆ Q := by
      intro j
      exact exists_open_between_compact_and_open
        ((isCompact_compactCovering Q j).image continuous_subtype_val)
        (Set.image_subset_iff.mpr fun x _ => x.2)
    choose D hcover hcompact hclosure using hpatch
    have heq (j : ℕ) :
        QuasiEverywhereOn p (D j : Set (Fin n → ℝ)) (fun x => u x = z x) := by
      let S := D j
      have hSQ : (S : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans (hclosure j)
      have hs := superharmonic_restrict hu hfin hSQ
      have hfinS := ae_restrict_of_ae_restrict_of_subset hSQ hfin
      obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ x ∈ closure (S : Set (Fin n → ℝ)), (m : EReal) ≤ u x := by
        by_cases hne : (closure (S : Set (Fin n → ℝ))).Nonempty
        · exact Testing.KT2_exists_lower hu.2.1 hu.1 (hcompact j) hne (hclosure j)
        · exact ⟨0, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
      obtain ⟨J, hJ⟩ := exists_nat_gt (-m)
      let H : ℝ := (J : ℝ) + 1
      let k : ℕ → ℝ := fun i => (i : ℝ) + H
      have hkm (i : ℕ) : -k i ≤ m := by
        dsimp only [k, H]
        linarith only [hJ, Nat.cast_nonneg (α := ℝ) i]
      have hk (i : ℕ) : 0 < k i := by dsimp only [k, H]; positivity
      have hclamp (i : ℕ) (x : Fin n → ℝ) (hx : x ∈ (S : Set (Fin n → ℝ))) :
          (max ((-k i : ℝ) : EReal) (min (k i : EReal) (u x))).toReal =
            (min (u x) (k i : EReal)).toReal := by
        rw [max_eq_right (le_min
          (EReal.coe_le_coe_iff.mpr (by linarith only [hk i]))
          ((EReal.coe_le_coe_iff.mpr (hkm i)).trans (hm x (subset_closure hx)))),
          min_comm]
      have hall (i : ℕ) : QuasiEverywhereOn p (S : Set (Fin n → ℝ)) (fun x =>
          (max ((-k i : ℝ) : EReal) (min (k i : EReal) (u x))).toReal =
          (max ((-k i : ℝ) : EReal) (min (k i : EReal) (z x))).toReal) := by
        let f := fun x => (max ((-k i : ℝ) : EReal) (min (k i : EReal) (z x))).toReal
        obtain ⟨hfqc, hfae⟩ := hz (k i) (hk i)
        have hfS : IsQuasiContinuousOn p (S : Set (Fin n → ℝ)) f := by
          intro ε hε
          obtain ⟨B, hBo, hBc, hcont⟩ := hfqc ε hε
          exact ⟨B, hBo, hBc, hcont.mono (Set.sdiff_subset_sdiff_left hSQ)⟩
        have hFa : f =ᵐ[volume.restrict (S : Set (Fin n → ℝ))]
            fun x => (min (u x) (k i : EReal)).toReal := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hSQ hfae, hfinS,
            ae_restrict_mem S.isOpen.measurableSet] with x hxf hxt hx
          have hcoe := EReal.coe_toReal hxt (hu.1 x (hSQ hx))
          have hmk : -k i ≤ (u x).toReal := EReal.coe_le_coe_iff.mp
            ((EReal.coe_le_coe_iff.mpr (hkm i)).trans ((hm x (subset_closure hx)).trans_eq
                hcoe.symm))
          have hv : (min (u x) (k i : EReal)).toReal = min (u x).toReal (k i) := by
            rcases le_total (u x).toReal (k i) with h | h
            · rw [min_eq_left (hcoe ▸ EReal.coe_le_coe_iff.mpr h), min_eq_left h]
            · rw [min_eq_right (hcoe ▸ EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe,
                min_eq_right h]
          change f x = _
          rw [show f x = trunc (k i) (hk i) (u x).toReal from hxf, hv, trunc,
            max_eq_right (le_min hmk (by linarith only [hk i]))]
        have hqe := cap_precise S p hp hpn b (IsCenteredField.mono hSQ ⟨ν, Λ, hb⟩)
          u hs (k i) f hfS hFa
        exact Testing.KT2_qe_mono hp1 hqe (fun x hx he => (hclamp i x hx).trans he.symm)
      exact Testing.KT2_qe_mono hp1 (Testing.KT2_qe_all hp1 hall) (fun _ _ h =>
          eq_of_symmetric_caps H h)
    refine isPolar_mono (F := ⋃ j, {x | x ∈ (D j : Set (Fin n → ℝ)) ∧ ¬ u x = z x})
      ?_ (isPolar_iUnion hp1 heq)
    rintro x ⟨hx, hne⟩
    let xQ : Q := ⟨x, hx⟩
    have hxcover : xQ ∈ ⋃ j, compactCovering Q j := by rw [iUnion_compactCovering]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxcover
    exact Set.mem_iUnion.mpr ⟨j, hcover j ⟨xQ, hj, rfl⟩, hne⟩
  exact ⟨⟨ut, hut, Testing.KT2_qe_and hp1 (identify ut hut) hfinite⟩, identify⟩

end PLaplace.Paper
