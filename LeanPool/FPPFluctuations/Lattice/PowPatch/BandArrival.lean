/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.BandSample
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm

/-! The arrival at a band point is earlier than the arrival at the switch. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph StripCompetition

/-- A sample on the incoming minimizing prefix reaches the band for much less than the cost
of following the prefix to the switch. This gives a strict arrival gap greater than three. -/
theorem powPatch_band_arrival_drop (μ : PtNorm 1) (A a : ℝ) (hA : 0 < A) (ha : 0 < a) :
    ∃ ε₀ S₀ : ℝ, 0 < ε₀ ∧ 12 ≤ S₀ ∧ ∀ {ε S : ℝ} {n K : ℕ} {ω : Config 1}
      {I J : Finset ℤ} {G H f : ℤ → ℝ} {c : ℝ} {j y : ℤ}
      (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) {s r : ℕ} {e : Pt 1} {x : Vertex 1},
      0 < ε → ε ≤ ε₀ → S₀ ≤ S → 2 ≤ n → I.Nonempty → s ≤ r → r ≤ q.length →
      let z := q.getVert r
      let C := powCompetition n I J G H f
      ‖e‖ = 1 → IsStripWalk 0 n q → (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω (vtx 0 j) (vtx n y) →
      4 * S ≤ ‖point (q.getVert s) - point z‖ →
      (∀ k, s ≤ k → k ≤ r → ‖point (q.getVert k) - point z‖ ≤ 5 * S) →
      PowHalfLineNear q r z e S ε → PowRegularFrom μ n z K A a (Real.sqrt S) ω →
      InStrip 0 n x → PowPatchBand z e S ε x →
      (∀ k ≤ r, C.D ω c (q.getVert k) = ((H j + c : ℝ) : EReal) +
        (stripTime 0 n ω (vtx 0 j) (q.getVert k) : EReal)) →
      C.D ω c x + (3 : EReal) < C.D ω c z := by
  obtain ⟨b, _, hb, _, hμ⟩ := PtNorm.exists_bounds μ
  let d := b / (40 * A)
  have hd : 0 < d := by positivity
  obtain ⟨M, hM, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  let ε₀ := min (1 / 100) (b / (24 * A))
  let S₀ := max 12 (max M (8 * (4 * b + A + 4) / b))
  refine ⟨ε₀, S₀, lt_min (by norm_num) (by positivity), le_max_left _ _, ?_⟩
  intro ε S n K ω I J G H f c j y q s r e x hε hε₀ hS₀ hn hI hsr hr z C he hq hcost hstart
    hball hray hreg hx hband hD
  have hS : 12 ≤ S := (le_max_left 12 _).trans hS₀
  have hSp : 0 < S := by linarith only [hS]
  have hεsmall : ε ≤ 1 / 100 := hε₀.trans (min_le_left _ _)
  obtain ⟨k, hkr, hk₁, hk₂, hkx⟩ :=
    powPatch_exists_band_sample q hsr hr he hS hε hεsmall hstart hball hray hband
  let w := q.getVert k
  have hw : InStrip 0 n w := contact_support_inStrip q hq
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q k)
  have hz : InStrip 0 n z := contact_support_inStrip q hq
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hn' : 2 ≤ C.N := by
    change (2 : ℤ) ≤ n
    exact_mod_cast hn
  have hI' : C.I₁.Nonempty := hI
  have hxz := (powPatch_band_margins he hS hε (by linarith only [hεsmall]) hband).1
  have hMR : M ≤ 5 * S := (le_max_left M _).trans ((le_max_right 12 _).trans
      (hS₀.trans (by linarith only [hS])))
  have hl : Real.sqrt S ≤ 5 * S := (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only
  [hS]))).trans
    (by linarith only [hS])
  have hzx : ‖point x - point z‖ ≤ 5 * S := hxz.trans (by linarith only [hS])
  obtain ⟨p, hp, hpd⟩ := (hlocal hz hreg hMR hl hk₂ hzx).2.2 hw hx
  have hdwx : contactDist n ω w x ≤ A * (1 + 3 * ε * S + d * (5 * S)) := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 n ω p hp)
    rw [ENNReal.coe_toReal] at h
    exact h.trans (hpd.trans (mul_le_mul_of_nonneg_left (add_le_add_left hkx _) hA.le))
  have hdwz : b * (S - 4) - A * d * (5 * S) ≤ contactDist n ω w z := by
    have hpass := ENNReal.toReal_mono (contact_stripTime_lt_top hn' ω hw hz).ne
      (passageTime_le_stripTime 0 n ω w z)
    rw [ENNReal.coe_toReal] at hpass
    have hnorm := (hμ (point z - point w)).1
    have hnorm' : S - 4 ≤ ‖point z - point w‖ := (norm_sub_rev _ _).trans_ge hk₁
    have hzero : ‖point z - point z‖ ≤ 5 * S := by
      rw [sub_self, norm_zero]
      positivity
    have h := (abs_le.mp (hlocal hz hreg hMR hl hk₂ hzero).1).1
    change (passageTime ω w z : ℝ) ≤ contactDist n ω w z at hpass
    linarith only [hpass, hnorm, h, mul_le_mul_of_nonneg_left hnorm' hb.le]
  have hsaving : contactDist n ω w x + 3 < contactDist n ω w z := by
    have hd' : A * d = b / 40 := by dsimp [d]; field_simp
    have hε' := (le_div_iff₀ (by positivity : 0 < 24 * A)).mp (hε₀.trans (min_le_right _ _))
    have hsmall := mul_le_mul_of_nonneg_right hε' hSp.le
    have hscale := (div_le_iff₀ hb).mp ((le_max_right M (8 * (4 * b + A + 4) / b)).trans
      ((le_max_right 12 _).trans hS₀))
    have hh := congrArg (fun t : ℝ => t * S) hd'
    linarith only [hdwx, hdwz, hsmall, hscale, hh, hb, hA]
  obtain ⟨hqpre, _, hqcost, _⟩ := powPatch_strip_split q hq hcost r
  have hwpre : w ∈ (q.take r).support := by
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨k, ?_, ?_⟩
    · rw [Walk.take_getVert, min_eq_right hkr]
    · rw [Walk.take_length]
      exact le_min hkr (hkr.trans hr)
  have hsrc : InStrip 0 n (vtx 0 j) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hadd := contactDist_add_of_mem_support hn' ω hsrc hz (q.take r) hqpre hqcost hwpre
  change contactDist n ω (vtx 0 j) w + contactDist n ω w z = contactDist n ω (vtx 0 j) z at hadd
  have hDeq (m : ℕ) (hm : m ≤ r) {u : Vertex 1} (hu : InStrip 0 n u) (heq : u = q.getVert m) :
      (C.D ω c u).toReal = H j + c + contactDist n ω (vtx 0 j) u := by
    apply EReal.coe_injective
    have hn₀ : (2 : ℤ) ≤ n := hn'
    rw [EReal.coe_add, contactD_coe hn' hI' ω c hu, contactDist_coe hn₀ ω hsrc hu, heq]
    exact hD m hm
  have hDw := hDeq k hkr hw rfl
  have hDz := hDeq r le_rfl hz rfl
  have hDx := contactD_le_add_dist hn' hI' ω c hw hx
  change (C.D ω c x).toReal ≤ (C.D ω c w).toReal + contactDist n ω w x at hDx
  have h := show (C.D ω c x).toReal + 3 < (C.D ω c z).toReal by
    linarith only [hDx, hDw, hDz, hadd, hsaving]
  rw [← EReal.coe_lt_coe_iff, EReal.coe_add, contactD_coe hn' hI' ω c hx,
    contactD_coe hn' hI' ω c hz] at h
  exact h

end FPPLattice
