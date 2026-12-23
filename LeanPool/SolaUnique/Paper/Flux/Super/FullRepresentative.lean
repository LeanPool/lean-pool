/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Potential.CapPrecise
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Paper.Prelim.Finite.Local
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Truncation
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives

/-! # Super: Full Representative -/

public section

open Filter MeasureTheory Set Topology

namespace PLaplace.Paper

private theorem superharmonic_restrict {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n} {b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {hb : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hb u)
    (hfin : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤)
    (hVQ : (V : Set (Fin n → ℝ)) ⊆ Q) :
    IsSuperharmonic V p hp hpn b (hb.mono hVQ) u := by
  refine ⟨fun x hx => hu.1 x (hVQ hx), hu.2.1.mono hVQ, ?_, ?_⟩
  · intro x hx
    let W := connectedComponentIn (V : Set (Fin n → ℝ)) x
    have hW : W ⊆ (Q : Set (Fin n → ℝ)) := (connectedComponentIn_subset _ _).trans hVQ
    have ho : IsOpen W := V.isOpen.connectedComponentIn
    have hxW : x ∈ W := mem_connectedComponentIn hx
    have : (ae (volume.restrict W)).NeBot :=
      ae_restrict_neBot.2 (ho.measure_pos volume ⟨x, hxW⟩).ne'
    exact ((ae_restrict_mem ho.measurableSet).and
      (ae_restrict_of_ae_restrict_of_subset hW hfin)).exists
  · intro D hD hDV f hf hsol hfront
    exact hu.2.2.2 D hD (hDV.trans hVQ) f hf hsol hfront

private theorem toReal_upper_cap_inj {a : EReal} {k t : ℝ} (ha : a ≠ ⊥) (ht : t < k)
    (h : (min a (k : EReal)).toReal = t) : a = (t : EReal) := by
  have hb : min a (k : EReal) ≠ ⊥ :=
    (lt_min (bot_lt_iff_ne_bot.mpr ha) (EReal.bot_lt_coe k)).ne'
  have ht' : min a (k : EReal) ≠ ⊤ :=
    ((min_le_right _ _).trans_lt (EReal.coe_lt_top k)).ne
  have he : min a (k : EReal) = (t : EReal) := by
    rw [← EReal.coe_toReal ht' hb, h]
  rcases le_total a (k : EReal) with ha' | ha'
  · rwa [min_eq_left ha'] at he
  · rw [min_eq_right ha'] at he
    exact False.elim (ht.ne (EReal.coe_eq_coe_iff.mp he.symm))

/-- `lem:super#full-representative`: the full truncation
representative of the limit agrees quasi everywhere with its superharmonic representative
and is finite quasi everywhere. -/
theorem lem_super.full_representative {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hb : IsCenteredField Q p hp hpn b) (v : (Fin n → ℝ) → ℝ)
    (hv : MemLpLoc Q 1 le_rfl v) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hb u)
    (huv : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] fun x => (v x : EReal))
    (hcap : ∀ k : ℝ, 0 < k → IsLocalWeakSolution Q p hp hpn b hb (fun x => min (v x) k) .gt)
    (hlower : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, -C ≤ v x)
    (henergy : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ (k : ℝ) (hk : 0 < k) (G : (Fin n → ℝ) → Fin n → ℝ),
        MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ C * k) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ U : (Fin n → ℝ) → EReal,
      (∀ (k : ℝ) (hk : 0 < k) (wt : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => wt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => U x = u x ∧ U x ≠ ⊤ ∧ U x ≠ ⊥) := by
  classical
  have hp1 : 1 < p := by linarith
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  have htrunc (k : ℝ) (hk : 0 < k) : ∃ G : (Fin n → ℝ) → Fin n → ℝ,
      MemSobolevLoc Q p hp1.le (fun x => trunc k hk (v x)) G := by
    obtain ⟨G, hG, -⟩ := hcap k hk
    refine ⟨_, memSobolevLoc_congr (trunc_locJet hp1.le k hk hG) (fun x _ => ?_) EventuallyEq.rfl⟩
    change max (-k) (min (min (v x) k) k) = max (-k) (min (v x) k)
    rw [min_eq_left (min_le_right _ _)]
  obtain ⟨U₀, hU₀, hfinite⟩ := lem_finite.local p hp hpn Q v hv htrunc
  have hU₀fin := (hfinite (by
    intro K hK hKQ
    obtain ⟨C, hC⟩ := henergy K hK hKQ
    refine ⟨|C|, fun k hk _ G hG => ?_⟩
    have hG1 : MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) G := by
      refine ⟨fun V hVc hVQ => ?_, fun V hVc hVQ => ?_, hG.2.2⟩
      all_goals
        have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
          isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
      · exact (hG.1 V hVc hVQ).mono_exponent (ENNReal.ofReal_le_ofReal hp1.le)
      · exact (hG.2.1 V hVc hVQ).mono_exponent (ENNReal.ofReal_le_ofReal hp1.le)
    exact (hC k hk G hG1).2.trans (by
      calc C * k ≤ |C| * k := mul_le_mul_of_nonneg_right (le_abs_self _) hk.le
        _ ≤ |C| * (1 + k) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))).2
  have huFin : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤ := by
    filter_upwards [huv] with x hx using hx.trans_ne (EReal.coe_ne_top _)
  intro U hU
  obtain ⟨K, hK, hKQ, hKK, hKcov⟩ := W2_exists_exhaustion Q
  let V (a : ℕ) : TopologicalSpace.Opens (Fin n → ℝ) := ⟨interior (K a), isOpen_interior⟩
  have hVK a : (V a : Set (Fin n → ℝ)) ⊆ K a := interior_subset
  have hVQ a := (hVK a).trans (hKQ a)
  have hcov : (Q : Set (Fin n → ℝ)) ⊆ ⋃ a, (V a : Set (Fin n → ℝ)) := by
    intro x hx
    obtain ⟨a, ha⟩ := hKcov x hx
    exact mem_iUnion.2 ⟨a + 1, hKK a ha⟩
  have hpatch a : QuasiEverywhereOn p (V a : Set (Fin n → ℝ))
      (fun x => U x = u x ∧ U x ≠ ⊤ ∧ U x ≠ ⊥) := by
    obtain ⟨C, hC⟩ := hlower (K a) (hK a) (hKQ a)
    -- Above the patch's lower-bound magnitude, the symmetric and upper truncations coincide a.e.
    let k (j : ℕ) : ℝ := max C 0 + (j : ℝ) + 1
    have hk j : 0 < k j := by dsimp [k]; positivity
    have hkC j : C ≤ k j := by dsimp [k]; linarith [le_max_left C 0, Nat.cast_nonneg (α := ℝ) j]
    let clip (t : ℝ) (a : EReal) := (max ((-t : ℝ) : EReal) (min (t : EReal) a)).toReal
    have hcl j : QuasiEverywhereOn p (V a : Set (Fin n → ℝ)) (fun x =>
        clip (k j) (U₀ x) = (min (u x) (k j : EReal)).toReal ∧
        clip (k j) (U₀ x) = clip (k j) (U x)) := by
      obtain ⟨hfqc, hfae⟩ := hU₀ (k j) (hk j)
      have htQ := hU (k j) (hk j) _ hfqc hfae
      have htV : QuasiEverywhereOn p (V a : Set (Fin n → ℝ)) (fun x =>
          clip (k j) (U₀ x) = clip (k j) (U x)) :=
        isPolar_mono (by
          intro x hx
          exact ⟨hVQ a hx.1, hx.2⟩) (show IsPolar p {x | x ∈ (Q : Set _) ∧
            ¬ clip (k j) (U₀ x) = clip (k j) (U x)} from htQ)
      refine Testing.KT2_qe_and hp1 ?_ htV
      refine thm_potential.cap_precise (V a) p hp hpn b (hb.mono (hVQ a)) u
        (superharmonic_restrict hu huFin (hVQ a)) (k j) _ (DMOP.DP1_qc_mono hfqc (hVQ a)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hVQ a) hfae,
        ae_restrict_of_ae_restrict_of_subset (hVQ a) huv,
        ae_restrict_of_ae_restrict_of_subset (hVK a) hC] with x hx1 hx2 hx3
      change clip (k j) (U₀ x) = trunc (k j) (hk j) (v x) at hx1
      rw [hx1, hx2]
      have hmin : min (v x : EReal) (k j : EReal) = (min (v x) (k j) : ℝ) := by
        rcases le_total (v x) (k j) with hh | hh
        · rw [min_eq_left hh, min_eq_left (EReal.coe_le_coe_iff.mpr hh)]
        · rw [min_eq_right hh, min_eq_right (EReal.coe_le_coe_iff.mpr hh)]
      rw [hmin, EReal.toReal_coe]
      exact max_eq_right (le_min ((neg_le_neg (hkC j)).trans hx3) (by linarith [hk j]))
    have hfinV : QuasiEverywhereOn p (V a : Set (Fin n → ℝ)) (fun x => U₀ x ≠ ⊤ ∧ U₀ x ≠ ⊥) :=
      isPolar_mono (by
        intro x hx
        exact ⟨hVQ a hx.1, hx.2⟩) (show IsPolar p {x | x ∈ (Q : Set _) ∧
          ¬ (U₀ x ≠ ⊤ ∧ U₀ x ≠ ⊥)} from hU₀fin)
    refine Testing.KT2_qe_mono hp1 (Testing.KT2_qe_and hp1 hfinV (Testing.KT2_qe_all hp1 hcl))
      (fun x hx ⟨h0, hall⟩ => ?_)
    obtain ⟨j, hj⟩ := exists_nat_gt |(U₀ x).toReal|
    have hjk : |(U₀ x).toReal| < k j := hj.trans (by dsimp [k]; linarith [le_max_right C 0])
    have hleft : -k j < (U₀ x).toReal := (abs_lt.mp hjk).1
    have hright : (U₀ x).toReal < k j := (abs_lt.mp hjk).2
    have he := EReal.coe_toReal h0.1 h0.2
    have hclip : clip (k j) (U₀ x) = (U₀ x).toReal := by
      calc
        clip (k j) (U₀ x) = clip (k j) ((U₀ x).toReal : EReal) := congrArg (clip (k j)) he.symm
        _ = (U₀ x).toReal := by
          change (max ((-(k j) : ℝ) : EReal) (min (k j : EReal) ((U₀ x).toReal : EReal))).toReal = _
          rw [min_eq_right (EReal.coe_le_coe_iff.mpr hright.le),
            max_eq_right (EReal.coe_le_coe_iff.mpr hleft.le), EReal.toReal_coe]
    have huEq : u x = U₀ x := by
      rw [← he]
      exact toReal_upper_cap_inj (hu.1 x (hVQ a hx)) hright ((hall j).1.symm.trans hclip)
    have hUEq : U x = U₀ x := by
      let z := max ((-(k j) : ℝ) : EReal) (min (k j : EReal) (U x))
      have hzl : ((-(k j) : ℝ) : EReal) ≤ z := le_max_left _ _
      have hzr : z ≤ (k j : EReal) := max_le (EReal.coe_le_coe_iff.mpr (by linarith [hk j]))
          (min_le_left _ _)
      have hZ := EReal.coe_toReal ((hzr.trans_lt (EReal.coe_lt_top _)).ne)
        ((EReal.bot_lt_coe _).trans_le hzl).ne'
      have hze : z = U₀ x := by
        rw [← hZ]
        exact (congrArg (fun t : ℝ => (t : EReal)) ((hall j).2.symm.trans hclip)).trans he
      have hlt : ((-(k j) : ℝ) : EReal) < U₀ x := he ▸ EReal.coe_lt_coe_iff.mpr hleft
      have hgt : U₀ x < (k j : EReal) := he ▸ EReal.coe_lt_coe_iff.mpr hright
      have hm : ((-(k j) : ℝ) : EReal) < min (k j : EReal) (U x) := by
        by_contra! h
        exact hlt.ne ((max_eq_left h).symm.trans hze)
      have hmin := (max_eq_right hm.le).symm.trans hze
      rcases le_total (U x) (k j : EReal) with h | h
      · simpa only [min_eq_right h] using hmin
      · exact (hgt.ne (hmin.symm.trans (min_eq_left h))).elim
    exact ⟨hUEq.trans huEq.symm, hUEq.trans_ne h0.1, hUEq.trans_ne h0.2⟩
  refine isPolar_mono ?_ (isPolar_iUnion hp1 fun a => hpatch a)
  rintro x ⟨hx, hbad⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hx)
  exact mem_iUnion.2 ⟨a, ha, hbad⟩

end PLaplace.Paper

end
