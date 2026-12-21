/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ExponentialGreenCalculus

/-! # BoundedPerronUniqueness

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, proof of lem:dulac, lines
265–267. Agent expansion of the omitted invariant-manifold construction on the existing
Lyapunov–Perron route.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology NNReal

namespace Hilbert16

/-- Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, proof of lem:dulac, lines
265–267. Agent expansion of the omitted invariant-manifold construction on the existing
Lyapunov–Perron route.

Two bounded continuous fixed paths of the Perron integral operator with the same stable initial
coordinate agree on the nonnegative half-line when max(ell/mu,ell/lam)<1.

Proof:

Let w,z be the two paths. Choose nonnegative bounds Mw,Mz for their norms and let D be the
supremum of the nonempty set {norm(w(t)-z(t)):t>=0}. The triangle inequality bounds this set by
Mw+Mz, so D is finite and nonnegative and each difference norm is at most D. Lipschitz
continuity bounds each coordinate of R(w(t))-R(z(t)) by ell*D. Apply exponentialGreenCalculus to
both original forcing coordinates and their differences, using R(0)=0 and the path bounds for
the originals and ell*D for the difference. Continuity supplies all forcing-continuity
hypotheses. Subtract the two fixed-point identities using absolute integrability and linearity.
Their stable initial exponential terms cancel. The stable difference is bounded by ell*D/mu and
the unstable difference by ell*D/lam. The max norm therefore bounds each difference norm by q*D,
q=max(ell/mu,ell/lam). The supremum property gives D<=q*D. Since D>=0 and q<1, D=0. Thus every
difference norm is zero, proving equality on Ici 0. The proof never divides by ell or q and
includes ell=0. Values at negative times never enter the integrals.
-/
theorem boundedPerronUniqueness
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (ell : ℝ≥0) (R : (ℝ × ℝ) → ℝ × ℝ)
    (hR : Continuous R) (hRzero : R 0 = 0) (hRlip : LipschitzWith ell R)
    (hq : max ((ell : ℝ) / mu) ((ell : ℝ) / lam) < 1) :
    let P : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun a w t ↦
      (Real.exp (-mu * t) * a +
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1,
       -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2))
    let bounded : (ℝ → ℝ × ℝ) → Prop := fun w ↦
      ContinuousOn w (Ici 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ M
    let fixed : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦ EqOn w (P a w) (Ici 0)
    ∀ a w z, bounded w → bounded z → fixed a w → fixed a z → EqOn w z (Ici 0) := by
  dsimp only
  intro a w z hw hz hwf hzf
  obtain ⟨hwc, Mw, hMw, hwM⟩ := hw
  obtain ⟨hzc, Mz, hMz, hzM⟩ := hz
  let S : Set ℝ := Set.range (fun t : Ici (0 : ℝ) ↦ ‖w t - z t‖)
  let D : ℝ := sSup S
  have hne : S.Nonempty := ⟨‖w 0 - z 0‖, ⟨⟨0, by simp⟩, rfl⟩⟩
  have hbd : BddAbove S := by
    refine ⟨Mw + Mz, ?_⟩
    rintro b ⟨t, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hwM t t.property) (hzM t t.property))
  have hD (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖w t - z t‖ ≤ D :=
    le_csSup hbd ⟨⟨t, ht⟩, rfl⟩
  have hD0 : 0 ≤ D := (norm_nonneg (w 0 - z 0)).trans (hD 0 (by simp))
  have hdiff (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      ‖R (w t) - R (z t)‖ ≤ (ell : ℝ) * D :=
    (hRlip.norm_sub_le (w t) (z t)).trans
      (mul_le_mul_of_nonneg_left (hD t ht) ell.coe_nonneg)
  have hc1 : ContinuousOn (fun t ↦ (R (w t)).1 - (R (z t)).1) (Ici 0) :=
    (hR.comp_continuousOn hwc).fst.sub (hR.comp_continuousOn hzc).fst
  have hc2 : ContinuousOn (fun t ↦ (R (w t)).2 - (R (z t)).2) (Ici 0) :=
    (hR.comp_continuousOn hwc).snd.sub (hR.comp_continuousOn hzc).snd
  have hb1 : ∀ t ∈ Ici (0 : ℝ), |(R (w t)).1 - (R (z t)).1| ≤ (ell : ℝ) * D :=
    fun t ht ↦ (norm_fst_le (R (w t) - R (z t))).trans (hdiff t ht)
  have hb2 : ∀ t ∈ Ici (0 : ℝ), |(R (w t)).2 - (R (z t)).2| ≤ (ell : ℝ) * D :=
    fun t ht ↦ (norm_snd_le (R (w t) - R (z t))).trans (hdiff t ht)
  obtain ⟨_, _, _, _, _, HA, _, _, _⟩ := exponentialGreenCalculus mu
    ((ell : ℝ) * D) hmu (mul_nonneg ell.coe_nonneg hD0) _ hc1 hb1
  obtain ⟨_, _, _, _, _, HB, _, _, _⟩ := exponentialGreenCalculus lam
    ((ell : ℝ) * D) hlam (mul_nonneg ell.coe_nonneg hD0) _ hc2 hb2
  have hint (v : ℝ → ℝ × ℝ) (hv : ContinuousOn v (Ici 0))
      (M : ℝ) (hM : 0 ≤ M) (hvM : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M)
      (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      IntervalIntegrable (fun s ↦ Real.exp (-mu * (t - s)) * (R (v s)).1) volume 0 t ∧
      IntegrableOn (fun s ↦ Real.exp (-lam * (s - t)) * (R (v s)).2) (Ioi t) := by
    have hnorm (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : ‖R (v s)‖ ≤ (ell : ℝ) * M :=
      (hRlip.norm_le_mul hRzero (v s)).trans
        (mul_le_mul_of_nonneg_left (hvM s hs) ell.coe_nonneg)
    have H1 := exponentialGreenCalculus mu ((ell : ℝ) * M) hmu
      (mul_nonneg ell.coe_nonneg hM) (fun s ↦ (R (v s)).1)
      (hR.comp_continuousOn hv).fst
      (fun s hs ↦ (norm_fst_le (R (v s))).trans (hnorm s hs))
    have H2 := exponentialGreenCalculus lam ((ell : ℝ) * M) hlam
      (mul_nonneg ell.coe_nonneg hM) (fun s ↦ (R (v s)).2)
      (hR.comp_continuousOn hv).snd
      (fun s hs ↦ (norm_snd_le (R (v s))).trans (hnorm s hs))
    exact ⟨(H1.1 t ht).1, (H2.1 t ht).2⟩
  have hpoint (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      ‖w t - z t‖ ≤ max ((ell : ℝ) / mu) ((ell : ℝ) / lam) * D := by
    have hiw := hint w hwc Mw hMw hwM t ht
    have hiz := hint z hzc Mz hMz hzM t ht
    have hw1 := congrArg Prod.fst (hwf ht)
    have hz1 := congrArg Prod.fst (hzf ht)
    have hw2 := congrArg Prod.snd (hwf ht)
    have hz2 := congrArg Prod.snd (hzf ht)
    dsimp only [Prod.fst, Prod.snd] at hw1 hz1 hw2 hz2
    have h1 : (w t).1 - (z t).1 =
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * ((R (w s)).1 - (R (z s)).1) := by
      calc
        _ = (∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1) -
            ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (z s)).1 := by
              rw [hw1, hz1]; ring
        _ = _ := by
          rw [← intervalIntegral.integral_sub hiw.1 hiz.1]
          apply intervalIntegral.integral_congr
          intro s _
          ring
    have h2 : (w t).2 - (z t).2 =
        -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * ((R (w s)).2 - (R (z s)).2)) := by
      calc
        _ = -((∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2) -
            ∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (z s)).2) := by
              rw [hw2, hz2]; ring
        _ = _ := by
          congr 1
          rw [← integral_sub hiw.2 hiz.2]
          apply integral_congr_ae
          filter_upwards [] with s
          ring
    change max |(w t).1 - (z t).1| |(w t).2 - (z t).2| ≤ _
    apply max_le
    · rw [h1]
      calc
        _ ≤ ((ell : ℝ) * D) / mu := (HA t ht).2.1
        _ = ((ell : ℝ) / mu) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
    · rw [h2, abs_neg]
      calc
        _ ≤ ((ell : ℝ) * D) / lam := (HB t ht).2.2
        _ = ((ell : ℝ) / lam) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0
  have hcontract : D ≤ max ((ell : ℝ) / mu) ((ell : ℝ) / lam) * D := by
    apply csSup_le hne
    rintro b ⟨t, rfl⟩
    exact hpoint t t.property
  have hzero : D = 0 := by
    by_contra hn
    have hpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hn)
    have hlt := mul_lt_mul_of_pos_right hq hpos
    linarith
  intro t ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa [hzero] using hD t ht) (norm_nonneg _)

end Hilbert16
