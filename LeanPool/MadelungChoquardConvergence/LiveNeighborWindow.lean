/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.WeakCurrentLimit
public import LeanPool.SchrodingerPoissonConvergence.StandingConvergence

/-! # Propagation of the neighboring-field estimates by the live update -/

@[expose] public section

namespace C19Madelung

open Complex Filter LeanDirac C19SchrodingerPoisson Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- One unrestricted centered step with a possibly moving reference. Both
outgoing neighboring differences are obtained from the incoming energy and
the spatial reference defects. The proof uses the live regulator step
to preserve the weak-amplitude region. -/
theorem Launch.outgoing_neighbor_budget (u : Launch) (ref : History)
    (n : ℕ) {ε K D mu : ℝ} {z : ℂ} (carrier : Carrier u.h z mu)
    (hh : 0 < u.h) (hh₁ : u.h ≤ 1) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hK : 0 < K) (hKs : K ≤ ε ^ 2 / 2000000) (hD : D ≤ ε ^ 2 * K)
    (href : SlowSpatialReference u.h ε ref n D)
    (hcNext : ∀ i, ‖(ref (n + 2)).2 i - 19‖ ≤ ε ^ 2 / 1216)
    (hPrep : Tendsto u.p0 cofinite (𝓝 0) ∧ Tendsto u.c0 cofinite (𝓝 19) ∧
      Tendsto u.p1 cofinite (𝓝 0) ∧ Tendsto u.c1 cofinite (𝓝 19))
    (hRefFar : ∀ j, Tendsto (ref j).1 cofinite (𝓝 0) ∧ Tendsto (ref j).2 cofinite (𝓝 19))
    (hin : IncomingEnergyBounds u.h ε z (u.matterError ref) (u.regulatorError ref) n K) :
    IncomingEnergyBounds u.h ε z (u.matterError ref) (u.regulatorError ref) (n + 1) (14010 * K) ∧
      BondBound 2 (u.matterError ref (n + 2)) (70050 * K) ∧
      BondBound 2 (u.regulatorError ref (n + 2)) (70050 * K) ∧
      (∀ i, ‖(u.layer (n + 2)).2 i - 19‖ ≤ ε ^ 2 / 608) := by
  have hfar (j : ℕ) :
      Tendsto (u.layer j).1 cofinite (𝓝 0) ∧ Tendsto (u.layer j).2 cofinite (𝓝 19) :=
    live_quiet_far_field u.h u.p0 u.c0 u.p1 u.c1 hPrep.1 hPrep.2.1 hPrep.2.2.1 hPrep.2.2.2 j
  have hp (j : ℕ) : Tendsto (u.matterError ref j) cofinite (𝓝 0) := by
    change Tendsto (fun i => (u.layer j).1 i - (ref j).1 i) cofinite (𝓝 0)
    simpa only [sub_self] using (hfar j).1.sub (hRefFar j).1
  have hc (j : ℕ) : Tendsto (u.regulatorError ref j) cofinite (𝓝 0) := by
    change Tendsto (fun i => (u.layer j).2 i - (ref j).2 i) cofinite (𝓝 0)
    simpa only [sub_self] using (hfar j).2.sub (hRefFar j).2
  have hout : IncomingEnergyBounds u.h ε z (u.matterError ref) (u.regulatorError ref)
      (n + 1) (14010 * K) ∧ (∀ i, ‖(u.layer (n + 2)).2 i - 19‖ ≤ ε ^ 2 / 608) :=
    slow_outgoing_admissible u.h ε z mu carrier hh hh₁ he he₁
      u.p0 u.c0 u.p1 u.c1 ref n hK hKs hD href hcNext hin
      (hp (n + 1)) (hc (n + 1)) (hp (n + 2)) (hc (n + 2))
  have hb := incoming_controls_neighbor_error hout.1
  rw [show 5 * (14010 * K) = 70050 * K by ring] at hb
  exact ⟨hout.1, hb.1, hb.2, hout.2⟩

/-- The exact next native layer has the weak current error of order t²
whenever the incoming link has its t⁵ energy norm and the comparison has the
stated spatial regularity. The outgoing current is measured on the freely
advanced fields with no outgoing error assumption. -/
theorem Launch.outgoing_scaled_weak_current (u : Launch) (ref : History)
    (n : ℕ) {t L D mu M G H : ℝ} {z : ℂ} (carrier : Carrier u.h z mu)
    (hh : 0 < u.h) (hh₁ : u.h ≤ 1) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hL : 0 < L) (hsmall : L * t ^ 5 ≤ (t ^ 2) ^ 2 / 2000000) (hD : D ≤ (t ^ 2) ^ 2 * (L * t ^ 5))
    (href : SlowSpatialReference u.h (t ^ 2) ref n D)
    (hpNext : ∀ i, ‖(ref (n + 2)).1 i‖ ≤ (t ^ 2) ^ 2)
    (hcNext : ∀ i, ‖(ref (n + 2)).2 i - 19‖ ≤ (t ^ 2) ^ 2 / 1216)
    (hPrep : Tendsto u.p0 cofinite (𝓝 0) ∧ Tendsto u.c0 cofinite (𝓝 19) ∧
      Tendsto u.p1 cofinite (𝓝 0) ∧ Tendsto u.c1 cofinite (𝓝 19))
    (hRefFar : ∀ j, Tendsto (ref j).1 cofinite (𝓝 0) ∧ Tendsto (ref j).2 cofinite (𝓝 19))
    (hin : IncomingEnergyBounds u.h (t ^ 2) z (u.matterError ref) (u.regulatorError ref) n (L * t
      ^ 5))
    (hM : 0 < M) (hG : 0 ≤ G) (ha : SpatialBound 3 (ref (n + 2)).1 (M * t ^ 2))
    (hGrad : ∀ i d, ‖edge (fun j => (ref (n + 2)).2 j * (ref (n + 2)).1 j) i d‖ ≤ G * (t ^ 2) ^ 3)
    (test : CubicSite → ℝ) (hTest : SpatialBound 2 (fun i => (test i : ℂ)) (H / t ^ 3))
    (s : Finset CubicSite) (d : C19Neighbor) :
    let r := fun i => (ref (n + 2)).2 i * (ref (n + 2)).1 i
    |(t ^ 6 / t ^ 10) * ∑ i ∈ s, test i * (phaseBond (u.area (n + 2)) i d - phaseBond r i d)| ≤
      H * (40 * (104 + 30 * M) + G * (40 + 15 * M)) * (14010 * L) * t ^ 2 := by
  intro r
  have he₁ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht₁ 2
  obtain ⟨hout, _, _, hχ⟩ := u.outgoing_neighbor_budget ref n carrier hh hh₁
    (sq_pos_of_pos ht) he₁ (by positivity : 0 < L * t ^ 5) hsmall hD href hcNext hPrep hRefFar hin
  have hε : (t ^ 2) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (sq_nonneg t) he₁ 2
  have hb (i : CubicSite) : ‖(ref (n + 2)).2 i - 19 + u.regulatorError ref (n + 2) i‖ ≤ (t ^ 2) ^
    2 := by
    have he (i : CubicSite) :
        (ref (n + 2)).2 i - 19 + u.regulatorError ref (n + 2) i = (u.layer (n + 2)).2 i - 19 := by
      unfold Launch.regulatorError
      ring
    rw [he]
    exact (hχ i).trans (by nlinarith only [sq_nonneg (t ^ 2)])
  have hχ20 (i : CubicSite) : ‖(u.layer (n + 2)).2 i‖ ≤ 20 := by
    have hn := norm_add_le ((u.layer (n + 2)).2 i - 19) (19 : ℂ)
    rw [sub_add_cancel, show ‖(19 : ℂ)‖ = 19 by norm_num] at hn
    linarith only [hn, hχ i, hε]
  have hp (i : CubicSite) : ‖(u.layer (n + 2)).1 i‖ ≤ 2 * (t ^ 2) ^ 2 := by
    have he (i : CubicSite) :
        (u.layer (n + 2)).1 i = (ref (n + 2)).1 i + u.matterError ref (n + 2) i := by
      unfold Launch.matterError
      ring
    rw [he]
    have hn := norm_add_le ((ref (n + 2)).1 i) (u.matterError ref (n + 2) i)
    have hs := hout.matterSixth.site_le (by decide) i
    linarith only [hn, hs, hpNext i, hsmall, sq_nonneg (t ^ 2)]
  have he (i : CubicSite) :
      ((ref (n + 2)).2 i + u.regulatorError ref (n + 2) i) *
        ((ref (n + 2)).1 i + u.matterError ref (n + 2) i) = u.area (n + 2) i := by
    unfold Launch.area Launch.matterError Launch.regulatorError
    ring
  have hw (i : CubicSite) : ‖u.area (n + 2) i‖ ≤ 40 * (t ^ 2) ^ 2 := by
    unfold Launch.area
    rw [norm_mul]
    exact (mul_le_mul (hχ20 i) (hp i) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hScale : 14010 * (L * t ^ 5) = (14010 * L) * t ^ 5 := by ring
  rw [hScale] at hout
  have h := incoming_controls_scaled_weak_current ht ht₁ hM (by norm_num : 0 ≤ (40 : ℝ)) hG
    hout (ref (n + 2)).1 (ref (n + 2)).2 ha hb (fun i => (he i).symm ▸ hw i) hGrad test hTest s d
  change |(t ^ 6 / t ^ 10) * ∑ i ∈ s, test i * (phaseBond (fun j =>
    ((ref (n + 2)).2 j + u.regulatorError ref (n + 2) j) *
      ((ref (n + 2)).1 j + u.matterError ref (n + 2) j)) i d - phaseBond r i d)| ≤ _ at h
  rwa [funext he] at h

/-- The existing standing bootstrap propagates two-field bond control
through a whole slow-time interval. The bounds are extracted from the
energy links rather than from pointwise field tracking. -/
theorem standing_neighbor_slow_window (h t : ℝ) (z w : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) (hw : ‖w‖ = 1) (hh : 0 < h) (hhStep : h ≤ 1 / 32)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hht : h ≤ t ^ 2)
    (hzPhase : 1 / 2 ≤ z.re) (hzGap : 4 * h ≤ |z.im|)
    (p c : Profile CubicSite) (N : ℕ) {C D A T : ℝ}
    (hC : 0 < C) (hD : D ≤ C * t ^ 9) (hA : 1 ≤ A) (hAC : A ^ 2 / 2 ≤ C)
    (hwindow : (N : ℝ) * (h * t ^ 4) ≤ T)
    (hsmall : C * t ^ 5 * Real.exp (standingWorkRate A * T) ≤ t ^ 4 / 2000000)
    (hp : SpatialBound 3 p (t ^ 2 / 4864)) (hp₂ : SpatialBound 2 p 1)
    (hc : ∀ i, ‖c i - 19‖ ≤ t ^ 4 / 1216)
    (hpFar : Tendsto p cofinite (𝓝 0)) (hcFar : Tendsto c cofinite (𝓝 19))
    (hphase : ‖w - z‖ ≤ h * t ^ 4 * A) :
    let live := standingLive h w p c
    let ref := standingReference w p c
    let pe := fun n i => (live n).1 i - (ref n).1 i
    let ce := fun n i => (live n).2 i - (ref n).2 i
    let K := C * Real.exp (standingWorkRate A * T) * t ^ 5
    (∀ n < N, SlowSpatialReference h (t ^ 2) ref n D) →
    ∀ n ≤ N, IncomingEnergyBounds h (t ^ 2) z pe ce n K ∧
      BondBound 2 (pe (n + 1)) (5 * K) ∧ BondBound 2 (ce (n + 1)) (5 * K) := by
  intro live ref pe ce K hRef n hn
  let K0 := C * t ^ 5
  have hK0 : 0 < K0 := mul_pos hC (pow_pos ht _)
  have he₁ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht₁ 2
  have hpow : (t ^ 2) ^ 2 = t ^ 4 := by ring
  have hbase : (t ^ 2) ^ 2 * K0 = C * t ^ 9 := by dsimp only [K0]; ring
  have hmid (j : ℕ) : SpatialBound 2
      (fun i => centeredAlignedMean z (fun k => (ref k).1) j i - (ref (j + 1)).1 i)
      ((t ^ 2) ^ 2 * K0) := by
    rw [hbase]
    exact standing_slow_midpoint_budget h t A C hh ht ht₁ hht hAC z w carrier.unit hw
      hphase p c hp₂ j
  have hLinks := standing_live_slow_window h (t ^ 2) z w mu carrier hw hh hhStep
    (sq_pos_of_pos ht) he₁ hht hzPhase hzGap p c N hK0 (hbase.symm ▸ hD) hA
    (hpow.symm ▸ hwindow) (hpow.symm ▸ hsmall) hp (fun i => hpow.symm ▸ hc i)
    hpFar hcFar (hpow.symm ▸ hphase) hRef (fun j _ => hmid j)
  have hBudget : K0 * Real.exp (standingWorkRate A * T) = K := by
    dsimp only [K0, K]
    ring
  have hin : IncomingEnergyBounds h (t ^ 2) z pe ce n K := by
    rw [← hBudget]
    exact (hLinks n hn).1
  exact ⟨hin, incoming_controls_neighbor_error hin⟩

end
end C19Madelung
