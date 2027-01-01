/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.IncomingEnergy

/-! # Summability of actual link energy from its spatial norms -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac LeanGauge.Matter Stage1Native.SharedAction
noncomputable section

/-- The components of the old layer needed by the spatial summability
    and coercivity lemmas. These are also supplied by the preceding link. -/
structure OldLayerBounds (u v : Profile CubicSite) (U V : ℝ) : Prop where
  matter : SpatialBound 2 u U
  regulator : SpatialBound 6 v V
  matterBonds : Summable (bondPair infiniteC19 u u)
  regulatorBonds : Summable (bondPair infiniteC19 v v)

theorem zero_old_layer {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) : OldLayerBounds 0 0 U V := by
  have hb : bondPair infiniteC19 (0 : Profile CubicSite) 0 = 0 := by
    funext i
    simp [bondPair, edgeDifference, realPair]
  have hs : Summable (bondPair infiniteC19 (0 : Profile CubicSite) 0) := by
    rw [hb]
    exact summable_zero
  refine ⟨⟨hu, ?_⟩, ⟨hv, ?_⟩, hs, hs⟩
  all_goals
    intro s
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero]
    positivity

theorem incoming_old_layer {h eps : ℝ} {z : ℂ} {u v : ℕ → Profile CubicSite} {n : ℕ} {K : ℝ}
    (hin : IncomingEnergyBounds h eps z u v n K) : OldLayerBounds (u (n + 1)) (v (n + 1)) (2 * K /
      eps) (15 * K) :=
  ⟨hin.matterMiddle, hin.regulatorSixth, hin.matterBonds.1, hin.regulatorBonds.1⟩

private theorem link_energy_summable_of_norms (h : ℝ) (z : ℂ) (u v : Profile CubicSite) {J : ℝ}
    (hu : Summable (bondPair infiniteC19 u u)) (hv : Summable (bondPair infiniteC19 v v))
    (hJ : SpatialBound 2 (fun i => v i - z * u i) J) : Summable (linkEnergy infiniteC19 h z u v)
      := by
  have hp := hJ.summable_power.div_const (h ^ 2)
  have hb : Summable (bondPair infiniteC19 u v) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using (total_bond_cross u v hu hv).1)
  have heq (i : CubicSite) : linkEnergy infiniteC19 h z u v i =
      ‖v i - z * u i‖ ^ 2 / h ^ 2 + bondPair infiniteC19 u v i := by rw [linkEnergy,
        normSq_eq_norm_sq]
  rw [funext heq]
  exact hp.add hb

private theorem onsite_summable_of_norms (a b u v : Profile CubicSite) {A M U V : ℝ}
    (ha : SpatialBound 3 a A) (hu : SpatialBound 2 u U) (hv : SpatialBound 6 v V)
    (hM : 0 ≤ M) (hb : ∀ i, ‖b i + v i‖ ≤ M) :
    Summable (fun i => leadingRelativePotential (a i) (b i) (u i) (v i)) := by
  have hA : 0 < A + 1 := by linarith only [ha.1]
  have hU : 0 < U + 1 := by linarith only [hu.1]
  have hV : 0 < V + 1 := by linarith only [hv.1]
  let f i := leadingRelativePotential (a i) (b i) (u i) (v i)
  have hF (i : CubicSite) : f i = 19 * ((b + v) i).re * normSq (u i) + 38 * (v i).re * realPair (a
    i) (u i) := by
    simp only [f, leadingRelativePotential, Pi.add_apply, Complex.add_re]
    ring
  have hsum : Summable (fun i => |f i|) := by
    refine summable_of_sum_le (fun i => abs_nonneg (f i)) (c := 19 * M * (U + 1) ^ 2 + 38 * (A +
      1) * (U + 1) * (V + 1)) (fun s => ?_)
    simp only [hF]
    exact finite_onsite_work_bound s a (b + v) u v hA hM hU hV (fun i _ => hb i)
      ((ha.mono (by linarith)).2 s) ((hu.mono (by linarith)).2 s) ((hv.mono (by linarith)).2 s)
  exact Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum)

theorem relative_link_summable_of_norms (h eps : ℝ) (z : ℂ) (live ref : History) (n : ℕ)
    {U V K A M : ℝ} (hM : 0 ≤ M) :
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    OldLayerBounds (u n) (v n) U V → IncomingEnergyBounds h eps z u v n K →
    SpatialBound 3 (ref n).1 A → SpatialBound 3 (ref (n + 1)).1 A →
    (∀ i, ‖(live n).2 i - 19‖ ≤ M) → (∀ i, ‖(live (n + 1)).2 i - 19‖ ≤ M) →
    RelativeLinkSummable h z live ref n := by
  intro u v hold hin ha hb hweak₀ hweak₁
  have hos (j : ℕ) {P C : ℝ} (hp : SpatialBound 3 (ref j).1 A)
      (hu : SpatialBound 2 (u j) P) (hv : SpatialBound 6 (v j) C) (hw : ∀ i,
        ‖(live j).2 i - 19‖ ≤ M) :
      Summable (onsiteCompensator live ref j) := by
    exact onsite_summable_of_norms (ref j).1 (fun i => (ref j).2 i - 19) (u j) (v j) hp hu hv hM
      (fun i => by
      change ‖(ref j).2 i - 19 + ((live j).2 i - (ref j).2 i)‖ ≤ M
      rw [show (ref j).2 i - 19 + ((live j).2 i - (ref j).2 i) = (live j).2 i - 19 by ring]
      exact hw i)
  have hq : Summable (linkCharge u n) := by
    have hI : SpatialBound 2 (fun i => I * u n i) U := by
      simpa only [norm_I, one_mul] using hold.matter.mul_const I
    have hc (i : CubicSite) : linkCharge u n i = realPair (I * u n i) (u (n + 1) i) := by
      simp [linkCharge, cross, realPair, Complex.mul_re, Complex.mul_im]
      ring
    exact Summable.of_norm (by simpa only [hc, Real.norm_eq_abs] using (hI.abs_pair_sum
      hin.matterMiddle).1)
  exact ⟨link_energy_summable_of_norms h z _ _ hold.matterBonds hin.matterBonds.1
    hin.matterIncrement,
    link_energy_summable_of_norms h 1 _ _ hold.regulatorBonds hin.regulatorBonds.1
      (by simpa only [one_mul] using hin.regulatorIncrement),
    hos n ha hold.matter hold.regulator hweak₀,
    hos (n + 1) hb hin.matterMiddle hin.regulatorSixth hweak₁, hq⟩

end
end C19SchrodingerPoisson
