/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonAnomaly.Basic

/-!
# Muon anomaly model: the kappa obstruction and overshoot bounds

Candidate model only. Claims only what is proved here.

This module is the honest centre of the project.  With the
declared amplitude box `eps ∈ [1/50, 1/20]` (2-5%), the
order-unity estimate `kappa = 1` overshoots the declared
residual `38 × 10^-11` by a factor between 3.6 and 9.2, and
landing exactly on the residual forces
`kappa ∈ [760/6931, 1900/6931]`, roughly `[0.110, 0.274]`.
`kappa` is not derived anywhere in this project; these theorems
state the interval a future derivation from the C19 density
action (Greg D. Partin's lattice; sector selection open) would
have to land in, and the values that would falsify the model
as declared.  The 223 method gap behaves differently: it sits
inside the `kappa = 1` interval, but the coupling it forces is
disjoint from the coupling the residual forces, so no single
`kappa` accounts for both numbers even when the two
amplitudes are allowed to differ, as long as each amplitude
lies in the declared box; that amplitude hypothesis is
explicit in `residual_gap_kappa_disjoint` and in the
capstone.  Likewise every overshoot and forced-interval
statement below carries its `eps ∈ [1/50, 1/20]` hypothesis
in the theorem, not just in this prose.

Beyond interval propagation, the contribution is exactness
in both directions: the forced coupling interval is attained
at every point (`kappa_interval_attained`), so it has no
slack; the residual and method-gap forced intervals are
disjoint, so the two numbers make incompatible demands on
one coupling under the stated amplitude hypotheses; and the
thresholds are equivalences with exact constants, so a
future derivation or measurement lands on a definite side.
Sources and provenance as in `Basic.lean`.
-/

namespace LeanPool.MuonAnomaly

public section

/-- Exact `kappa = 1` shift interval on the declared amplitude
box: `[6931/50, 6931/20] = [138.62, 346.55] × 10^-11`.  The
source paper rounds this to 140 to 350. -/
theorem shift_kappa_one_interval {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    6931 / 50 ≤ shift 1 eps ∧ shift 1 eps ≤ 6931 / 20 := by
  constructor
  · have h := shift_mono_eps (kappa := 1) (Rat.le_of_lt (by decide)) h1
    simp [shift, hvp, epsLo] at h ⊢; grind
  · have h := shift_mono_eps (kappa := 1) (Rat.le_of_lt (by decide)) h2
    simp [shift, hvp, epsHi] at h ⊢; grind

theorem shift_kappa_one_numeric {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    138 < shift 1 eps ∧ shift 1 eps < 347 := by
  have h := shift_kappa_one_interval h1 h2
  constructor <;> grind

/-- The paper's rounded interval really does bracket the exact
one, with less than 2 (low end) and less than 4 (high end) of
rounding slack: the overshoot is not a rounding artifact. -/
theorem shift_kappa_one_rounding {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    140 - 2 < shift 1 eps ∧ shift 1 eps < 350 + 4 := by
  have h := shift_kappa_one_interval h1 h2
  constructor <;> grind

/-- Headline overshoot: at `kappa = 1` on the declared box the
shift exceeds the residual by an exact factor in
`[6931/1900, 6931/760]`, i.e. between 3.6 and 9.2 times.
Stated as bounds on the ratio, not as a fit. -/
theorem kappa_one_overshoot {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    6931 / 50 ≤ shift 1 eps ∧ shift 1 eps ≤ 6931 / 20
      ∧ (18 / 5 : Rat) < shift 1 eps / residual
      ∧ shift 1 eps / residual < 46 / 5
      ∧ residual < shift 1 eps := by
  have h := shift_kappa_one_interval h1 h2
  refine ⟨h.1, h.2, ?_, ?_, ?_⟩ <;>
    simp [residual] <;> grind

/-- The excess over the residual at `kappa = 1` is itself
larger than the residual, at every point of the box: even the
low end overshoots by more than 100 × 10^-11. -/
theorem kappa_one_excess {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    100 < shift 1 eps - residual
      ∧ shift 1 eps - residual < 309 := by
  have h := shift_kappa_one_interval h1 h2
  simp [residual]
  constructor <;> grind

/-- General forced-coupling interval: a positive target hit
from inside the amplitude box forces `kappa` between the
endpoint values of `kappaFor`.  This is an exact
characterization of the tradeoff, not an estimate. -/
theorem kappa_forced_interval {kappa target eps : Rat}
    (ht : 0 < target) (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (hshift : shift kappa eps = target) :
    kappaFor target epsHi ≤ kappa
      ∧ kappa ≤ kappaFor target epsLo := by
  have he : eps ≠ 0 := by
    intro hz; rw [hz] at h1; simp [epsLo] at h1; grind
  have hk : kappa = kappaFor target eps :=
    kappaFor_eq_of_shift_eq he hshift
  have hepsLo : (0 : Rat) < epsLo := epsLo_pos
  have heps : (0 : Rat) < eps := by
    unfold epsLo at h1; grind
  constructor
  · rw [hk]
    exact kappaFor_antitone ht heps h2
  · rw [hk]
    exact kappaFor_antitone ht hepsLo h1

/-- Converse: every coupling in the forced interval is hit by
some amplitude in the box.  The interval is therefore exact,
with no slack to hide a derivation miss in. -/
theorem kappa_interval_attained {kappa target : Rat}
    (ht : 0 < target)
    (h1 : kappaFor target epsHi ≤ kappa)
    (h2 : kappa ≤ kappaFor target epsLo) :
    ∃ eps, epsLo ≤ eps ∧ eps ≤ epsHi
      ∧ shift kappa eps = target := by
  have hkpos : 0 < kappa := by
    have hpos : 0 < kappaFor target epsHi := by
      unfold kappaFor hvp epsHi
      exact div_pos_of_pos ht (by grind)
    grind
  refine ⟨epsFor target kappa, ?_, ?_,
    shift_epsFor (by grind [Rat.le_total])⟩
  · -- epsFor target kappa ≥ epsLo iff kappa ≤ kappaFor target epsLo
    unfold epsFor kappaFor hvp epsLo epsHi at *
    by_cases hlt : 1 / 50 ≤ target / (6931 * kappa)
    · exact hlt
    · exfalso
      have hgt : target / (6931 * kappa) < 1 / 50 := by
        grind [Rat.le_total]
      have m1 := Rat.mul_lt_mul_of_pos_right hgt
        (show (0 : Rat) < 6931 * kappa by
          exact Rat.mul_pos (by decide) hkpos)
      have id1 : target / (6931 * kappa) * (6931 * kappa)
          = target := by grind
      rw [id1] at m1
      have m2 : kappa * (6931 * (1 / 50)) ≤ target := by
        have hnn : 0 ≤ kappa := Rat.le_of_lt hkpos
        have := Rat.mul_le_mul_of_nonneg_left h2 hnn
        have id2 : target / (6931 * (1 / 50)) * kappa
            = target * kappa / (6931 * (1 / 50)) := by grind
        grind
      grind
  · unfold epsFor kappaFor hvp epsLo epsHi at *
    by_cases hlt : target / (6931 * kappa) ≤ 1 / 20
    · exact hlt
    · exfalso
      have hgt : (1 : Rat) / 20 < target / (6931 * kappa) := by
        grind [Rat.le_total]
      have m1 := Rat.mul_lt_mul_of_pos_right hgt
        (show (0 : Rat) < 6931 * kappa by
          exact Rat.mul_pos (by decide) hkpos)
      have id1 : target / (6931 * kappa) * (6931 * kappa)
          = target := by grind
      rw [id1] at m1
      have m2 : target ≤ kappa * (6931 * (1 / 20)) := by
        have hnn : 0 ≤ kappa := Rat.le_of_lt hkpos
        have := Rat.mul_le_mul_of_nonneg_left h1 hnn
        grind
      grind

/-- Evaluated forced interval for the residual: hitting
`38 × 10^-11` from the declared box forces
`760/6931 ≤ kappa ≤ 1900/6931`, inside `(1/10, 3/10)`.
So `kappa ~ 1` and the residual cannot both hold in this
model; one of `kappa`, the local amplitude, or the model
must move.  This is the obstruction a derivation must beat. -/
theorem kappa_forced_by_residual {kappa eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (hshift : shift kappa eps = residual) :
    760 / 6931 ≤ kappa ∧ kappa ≤ 1900 / 6931
      ∧ (1 / 10 : Rat) < kappa ∧ kappa < 3 / 10 := by
  have h := kappa_forced_interval (target := residual)
    (by unfold residual; grind) h1 h2 hshift
  have e1 : kappaFor residual epsHi = 760 / 6931 := by
    simp [kappaFor, residual, epsHi, hvp]; grind
  have e2 : kappaFor residual epsLo = 1900 / 6931 := by
    simp [kappaFor, residual, epsLo, hvp]; grind
  rw [e1] at h; rw [e2] at h
  exact ⟨h.1, h.2, by grind, by grind⟩

/-- The product is pinned exactly even though neither factor
is: hitting the residual forces `kappa * eps = 38/6931`,
about 0.55%.  Any future derivation must produce this product;
producing one factor without the other settles nothing. -/
theorem product_forced_by_residual {kappa eps : Rat}
    (hshift : shift kappa eps = residual) :
    couplingProduct kappa eps = 38 / 6931 := by
  simp [shift, couplingProduct, residual, hvp] at hshift ⊢
  grind

/-- At `kappa = 1` the amplitude forced by the residual is
`38/6931`, strictly below the declared 2% box: keeping
`kappa = 1` requires the local amplitude to be under a third
of the cosmological low end. -/
theorem eps_forced_below_box_at_kappa_one {eps : Rat}
    (hshift : shift 1 eps = residual) :
    eps = 38 / 6931 ∧ eps < epsLo ∧ eps < 1 / 100 * 3 / 5 + 1 / 1000 := by
  have he : eps = epsFor residual 1 :=
    epsFor_eq_of_shift_eq (by decide) hshift
  have e1 : epsFor residual 1 = 38 / 6931 := by
    simp [epsFor, residual, hvp]
  rw [e1] at he
  exact ⟨he, by rw [he]; unfold epsLo; grind,
    by rw [he]; grind⟩

/-- Couplings at or above `3/10` overshoot the residual from
anywhere in the box; couplings at or below `1/10` undershoot
it from anywhere in the box.  The forced window is genuinely
narrow, not an artifact of endpoint choices. -/
theorem kappa_outside_window_misses {kappa eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    (3 / 10 ≤ kappa → residual < shift kappa eps)
      ∧ (kappa ≤ 1 / 10 → shift kappa eps < residual) := by
  constructor
  · intro hk
    have heps : (0 : Rat) ≤ eps := by
      unfold epsLo at h1; grind
    have h := shift_mono_kappa (eps := eps) heps hk
    have h2' := shift_mono_eps (kappa := 3 / 10)
      (Rat.le_of_lt (by grind)) h1
    have hlow : residual < shift (3 / 10) epsLo := by
      simp [shift, hvp, epsLo, residual]; grind
    grind
  · intro hk
    have heps : (0 : Rat) ≤ eps := by
      unfold epsLo at h1; grind
    have h := shift_mono_kappa (eps := eps) heps hk
    have h2' := shift_mono_eps (kappa := 1 / 10)
      (Rat.le_of_lt (by grind)) h2
    have hhigh : shift (1 / 10) epsHi < residual := by
      simp [shift, hvp, epsHi, residual]; grind
    grind

/-- Residual as a fraction of HVP: `38/6931` is between 0.5%
and 0.6%.  The source paper states about 0.5%. -/
theorem residual_fraction :
    (5 / 1000 : Rat) < residual / hvp
      ∧ residual / hvp < 6 / 1000 := by
  simp [residual, hvp]
  constructor <;> grind

/-- Residual significance as declared: `38/63` is above `3/5`
and below 1, i.e. the paper's 0.6 sigma.  This is not a
detection, and the model is not confirmed by it. -/
theorem residual_significance :
    (3 / 5 : Rat) < residual / residualErr
      ∧ residual / residualErr < 1 := by
  simp [residual, residualErr]
  constructor <;> grind

/-- Rounding audit: the difference of the two declared rounded
headline values is `75/2 = 37.5`, not the declared residual
38.  The half-unit gap is rounding in the inputs; theorems
here use the declared residual, and no conclusion may be
drawn at sub-unit precision from these inputs. -/
theorem headline_rounding_gap :
    expValue - latticePred = 75 / 2
      ∧ residual - (expValue - latticePred) = 1 / 2 := by
  simp [expValue, latticePred, residual]; grind

/-- The 223 method gap does sit inside the `kappa = 1`
interval, and at `kappa = 1` its forced amplitude `223/6931`
lies inside the declared box.  This is the one number the
order-unity estimate accommodates; the residual is not. -/
theorem gap_inside_kappa_one_interval :
    6931 / 50 ≤ methodGap ∧ methodGap ≤ 6931 / 20
      ∧ epsLo ≤ epsFor methodGap 1
      ∧ epsFor methodGap 1 ≤ epsHi
      ∧ epsFor methodGap 1 = 223 / 6931 := by
  have e1 : epsFor methodGap 1 = 223 / 6931 := by
    simp [epsFor, methodGap, hvp]
  refine ⟨by unfold methodGap; grind,
    by unfold methodGap; grind, ?_, ?_, e1⟩
  · rw [e1]; unfold epsLo; grind
  · rw [e1]; unfold epsHi; grind

/-- Forced coupling for the method gap on the declared box:
`[4460/6931, 11150/6931]`, roughly `[0.64, 1.61]`. -/
theorem kappa_forced_by_gap {kappa eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (hshift : shift kappa eps = methodGap) :
    4460 / 6931 ≤ kappa ∧ kappa ≤ 11150 / 6931 := by
  have h := kappa_forced_interval (target := methodGap)
    (by unfold methodGap; grind) h1 h2 hshift
  have e1 : kappaFor methodGap epsHi = 4460 / 6931 := by
    simp [kappaFor, methodGap, epsHi, hvp]; grind
  have e2 : kappaFor methodGap epsLo = 11150 / 6931 := by
    simp [kappaFor, methodGap, epsLo, hvp]; grind
  rw [e1] at h; rw [e2] at h
  exact ⟨h.1, h.2⟩

/-- Disjointness obstruction: the coupling interval forced by
the residual and the coupling interval forced by the method
gap do not overlap.  No single `kappa`, with amplitudes
anywhere in the declared box (even different amplitudes for
the two numbers), accounts for both 38 and 223 in this model.
Explaining the gap and explaining the residual are different
claims requiring different couplings. -/
theorem residual_gap_kappa_disjoint {kappa e1 e2 : Rat}
    (h1 : epsLo ≤ e1) (h2 : e1 ≤ epsHi)
    (h3 : epsLo ≤ e2) (h4 : e2 ≤ epsHi) :
    ¬ (shift kappa e1 = residual ∧ shift kappa e2 = methodGap) := by
  rintro ⟨hr, hg⟩
  have a := kappa_forced_by_residual h1 h2 hr
  have b := kappa_forced_by_gap h3 h4 hg
  grind

/-- At a common amplitude the two targets differ by the exact
factor `223/38`, between 5.8 and 5.9: the gap is not a
rescaled copy of the residual at fixed `(kappa, eps)`. -/
theorem gap_residual_ratio :
    (29 / 5 : Rat) < methodGap / residual
      ∧ methodGap / residual < 59 / 10
      ∧ methodGap = residual * (223 / 38) := by
  simp [methodGap, residual]
  refine ⟨by grind, by grind, by grind⟩

/-- HVP arithmetic audit: the two declared rounded HVP values
differ by 86, while the declared total-prediction shift is
223.  The difference, 137, is not accounted for by these two
rounded HVP numbers alone, so the 223 may not be attributed
to the HVP change at face value from the stated inputs; other
contributions or unrounded values must carry the rest. -/
theorem hvp_gap_arithmetic_obstruction :
    hvp - hvpDispersive = 86
      ∧ methodGap - (hvp - hvpDispersive) = 137
      ∧ methodGap ≠ hvp - hvpDispersive := by
  simp [hvp, hvpDispersive, methodGap]
  refine ⟨by grind, by grind, by grind⟩

/-- Sensitivity at the declared box: a coupling error of
`1/100` moves the shift by between 1.38 and 3.47 × 10^-11,
and an amplitude error of one percentage point at `kappa = 1`
moves it by exactly 69.31, more than the residual.  Precision
claims about `kappa` therefore need amplitude control first. -/
theorem sensitivity_at_box {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    (138 / 100 : Rat) < (1 / 100) * hvp * eps
      ∧ (1 / 100) * hvp * eps < 347 / 100
      ∧ shift 1 (eps + 1 / 100) - shift 1 eps = 6931 / 100 := by
  have h := shift_kappa_one_interval h1 h2
  have hs := shift_eps_sensitivity 1 eps (1 / 100)
  simp [shift, hvp] at h hs ⊢
  refine ⟨by grind, by grind, by grind⟩

/-- What a derivation must supply, stated as a gate: a derived
`kappa` at or above `3/10`, or at or below `1/10`, together
with an amplitude in the declared box, misses the residual;
only the open window `(1/10, 3/10)` can hit it, and inside
that window the amplitude is then forced exactly. -/
theorem derivation_gate {kappa eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (hshift : shift kappa eps = residual) :
    (1 / 10 : Rat) < kappa ∧ kappa < 3 / 10
      ∧ eps = epsFor residual kappa := by
  have a := kappa_forced_by_residual h1 h2 hshift
  have hk : kappa ≠ 0 := by grind
  exact ⟨a.2.2.1, a.2.2.2, epsFor_eq_of_shift_eq hk hshift⟩

end

end LeanPool.MuonAnomaly
