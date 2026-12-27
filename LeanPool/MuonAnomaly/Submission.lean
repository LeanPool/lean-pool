
/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.MuonAnomaly.Imports

namespace LeanPool.MuonAnomaly

challenge_pair

theorem shift_eq_zero_iff_challenge {kappa eps : Rat} :
    shift kappa eps = 0 ↔ kappa = 0 ∨ eps = 0 := shift_eq_zero_iff

theorem any_target_reachable_challenge (target eps kappa : Rat)
    (he : eps ≠ 0) (hk : kappa ≠ 0) :
    shift (target / (hvp * eps)) eps = target
      ∧ shift kappa (target / (hvp * kappa)) = target := any_target_reachable target eps kappa he hk

theorem kappa_one_overshoot_challenge {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    6931 / 50 ≤ shift 1 eps ∧ shift 1 eps ≤ 6931 / 20
      ∧ (18 / 5 : Rat) < shift 1 eps / residual
      ∧ shift 1 eps / residual < 46 / 5
      ∧ residual < shift 1 eps := kappa_one_overshoot h1 h2

theorem kappa_forced_by_residual_challenge {kappa eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (hshift : shift kappa eps = residual) :
    760 / 6931 ≤ kappa ∧ kappa ≤ 1900 / 6931
      ∧ (1 / 10 : Rat) < kappa ∧ kappa < 3 / 10 := kappa_forced_by_residual h1 h2 hshift

theorem kappa_interval_attained_challenge {kappa target : Rat}
    (ht : 0 < target)
    (h1 : kappaFor target epsHi ≤ kappa)
    (h2 : kappa ≤ kappaFor target epsLo) :
    ∃ eps, epsLo ≤ eps ∧ eps ≤ epsHi
      ∧ shift kappa eps = target := kappa_interval_attained ht h1 h2

theorem residual_gap_kappa_disjoint_challenge {kappa e1 e2 : Rat}
    (h1 : epsLo ≤ e1) (h2 : e1 ≤ epsHi)
    (h3 : epsLo ≤ e2) (h4 : e2 ≤ epsHi) :
    ¬ (shift kappa e1 = residual ∧ shift kappa e2 = methodGap) := residual_gap_kappa_disjoint h1 h2 h3 h4

theorem hvp_gap_arithmetic_obstruction_challenge :
    hvp - hvpDispersive = 86
      ∧ methodGap - (hvp - hvpDispersive) = 137
      ∧ methodGap ≠ hvp - hvpDispersive := hvp_gap_arithmetic_obstruction

theorem shift_interval_exact_fixed_eps_challenge {kLo kHi eps t : Rat}
    (he : 0 < eps) :
    (∃ kappa, InInterval kLo kHi kappa ∧ shift kappa eps = t)
      ↔ InInterval (shift kLo eps) (shift kHi eps) t := shift_interval_exact_fixed_eps he

theorem error_propagation_bound_challenge (kappa eps dk de : Rat) :
    absRat (shift (kappa + dk) (eps + de) - shift kappa eps)
      ≤ hvp * (absRat eps * absRat dk
        + absRat kappa * absRat de
        + absRat dk * absRat de) := error_propagation_bound kappa eps dk de

theorem tolerance_obstruction_kappa_one_challenge {target tol eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi)
    (h : target + tol < 6931 / 50) :
    tol < absRat (shift 1 eps - target) := tolerance_obstruction_kappa_one h1 h2 h

theorem kappa_small_of_small_residual_challenge {kappa eps : Rat}
    (_hk : 0 ≤ kappa) (he : epsLo ≤ eps)
    (hshift : shift kappa eps < 10) :
    kappa < 500 / 6931 ∧ kappa < 1 / 10 := kappa_small_of_small_residual _hk he hshift

theorem declared_box_excludes_kappa_one_challenge {eps : Rat}
    (h1 : epsLo ≤ eps) (h2 : eps ≤ epsHi) :
    residual + residualErr < shift 1 eps
      ∧ 6931 / 50 - (residual + residualErr) = 1881 / 50 := declared_box_excludes_kappa_one h1 h2

theorem electron_sync_obstruction_challenge {s : Rat}
    (he : 1 ≤ electronShift s) :
    42754 ≤ s ∧ 6931 / 20 < s := electron_sync_obstruction he

theorem two_bin_difference_challenge (kappa e1 e2 : Rat) :
    absRat (shift kappa e1 - shift kappa e2)
      = absRat (kappa * hvp) * absRat (e1 - e2) := two_bin_difference kappa e1 e2

theorem capstone_kappa_obstruction_challenge {kappa e1 e2 : Rat}
    (h1 : epsLo ≤ e1) (h2 : e1 ≤ epsHi)
    (h3 : epsLo ≤ e2) (h4 : e2 ≤ epsHi) :
    residual < shift 1 e1
      ∧ (shift kappa e1 = residual
        → 760 / 6931 ≤ kappa ∧ kappa ≤ 1900 / 6931)
      ∧ ¬ (shift kappa e1 = residual
        ∧ shift kappa e2 = methodGap)
      ∧ absRat (shift kappa e1 - shift kappa e2)
        = absRat (kappa * hvp) * absRat (e1 - e2) := capstone_kappa_obstruction h1 h2 h3 h4

end LeanPool.MuonAnomaly
