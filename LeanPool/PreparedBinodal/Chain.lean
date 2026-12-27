/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Threshold
public import LeanPool.PreparedStability.Chain

/-!
# Prepared binodal: constant-profile minimization discharged

Candidate only. Claims only what is proved below.

Merged `PreparedStability` proves constant-profile
minimization of finite-chain energy under a supporting-line
hypothesis at the mean density `y` plus zero total
deviation. Here that hypothesis is discharged
unconditionally in the binodal-stable integer region
`y <= 86` or `y >= 636`, by applying the imported
`stabConstant_minimizer` at slope `compFp y`. Strictness
and uniqueness are strengthened: in this region the gap is
strict at every site different from `y`, so a nonconstant
profile at the same mean has strictly higher energy even
at coupling `kappa = 0`, where the imported strictness
result needed `kappa > 0` and two distinct sites.

Also proved: the reflected pair `y, 722 - y` at mean `361`
has exact excess energy over the uniform `361` profile,
negative strictly between `0` and `722`: phase separation
into reflected densities beats uniformity at the reference
mean, with a different threshold (`361^4 = 19^8`) from the
binodal supporting threshold. The two thresholds are kept
distinct.

Preparation existence, full C19 stability, interface-bond
dynamics beyond the imported coupling, and measured bounce
remain open.
-/

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! ## Summed supporting bound, discharged -/

/-- Summed supporting bound in the binodal-stable integer
region, by applying the imported
`stabLocal_ge_supporting` at the tangent slope. No
supporting-line hypothesis remains. -/
theorem chain_supporting_bound (S0 y : Rat) (xs : List Rat)
    (h : y ≤ 86 ∨ 636 ≤ y) :
    (xs.length : Rat) * compF S0 y
        + compFp y * stabDevSum y xs
      ≤ stabLocal S0 xs :=
  stabLocal_ge_supporting (fun x _ =>
    supporting_integer_region S0 y h x)

/-- Summed bound at exact threshold, any density clearing
`19^8 <= 3 * (y - 361)^4`. -/
theorem chain_supporting_bound_threshold (S0 y : Rat)
    (xs : List Rat) (h : 19 ^ 8 ≤ 3 * (y - 361) ^ 4) :
    (xs.length : Rat) * compF S0 y
        + compFp y * stabDevSum y xs
      ≤ stabLocal S0 xs :=
  stabLocal_ge_supporting (fun x _ =>
    supporting_of_threshold S0 y h x)

/-- At fixed mean `y` in the stable region, summed local
energy is at least `n * compF S0 y`: the deviation term
vanishes. -/
theorem chain_local_ge_mean (S0 y : Rat) (xs : List Rat)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0) :
    (xs.length : Rat) * compF S0 y ≤ stabLocal S0 xs := by
  have hbound := chain_supporting_bound S0 y xs h
  rw [hmean] at hbound
  grind

/-! ## Constant-profile minimizer, unconditional in region -/

/-- Constant profile minimizes chain energy at fixed mean
in the binodal-stable integer region, for any nonnegative
coupling. Direct application of the imported
`stabConstant_minimizer`; the supporting-line hypothesis
it required is discharged by `supporting_integer_region`.
This is the payoff of the binodal characterization for the
finite chain. -/
theorem constant_minimizer_binodal (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      ≤ stabChainEnergy S0 kappa xs :=
  stabConstant_minimizer hk
    (fun x _ => supporting_integer_region S0 y h x) hmean

/-- Minimizer at exact threshold density. -/
theorem constant_minimizer_threshold (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : 19 ^ 8 ≤ 3 * (y - 361) ^ 4)
    (hmean : stabDevSum y xs = 0) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      ≤ stabChainEnergy S0 kappa xs :=
  stabConstant_minimizer hk
    (fun x _ => supporting_of_threshold S0 y h x) hmean

/-- Local-energy form of the minimizer: constant profile
local energy is `(length) * compF S0 y`, imported replicate
formula, and it bounds every same-mean profile. -/
theorem constant_local_minimizer (S0 y : Rat) (xs : List Rat)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0) :
    stabLocal S0 (List.replicate xs.length y)
      ≤ stabLocal S0 xs := by
  rw [stabLocal_replicate]
  exact chain_local_ge_mean S0 y xs h hmean

/-! ## Strictness from strict gap -/

/-- Summed strict bound: in the stable integer region, a
profile containing a site different from `y` has summed
local energy strictly above the supporting bound. Proved
by induction, using strict gap at the differing site and
the non-strict imported bound on the tail. -/
theorem chain_local_strict_bound (S0 y : Rat) (xs : List Rat)
    (h : y ≤ 86 ∨ 636 ≤ y)
    (hne : ∃ x ∈ xs, x ≠ y) :
    (xs.length : Rat) * compF S0 y
        + compFp y * stabDevSum y xs
      < stabLocal S0 xs := by
  have hfar : 19 ^ 8 < 3 * (y - 361) ^ 4 :=
    threshold_of_far y (by rcases h with h | h <;> grind)
  induction xs with
  | nil =>
      obtain ⟨x, hx, -⟩ := hne
      simp at hx
  | cons a xs ih =>
      have htail_bound := chain_supporting_bound S0 y xs h
      by_cases ha : a = y
      · rw [ha]
        have hne' : ∃ x ∈ xs, x ≠ y := by
          obtain ⟨x, hx, hxy⟩ := hne
          refine ⟨x, ?_, hxy⟩
          simp only [List.mem_cons] at hx
          rcases hx with hx | hx
          · exact absurd (hx.trans ha) hxy
          · exact hx
        have hih := ih hne'
        rw [stabLocal_cons]
        show (↑(y :: xs).length) * compF S0 y
            + compFp y * ((y - y) + stabDevSum y xs)
          < compF S0 y + stabLocal S0 xs
        simp only [List.length_cons]
        have hc : ((xs.length + 1 : Nat) : Rat)
            = (xs.length : Rat) + 1 := by grind
        rw [hc]
        generalize stabLocal S0 xs = L at hih htail_bound ⊢
        generalize stabDevSum y xs = D at hih ⊢
        generalize compF S0 y = C at hih ⊢
        generalize compFp y = F at hih ⊢
        generalize (xs.length : Rat) = n at hih ⊢
        grind
      · have hgap : 0 < tangentGap S0 a y :=
          gap_strict_of_far S0 a y hfar ha
        rw [stabLocal_cons]
        show (↑(a :: xs).length) * compF S0 y
            + compFp y * ((a - y) + stabDevSum y xs)
          < compF S0 a + stabLocal S0 xs
        simp only [List.length_cons]
        have hc : ((xs.length + 1 : Nat) : Rat)
            = (xs.length : Rat) + 1 := by grind
        rw [hc]
        unfold tangentGap at hgap
        generalize stabLocal S0 xs = L at htail_bound ⊢
        generalize stabDevSum y xs = D at htail_bound ⊢
        generalize compF S0 y = C at hgap htail_bound ⊢
        generalize compF S0 a = A at hgap ⊢
        generalize compFp y = F at hgap htail_bound ⊢
        generalize (xs.length : Rat) = n at htail_bound ⊢
        grind

/-- Strict minimizer in the stable integer region: any
same-mean profile with a site different from `y` has
strictly higher chain energy than the constant profile,
for any nonnegative coupling including `kappa = 0`. The
strictness comes from the gap, not from the coupling. -/
theorem strict_minimizer_binodal (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0)
    (hne : ∃ x ∈ xs, x ≠ y) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      < stabChainEnergy S0 kappa xs := by
  rw [stabChainEnergy_replicate]
  unfold stabChainEnergy
  have hloc := chain_local_strict_bound S0 y xs h hne
  rw [hmean] at hloc
  have hcou := stabCoupling_nonneg hk xs
  have hrep : stabCoupling kappa (List.replicate xs.length y)
      = 0 := stabCoupling_replicate kappa y xs.length
  grind

/-- Uniqueness in the stable integer region: a same-mean
profile whose chain energy is at most the constant
profile's, at any nonnegative coupling, is identically
`y`. No positivity of coupling and no nonemptiness are
needed; strict gap does the work. -/
theorem uniqueness_binodal (S0 kappa y : Rat) (xs : List Rat)
    (hk : 0 ≤ kappa) (h : y ≤ 86 ∨ 636 ≤ y)
    (hmean : stabDevSum y xs = 0)
    (htie : stabChainEnergy S0 kappa xs
      ≤ stabChainEnergy S0 kappa
          (List.replicate xs.length y)) :
    ∀ x ∈ xs, x = y := by
  intro x hx
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have hstrict := strict_minimizer_binodal S0 kappa y xs hk h
      hmean ⟨x, hx, hxy⟩
    grind

/-! ## Reflected pair at the reference mean -/

/-- Reflected pair excess, exact: two sites `y` and
`722 - y`, mean `361`, against two uniform `361` sites.
Excess is `(y - 361)^2 * ((y - 361)^4 - 19^8) / (2 * 19^8)`,
using `361^4 = 19^8`. Sign threshold here is
`(y - 361)^4` against `19^8`, distinct from the binodal
supporting threshold `3 * (y - 361)^4` against `19^8`. -/
theorem reflected_pair_excess (S0 y : Rat) :
    compF S0 y + compF S0 (722 - y) - 2 * compF S0 361
      = (y - 361) ^ 2 * ((y - 361) ^ 4 - 19 ^ 8)
        / (2 * 19 ^ 8) := by
  unfold compF LeanPool.DensityGradient.compF
  grind

/-- Reflected pair beats uniformity at the reference mean
strictly between the endpoints: for `0 < y < 722`,
`y ≠ 361`, the pair excess is negative. Phase separation
into reflected densities lowers local energy at mean
`361`, even though each reflected density far enough out
is itself binodal-stable. -/
theorem reflected_pair_beats_uniform (S0 y : Rat)
    (h1 : 0 < y) (h2 : y < 722) (hy : y ≠ 361) :
    compF S0 y + compF S0 (722 - y) < 2 * compF S0 361 := by
  have hex := reflected_pair_excess S0 y
  have hsq : (0 : Rat) < (y - 361) ^ 2 :=
    sq_pos_of_ne_bin (by grind)
  have h4 : (y - 361) ^ 4 < 19 ^ 8 := by
    have hlt : (y - 361) ^ 2 < 361 ^ 2 := by
      have hpos : 0 < (361 - (y - 361)) * (361 + (y - 361)) :=
        Rat.mul_pos (by grind) (by grind)
      grind
    have hprod : 0 < (361 ^ 2 - (y - 361) ^ 2)
        * (361 ^ 2 + (y - 361) ^ 2) :=
      Rat.mul_pos (by grind)
        (by have hnn := sq_nonneg_bin (y - 361); grind)
    have e1 : (y - 361) ^ 4 = ((y - 361) ^ 2) ^ 2 := by grind
    have e2 : (19 : Rat) ^ 8 = (361 ^ 2) ^ 2 := by grind
    rw [e1, e2]
    grind
  have hnum : (y - 361) ^ 2 * ((y - 361) ^ 4 - 19 ^ 8) < 0 :=
    mul_neg_bin hsq (by grind)
  have hden : (0 : Rat) < 2 * 19 ^ 8 := by grind
  have hneg : (y - 361) ^ 2 * ((y - 361) ^ 4 - 19 ^ 8)
      / (2 * 19 ^ 8) < 0 := by
    rw [Rat.div_lt_iff hden]
    grind
  grind

/-- Reflected pair endpoints: at `y = 0` and `y = 722` the
excess vanishes, since `(361)^4 = 19^8` exactly. -/
theorem reflected_pair_endpoints (S0 : Rat) :
    compF S0 0 + compF S0 722 = 2 * compF S0 361
    ∧ compF S0 722 + compF S0 0 = 2 * compF S0 361 := by
  constructor <;> unfold compF LeanPool.DensityGradient.compF <;> grind

/-- Two-site chain form: the reflected pair as a chain
profile has mean `361` and, between endpoints, lower local
energy than the constant `361` profile of length two.
Coupling is not included here; with coupling the bond term
must be added, which is the imported phase-separation
tradeoff, not re-derived. -/
theorem reflected_pair_chain (S0 y : Rat)
    (h1 : 0 < y) (h2 : y < 722) (hy : y ≠ 361) :
    stabDevSum 361 [y, 722 - y] = 0
    ∧ stabLocal S0 [y, 722 - y]
        < stabLocal S0 (List.replicate 2 361) := by
  constructor
  · show (y - 361) + ((722 - y - 361) + 0) = 0
    grind
  · rw [stabLocal_pair, stabLocal_replicate]
    have hbeat := reflected_pair_beats_uniform S0 y h1 h2 hy
    grind

end

end LeanPool.PreparedBinodal
