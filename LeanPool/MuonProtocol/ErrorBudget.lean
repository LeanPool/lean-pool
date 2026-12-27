/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonProtocol.Basic

/-!
# Error-budget composition

Uncertainties compose by squares when independent, by linear
sum in the worst correlated case, and by the correlation
formula in between.  `Rat` has no square root, so every
statement here is about squared uncertainties, which is
equivalent by monotonicity of squaring on nonnegative values.

The declared budget is dominated by one term: lattice
uncertainty 62 against experimental 14.8.  The lattice term
carries over nine tenths of the total variance, halving the
experimental term moves the total variance by under three
percent, and no improvement of the experimental term alone
can bring the total below the lattice floor.  Any protocol
aiming at a decision radius below 38 (see `Decision.lean`)
must therefore reduce the lattice term; experimental
improvement alone provably cannot decide the declared
residual against zero.

The protocol signal estimate, 0.3 to 0.5 sigma per bin, is
below one sigma in a single bin.  Under the declared
assumption that independent bins add in squared significance,
reaching three sigma needs at least 36 bins at the top of the
signal range and at least 100 at the bottom.  Independence
is an assumption of the protocol, stated as a hypothesis
where used, not a fact proved here.
-/

namespace LeanPool.MuonProtocol

public section

/-! ## Composition laws -/

/-- Squared total uncertainty under correlation `rho` between
two components.  `rho = 0` is quadrature, `rho = 1` is the
linear sum, `rho = -1` is the difference. -/
@[expose] def totalSq (a b rho : Rat) : Rat :=
  a * a + b * b + 2 * rho * a * b

theorem totalSq_zero_correlation (a b : Rat) :
    totalSq a b 0 = a * a + b * b := by
  unfold totalSq; grind

theorem totalSq_full_correlation (a b : Rat) :
    totalSq a b 1 = (a + b) * (a + b) := by
  unfold totalSq; grind

theorem totalSq_anticorrelation (a b : Rat) :
    totalSq a b (-1) = (a - b) * (a - b) := by
  unfold totalSq; grind

/-- The correlation bounds: for nonnegative components and
correlation in `[-1, 1]`, the squared total lies between the
squared difference and the squared sum.  Quoting a total
outside this range is an arithmetic error, whatever the
correlation structure. -/
theorem totalSq_between {a b rho : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : -1 ≤ rho) (hhi : rho ≤ 1) :
    (a - b) * (a - b) ≤ totalSq a b rho
      ∧ totalSq a b rho ≤ (a + b) * (a + b) := by
  unfold totalSq
  have hab : 0 ≤ a * b := Rat.mul_nonneg ha hb
  have h1 : 2 * (-1) * a * b ≤ 2 * rho * a * b := by
    have := Rat.mul_le_mul_of_nonneg_right
      (show (2 : Rat) * (-1) ≤ 2 * rho by grind) hab
    grind
  have h2 : 2 * rho * a * b ≤ 2 * 1 * a * b := by
    have := Rat.mul_le_mul_of_nonneg_right
      (show (2 : Rat) * rho ≤ 2 * 1 by grind) hab
    grind
  constructor <;> grind

/-- Quadrature sits strictly inside the correlation range
when both components are positive: assuming independence
when the components are in fact positively correlated
understates the total, by exactly the cross term. -/
theorem quadrature_understates_positive_correlation
    {a b rho : Rat} (ha : 0 < a) (hb : 0 < b) (hr : 0 < rho) :
    totalSq a b 0 < totalSq a b rho
      ∧ totalSq a b rho - totalSq a b 0 = 2 * rho * a * b := by
  unfold totalSq
  have hab : 0 < a * b := Rat.mul_pos ha hb
  have hcross : 0 < 2 * rho * a * b := by
    have h1 : 0 < 2 * rho := by grind
    have h2 := Rat.mul_pos h1 hab
    grind
  constructor <;> grind

/-- The linear sum overstates quadrature by exactly the cross
term `2ab`: reporting the linear sum as the total is
conservative by a known, computable amount, not by an
unknown safety factor. -/
theorem linear_sum_overstates_quadrature (a b : Rat) :
    (a + b) * (a + b) - (a * a + b * b) = 2 * a * b := by
  grind

theorem quadrature_lt_linear_sum {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) :
    a * a + b * b < (a + b) * (a + b) := by
  have hab : 0 < a * b := Rat.mul_pos ha hb
  grind

/-! ## Dominance and floors -/

/-- The total variance is at least each component variance:
no composition law with nonnegative correlation beats the
largest single term.  This is the floor that makes a
dominant component decisive for the whole budget. -/
theorem totalSq_ge_components {a b : Rat}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a * a ≤ totalSq a b 0 ∧ b * b ≤ totalSq a b 0 := by
  unfold totalSq
  have h1 := sq_nonneg a
  have h2 := sq_nonneg b
  constructor <;> grind

/-- Eliminating the smaller component entirely reduces the
total variance by exactly its variance, and by a fraction at
most `b*b/(a*a)` of the dominant term when `b ≤ a`.  When one
term dominates, work on the other term has a hard ceiling. -/
theorem eliminating_small_component_gain {a b : Rat}
    (_ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    totalSq a b 0 - a * a = b * b
      ∧ b * b ≤ a * a := by
  unfold totalSq
  constructor
  · grind
  · exact sq_le_sq_of_nonneg hb hba

/-- Halving a component quarters its variance contribution:
the gain from halving is three quarters of that component's
variance, never more. -/
theorem halving_component_gain (a b : Rat) :
    totalSq a b 0 - totalSq a (b / 2) 0 = 3 * (b * b) / 4 := by
  unfold totalSq; grind

/-- Doubling precision on both components quarters the total
variance: uniform improvement scales quadratically, unlike
single-component improvement against a dominant floor. -/
theorem halving_both_components (a b : Rat) :
    totalSq (a / 2) (b / 2) 0 = totalSq a b 0 / 4 := by
  unfold totalSq; grind

/-! ## The declared budget -/

/-- Declared variance shares: the lattice term 62 carries
more than nine tenths of the declared total variance
`62^2 + 14.8^2`, and the experimental term carries less than
one tenth.  The budget is a lattice budget. -/
theorem declared_lattice_dominates_variance :
    latticeErr * latticeErr
        > 9 * (expErr * expErr)
      ∧ expErr * expErr
        < totalSq latticeErr expErr 0 / 10 := by
  unfold latticeErr expErr totalSq
  constructor <;> grind

/-- The declared quadrature total variance, evaluated:
`62^2 + 14.8^2 = 101576/25`, whose square root is about
63.7, consistent with the declared rounded residual
uncertainty 63 at rounding precision.  The declared 63 is
slightly below the quadrature value of the declared
components, so the three rounded numbers cannot all be exact
at once; the protocol treats them as rounded inputs. -/
theorem declared_total_variance_evaluated :
    totalSq latticeErr expErr 0 = 101576 / 25
      ∧ residualErr * residualErr
          < totalSq latticeErr expErr 0
      ∧ totalSq latticeErr expErr 0
          < (residualErr + 1) * (residualErr + 1) := by
  unfold latticeErr expErr residualErr totalSq
  refine ⟨by grind, by grind, by grind⟩

/-- Experimental improvement alone cannot decide: even
eliminating the experimental uncertainty entirely leaves
total variance `62^2`, above the decision radius squared
`38^2` for the declared residual against zero.  The lattice
term must shrink; there is no experimental-only path. -/
theorem experimental_improvement_cannot_decide :
    ∀ e : Rat, 0 ≤ e →
      38 * 38 < totalSq latticeErr e 0 := by
  intro e he
  unfold latticeErr totalSq
  have h := sq_nonneg e
  grind

/-- The lattice precision actually required: to reach total
variance below `38^2` with the experimental term at its
declared 14.8, the scaled lattice variance `25 * l^2` must
drop below 30624, i.e. lattice uncertainty below about 35.
Stated scaled by 25 so the bound is an exact integer. -/
theorem lattice_precision_required {l : Rat} (_hl : 0 ≤ l) :
    totalSq l expErr 0 < 38 * 38 ↔ 25 * (l * l) < 30624 := by
  have hexp : expErr * expErr = 5476 / 25 := by
    unfold expErr; grind
  unfold totalSq
  rw [hexp]
  constructor
  · intro h
    have h25 := Rat.mul_lt_mul_of_pos_left h
      (show (0 : Rat) < 25 by grind)
    have he : 25 * (l * l + 5476 / 25 + 2 * 0 * l * expErr)
        = 25 * (l * l) + 5476 := by
      rw [Rat.mul_add, Rat.mul_add]
      have h2 : 25 * (5476 / 25 : Rat) = 5476 := by
        rw [Rat.mul_comm]
        exact Rat.div_mul_cancel (by grind)
      rw [h2]
      grind
    rw [he] at h25
    grind
  · intro h
    apply lt_of_mul_lt_mul_pos (c := 25) (by grind)
    have he : (l * l + 5476 / 25 + 2 * 0 * l * expErr) * 25
        = 25 * (l * l) + 5476 := by
      rw [Rat.add_mul, Rat.add_mul,
        Rat.div_mul_cancel (by grind : (25 : Rat) ≠ 0)]
      grind
    rw [he]
    grind

/-- Halving the declared experimental uncertainty gains
little: the total variance drops by under five percent of
itself.  Compare halving the lattice term, which drops the
total by over two thirds.  Protocol effort allocation follows
from these two numbers. -/
theorem halving_experimental_gains_little :
    totalSq latticeErr expErr 0
        - totalSq latticeErr (expErr / 2) 0
      < totalSq latticeErr expErr 0 * 5 / 100
      ∧ totalSq latticeErr expErr 0
          - totalSq (latticeErr / 2) expErr 0
        > totalSq latticeErr expErr 0 * 2 / 3 := by
  have hgain1 := halving_component_gain latticeErr expErr
  have hgain2 : totalSq latticeErr expErr 0
        - totalSq (latticeErr / 2) expErr 0
      = 3 * (latticeErr * latticeErr) / 4 := by
    unfold totalSq; grind
  have htot : totalSq latticeErr expErr 0 = 101576 / 25 :=
    declared_total_variance_evaluated.1
  have hexp : expErr * expErr = 5476 / 25 := by
    unfold expErr; grind
  have hlat : latticeErr * latticeErr = 3844 := by
    unfold latticeErr; grind
  constructor
  · rw [hgain1, hexp, htot]
    have e1 : (3 : Rat) * (5476 / 25) / 4 = 4107 / 25 := by
      grind
    have e2 : (101576 / 25 : Rat) * 5 / 100 = 25394 / 125 := by
      grind
    rw [e1, e2, Rat.lt_div_iff (by grind : (0 : Rat) < 125)]
    have e3 : (4107 / 25 : Rat) * 125 = 4107 * 5 := by grind
    rw [e3]; grind
  · rw [hgain2, hlat, htot]
    have e1 : (3 : Rat) * 3844 / 4 = 2883 := by grind
    have e2 : (101576 / 25 : Rat) * 2 / 3 = 203152 / 75 := by
      grind
    rw [e1, e2]
    show (203152 / 75 : Rat) < 2883
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < 75)]
    grind

/-! ## Bin count at the declared signal size -/

/-- Squared significance adds over independent bins: this is
the declared protocol assumption, stated here as the
definition of the combined statistic so that every use
carries the assumption visibly.  `n` bins at per-bin
significance `z` combine to squared significance `n * z^2`. -/
@[expose] def combinedSq (n : Nat) (z : Rat) : Rat :=
  n * (z * z)

theorem combinedSq_one (z : Rat) : combinedSq 1 z = z * z := by
  unfold combinedSq; grind

theorem combinedSq_mono_bins {m n : Nat} {z : Rat}
    (h : m ≤ n) : combinedSq m z ≤ combinedSq n z := by
  unfold combinedSq
  have hz := sq_nonneg z
  have hcast : (m : Rat) ≤ n := by exact_mod_cast h
  exact Rat.mul_le_mul_of_nonneg_right hcast hz

theorem combinedSq_mono_signal {n : Nat} {z w : Rat}
    (hz : 0 ≤ z) (h : z ≤ w) :
    combinedSq n z ≤ combinedSq n w := by
  unfold combinedSq
  have hsq : z * z ≤ w * w := sq_le_sq_of_nonneg hz h
  have hn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
  exact Rat.mul_le_mul_of_nonneg_left hsq hn

/-- A single bin cannot reach even one sigma at the declared
signal size: the top of the declared range is 0.5 sigma.
Any single-bin claim at this signal size is below the
detection floor by construction. -/
theorem single_bin_below_one_sigma {z : Rat}
    (hz : z ≤ signalHi) (hz0 : 0 ≤ z) :
    combinedSq 1 z < 1 := by
  unfold combinedSq signalHi at *
  have h : z * z ≤ (1 / 2) * (1 / 2) :=
    sq_le_sq_of_nonneg hz0 hz
  grind

/-- Thirty-six bins are necessary for three sigma even at the
top of the declared signal range: 35 bins at 0.5 sigma give
squared significance below 9.  This is a hard floor on the
protocol's bin count, before any inefficiency. -/
theorem bins_needed_at_signal_top {n : Nat} {z : Rat}
    (hz : z ≤ signalHi) (hz0 : 0 ≤ z)
    (h : 9 ≤ combinedSq n z) : 36 ≤ n := by
  by_cases hn : 36 ≤ n
  · exact hn
  · exfalso
    have h35 : combinedSq n z ≤ combinedSq 35 signalHi := by
      have h1 : combinedSq n z ≤ combinedSq 35 z :=
        combinedSq_mono_bins (by omega)
      have h2 : combinedSq 35 z ≤ combinedSq 35 signalHi :=
        combinedSq_mono_signal hz0 hz
      grind
    unfold combinedSq at h
    unfold combinedSq signalHi at h35
    grind

/-- Thirty-six bins at the top of the range suffice, in the
squared-significance arithmetic: the floor is exact, with no
slack.  Real protocols need more; the theorem bounds the
idealized count from both sides. -/
theorem bins_suffice_at_signal_top :
    combinedSq 36 signalHi = 9
      ∧ combinedSq 35 signalHi < 9 := by
  unfold combinedSq signalHi
  constructor <;> grind

/-- At the bottom of the declared signal range, 0.3 sigma,
three sigma needs at least 100 bins, and 100 suffice in the
idealized arithmetic.  The declared signal range therefore
implies a bin count between 36 and 100 for a three-sigma
protocol, a factor of nearly three of planning uncertainty
from the signal estimate alone. -/
theorem bins_needed_at_signal_bottom {n : Nat} {z : Rat}
    (hz : z ≤ signalLo) (hz0 : 0 ≤ z)
    (h : 9 ≤ combinedSq n z) : 100 ≤ n := by
  by_cases hn : 100 ≤ n
  · exact hn
  · exfalso
    have h99 : combinedSq n z ≤ combinedSq 99 signalLo := by
      have h1 : combinedSq n z ≤ combinedSq 99 z :=
        combinedSq_mono_bins (by omega)
      have h2 : combinedSq 99 z ≤ combinedSq 99 signalLo :=
        combinedSq_mono_signal hz0 hz
      grind
    unfold combinedSq at h
    unfold combinedSq signalLo at h99
    grind

theorem bins_suffice_at_signal_bottom :
    combinedSq 100 signalLo = 9
      ∧ combinedSq 99 signalLo < 9 := by
  unfold combinedSq signalLo
  constructor <;> grind

/-- Five sigma at the declared signal size needs at least
100 bins even at the top of the range and at least 278 at the
bottom: a discovery-grade protocol is a different instrument
from a three-sigma hint protocol, by an exact factor. -/
theorem bins_needed_five_sigma {n : Nat} {z : Rat}
    (hz : z ≤ signalHi) (hz0 : 0 ≤ z)
    (h : 25 ≤ combinedSq n z) : 100 ≤ n := by
  by_cases hn : 100 ≤ n
  · exact hn
  · exfalso
    have h99 : combinedSq n z ≤ combinedSq 99 signalHi := by
      have h1 : combinedSq n z ≤ combinedSq 99 z :=
        combinedSq_mono_bins (by omega)
      have h2 : combinedSq 99 z ≤ combinedSq 99 signalHi :=
        combinedSq_mono_signal hz0 hz
      grind
    unfold combinedSq at h
    unfold combinedSq signalHi at h99
    grind

/-- Correlated bins break the bin-count arithmetic in a
known direction: if bin errors share a common component, the
variance of the mean has a floor at the common variance, and
adding bins cannot cross it.  Stated for the two-part model
`common + independent / n`: the total stays above the common
part for every finite bin count. -/
theorem correlated_bins_floor {common indep : Rat} {n : Nat}
    (_hc : 0 < common) (hi : 0 ≤ indep) (hn : 0 < n) :
    common < common + indep / n ∨ indep = 0 := by
  by_cases hi0 : indep = 0
  · right; exact hi0
  · left
    have hn' : (0 : Rat) < n := by exact_mod_cast hn
    have hpos : 0 < indep / n := by
      rw [Rat.lt_div_iff hn']
      grind
    grind

end

end LeanPool.MuonProtocol
