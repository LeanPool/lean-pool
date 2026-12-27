/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WignerMassCompanion.Weights

/-!
# Mass-energy tradeoff bounds for the finite proxy

This module proves the tradeoff that defines the companion
model, and states its fences as theorems.  For a normalized
finite Fock truncation, pushing the parity proxy down to
`-c` costs mean photon number at least `(1 + c) / 2`, and
the two-level distribution on vacuum and level one attains
that cost exactly.  A negative proxy needs mean above
`1 / 2`; a mean cap below `1 / 2` forces a positive proxy;
an even excited level is invisible to the proxy at any
energy.  None of these statements is about the true
absolute Wigner mass of LeanPool issue #1546: Fierthraix's
construction (original repo `Fierthraix/wigner-mass-energy`
v1.0.0, MIT, OpenAI Codex for Fierthraix) fixes that mass
at arbitrarily small mean photon number using coherences,
and no theorem here contradicts, restates, or claims that
result.  The contrast is the content: diagonal odd weight
pays for parity at rate one, coherence-based Wigner mass
does not pay that rate, and conflating the two quantities
is falsified by the exact thresholds below.

Also here: truncation tails.  Weight above a level `m`
obeys a Markov bound from the mean, and discarding the
tail moves the parity proxy by at most the discarded
weight, so a finite truncation approximates the proxy with
an exact rational error budget.  Scaling all weights
leaves the normalized mean and parity ratios unchanged, so
normalization is a choice of units, not physics.
-/

namespace LeanPool.WignerMassCompanion

public section

/-! ## The parity-deficit tradeoff -/

/-- Headline tradeoff: a normalized truncation with parity
proxy at most `-c` has mean photon number at least
`(1 + c) / 2`.  Fixed parity deficit cannot be had at
arbitrarily small mean in the diagonal finite model; the
cost is exact and linear in the deficit. -/
theorem parity_deficit_tradeoff {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) {c : Rat}
    (hc : parityProxy w n ≤ -c) :
    (1 + c) / 2 ≤ meanPhoton w n := by
  have hodd := normalized_odd_eq_half_one_sub_parity h
  have hle := oddWeight_le_mean h.1
  grind

/-- The same bound read from the energy side: a mean cap
`E` floors the parity proxy at `1 - 2 * E`.  Small energy
forces the proxy near the vacuum value `+1`. -/
theorem parity_ge_one_sub_two_mean {w : Nat → Rat}
    {n : Nat} (h : Normalized w n) :
    1 - 2 * meanPhoton w n ≤ parityProxy w n := by
  have hodd := normalized_odd_eq_half_one_sub_parity h
  have hle := oddWeight_le_mean h.1
  grind

theorem parity_ge_of_mean_le {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) {E : Rat}
    (hE : meanPhoton w n ≤ E) :
    1 - 2 * E ≤ parityProxy w n := by
  have h1 := parity_ge_one_sub_two_mean h
  grind

/-- A negative parity proxy requires mean photon number
strictly above one half.  The Wigner-origin sign of a
diagonal distribution cannot flip at small energy. -/
theorem negative_parity_requires_mean_gt_half
    {w : Nat → Rat} {n : Nat} (h : Normalized w n)
    (hneg : parityProxy w n < 0) :
    1 / 2 < meanPhoton w n := by
  have h1 := parity_ge_one_sub_two_mean h
  grind

theorem mean_le_half_parity_nonneg {w : Nat → Rat}
    {n : Nat} (h : Normalized w n)
    (hE : meanPhoton w n ≤ 1 / 2) :
    0 ≤ parityProxy w n := by
  have h1 := parity_ge_of_mean_le h hE
  grind

theorem mean_lt_half_parity_pos {w : Nat → Rat}
    {n : Nat} (h : Normalized w n)
    (hE : meanPhoton w n < 1 / 2) :
    0 < parityProxy w n := by
  have h1 := parity_ge_one_sub_two_mean h
  grind

/-- Zero mean forces the vacuum proxy value: a normalized
truncation with no mean photon number has parity proxy
exactly one.  There is no zero-energy sign flip. -/
theorem parity_eq_one_of_mean_eq_zero {w : Nat → Rat}
    {n : Nat} (h : Normalized w n)
    (hE : meanPhoton w n = 0) :
    parityProxy w n = 1 := by
  have h1 := parity_ge_one_sub_two_mean h
  have h2 := normalized_parity_mem_unit h
  grind

/-- The tradeoff bound is attained, at level one: for every
deficit `c` in `[0, 1]` the two-level distribution with
excited weight `(1 + c) / 2` on level one is normalized,
has parity proxy exactly `-c`, and mean exactly
`(1 + c) / 2`.  In the finite proxy model the infimum of
the mean at fixed deficit is a minimum.  This attainment
is a property of the proxy model only and says nothing
about attainment for the true Wigner mass. -/
theorem deficit_bound_attained_level_one {c : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ w n, Normalized w n ∧ parityProxy w n = -c
      ∧ meanPhoton w n = (1 + c) / 2 := by
  refine ⟨twoLevel 1 ((1 + c) / 2), 2, ?_, ?_, ?_⟩
  · exact twoLevel_normalized (by omega) (by omega)
      (by grind) (by grind)
  · rw [twoLevel_level_one_parity]; grind
  · rw [twoLevel_level_one_mean]

/-- Higher odd levels pay strictly more for the same
deficit: at odd level `2 * j + 1` with `j ≥ 1`, reaching
proxy `-c` by a two-level distribution costs
`(2 * j + 1) * (1 + c) / 2`, above the level-one optimum.
Spreading weight to higher levels never helps the proxy. -/
theorem higher_odd_level_costs_more {j : Nat} {c : Rat}
    (hj : 1 ≤ j) (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) :
    parityProxy (twoLevel (2 * j + 1) ((1 + c) / 2))
        (2 * j + 2) = -c
      ∧ meanPhoton (twoLevel (2 * j + 1) ((1 + c) / 2))
          (2 * j + 2)
        = ((2 * j + 1 : Nat) : Rat) * ((1 + c) / 2)
      ∧ (1 + c) / 2
        < ((2 * j + 1 : Nat) : Rat) * ((1 + c) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoLevel_odd_level_parity (by omega)]; grind
  · rw [twoLevel_mean (by omega)]
  · have h1 : (3 : Rat) ≤ ((2 * j + 1 : Nat) : Rat) := by
      have : 3 ≤ 2 * j + 1 := by omega
      exact_mod_cast this
    have h2 : (0 : Rat) < (1 + c) / 2 := by grind
    have h3 : (1 : Rat) * ((1 + c) / 2)
        < ((2 * j + 1 : Nat) : Rat) * ((1 + c) / 2) := by
      apply Rat.mul_lt_mul_of_pos_right _ h2
      grind
    grind

/-- Even levels are invisible to the proxy: a two-level
distribution on an even level has parity proxy exactly one
at every excited weight, while its mean grows without
bound in the level.  Energy spent in the even sector buys
no origin-sign change at all in this model. -/
theorem even_level_parity_blind {j : Nat} {eps : Rat}
    (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    Normalized (twoLevel (2 * j + 2) eps) (2 * j + 3)
      ∧ parityProxy (twoLevel (2 * j + 2) eps) (2 * j + 3) = 1
      ∧ meanPhoton (twoLevel (2 * j + 2) eps) (2 * j + 3)
          = ((2 * j + 2 : Nat) : Rat) * eps := by
  refine ⟨?_, ?_, ?_⟩
  · exact twoLevel_normalized (by omega) (by omega) h0 h1
  · have h := twoLevel_even_level_parity (j := j + 1)
      (n := 2 * j + 3) (by omega) (by omega) eps
    have heq : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [heq] at h
    exact h
  · rw [twoLevel_mean (by omega)]

/-- Odd weight is the whole story for the sign: the proxy
is negative exactly when odd weight exceeds even weight,
equivalently exceeds one half when normalized. -/
theorem parity_neg_iff_odd_gt_half {w : Nat → Rat}
    {n : Nat} (h : Normalized w n) :
    parityProxy w n < 0 ↔ 1 / 2 < oddWeight w n := by
  rw [normalized_parity_eq_one_sub_two_odd h]
  constructor <;> intro hh <;> grind

theorem parity_pos_iff_odd_lt_half {w : Nat → Rat}
    {n : Nat} (h : Normalized w n) :
    0 < parityProxy w n ↔ oddWeight w n < 1 / 2 := by
  rw [normalized_parity_eq_one_sub_two_odd h]
  constructor <;> intro hh <;> grind

theorem parity_eq_zero_iff_odd_eq_half {w : Nat → Rat}
    {n : Nat} (h : Normalized w n) :
    parityProxy w n = 0 ↔ oddWeight w n = 1 / 2 := by
  rw [normalized_parity_eq_one_sub_two_odd h]
  constructor <;> intro hh <;> grind

/-! ## Exact falsification thresholds -/

/-- Threshold: proxy at most `-1 / 2` needs mean at least
`3 / 4`.  A claimed diagonal distribution violating this
is not a distribution; the numbers are exact. -/
theorem threshold_parity_neg_half {w : Nat → Rat}
    {n : Nat} (h : Normalized w n)
    (hc : parityProxy w n ≤ -1 / 2) :
    3 / 4 ≤ meanPhoton w n := by
  have hc' : parityProxy w n ≤ -(1 / 2) := by grind
  have h1 := parity_deficit_tradeoff h hc'
  grind

/-- Threshold: mean at most `1 / 10` forces proxy at least
`4 / 5`, deep in positive territory.  Arbitrarily small
mean and fixed negative proxy are incompatible here, in
sharp contrast with the true Wigner-mass behavior in
issue #1546, which this theorem does not address. -/
theorem threshold_mean_tenth {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) (hE : meanPhoton w n ≤ 1 / 10) :
    4 / 5 ≤ parityProxy w n := by
  have h1 := parity_ge_of_mean_le h hE
  grind

theorem threshold_mean_hundredth {w : Nat → Rat}
    {n : Nat} (h : Normalized w n)
    (hE : meanPhoton w n ≤ 1 / 100) :
    49 / 50 ≤ parityProxy w n := by
  have h1 := parity_ge_of_mean_le h hE
  grind

/-- No sequence of normalized truncations with mean
tending to zero can keep the proxy below any fixed
negative level: for every `c > 0` there is an energy cap
below which proxy `-c` is impossible.  Stated as an exact
rational threshold, with no limits needed. -/
theorem small_mean_excludes_fixed_deficit {c : Rat}
    (hc : 0 < c) :
    ∃ E : Rat, 0 < E ∧ ∀ w n, Normalized w n →
      meanPhoton w n ≤ E → -c < parityProxy w n := by
  refine ⟨(1 + c) / 4, by grind, ?_⟩
  intro w n h hE
  by_cases hcon : -c < parityProxy w n
  · exact hcon
  · exfalso
    have hle : parityProxy w n ≤ -c := by grind
    have h1 := parity_deficit_tradeoff h hle
    grind

/-! ## Truncation tails -/

/-- Weight in levels `m` through `n - 1`: what a truncation
at `m` discards relative to a truncation at `n`. -/
@[expose] def tailWeight (w : Nat → Rat) (m n : Nat) : Rat :=
  mass w n - mass w m

/-- First moment in the tail, defined the same way. -/
@[expose] def tailMean (w : Nat → Rat) (m n : Nat) : Rat :=
  meanPhoton w n - meanPhoton w m

theorem tailWeight_nonneg {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    0 ≤ tailWeight w m n := by
  unfold tailWeight mass
  have h1 := sumBelow_mono_cutoff hmn h
  grind

theorem tailMean_nonneg {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    0 ≤ tailMean w m n := by
  unfold tailMean meanPhoton
  have h1 : sumBelow (fun i => (i : Rat) * w i) m
      ≤ sumBelow (fun i => (i : Rat) * w i) n := by
    apply sumBelow_mono_cutoff hmn
    intro i hi
    have h2 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
    exact Rat.mul_nonneg h2 (h i hi)
  grind

/-- Markov bound for the tail: levels at or above `m` each
contribute at least `m` photons per unit weight, so
`m * tailWeight ≤ tailMean ≤ meanPhoton`.  Small mean
forces a light tail at every level, quantitatively. -/
theorem tail_markov_bound {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    (m : Rat) * tailWeight w m n ≤ meanPhoton w n := by
  have hstep : ∀ d : Nat, NonnegOn w (m + d) →
      (m : Rat) * (mass w (m + d) - mass w m)
        ≤ meanPhoton w (m + d) - meanPhoton w m := by
    intro d
    induction d with
    | zero => intro _; simp only [Nat.add_zero]; grind
    | succ d ih =>
      intro hd
      have hd' : NonnegOn w (m + d) :=
        fun i hi => hd i (by omega)
      have hih := ih hd'
      have hidx : m + (d + 1) = (m + d) + 1 := by omega
      rw [hidx]
      unfold mass meanPhoton at *
      rw [sumBelow_succ, sumBelow_succ]
      have hw : 0 ≤ w (m + d) := hd (m + d) (by omega)
      have hmle : (m : Rat) ≤ ((m + d : Nat) : Rat) := by
        exact_mod_cast (by omega : m ≤ m + d)
      have hmul : (m : Rat) * w (m + d)
          ≤ ((m + d : Nat) : Rat) * w (m + d) :=
        Rat.mul_le_mul_of_nonneg_right hmle hw
      grind
  have hdeq : m + (n - m) = n := by omega
  have hmain := hstep (n - m) (by rw [hdeq]; exact h)
  rw [hdeq] at hmain
  have hmeanm : 0 ≤ meanPhoton w m :=
    meanPhoton_nonneg (fun i hi => h i (by omega))
  unfold tailWeight
  grind

theorem tailWeight_le_mean_div {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) (hm : 0 < m) :
    tailWeight w m n ≤ meanPhoton w n / (m : Rat) := by
  have h1 := tail_markov_bound hmn h
  have hm' : (0 : Rat) < m := by exact_mod_cast hm
  have hmne : (m : Rat) ≠ 0 := by grind
  have hinv : 0 ≤ ((m : Rat))⁻¹ := by
    have hpos : 0 < ((m : Rat))⁻¹ := Rat.inv_pos.mpr hm'
    grind
  have h2 : (m : Rat) * tailWeight w m n * ((m : Rat))⁻¹
      ≤ meanPhoton w n * ((m : Rat))⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right h1 hinv
  have h3 : (m : Rat) * tailWeight w m n * ((m : Rat))⁻¹
      = tailWeight w m n := by grind
  rw [h3] at h2
  grind

/-- Discarding the tail moves the parity proxy by at most
the discarded weight: truncation error for the proxy is
exactly budgeted by tail mass, with no hidden constants. -/
theorem truncation_parity_error_le_tail
    {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    absRat (parityProxy w n - parityProxy w m)
      ≤ tailWeight w m n := by
  have hstep : ∀ d : Nat, NonnegOn w (m + d) →
      absRat (parityProxy w (m + d) - parityProxy w m)
        ≤ mass w (m + d) - mass w m := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      unfold absRat; split <;> grind
    | succ d ih =>
      intro hd
      have hd' : NonnegOn w (m + d) :=
        fun i hi => hd i (by omega)
      have hih := ih hd'
      have hidx : m + (d + 1) = (m + d) + 1 := by omega
      rw [hidx]
      unfold parityProxy mass at *
      rw [sumBelow_succ, sumBelow_succ]
      have hw : 0 ≤ w (m + d) := hd (m + d) (by omega)
      have hsign : absRat (paritySign (m + d) * w (m + d))
          = w (m + d) := by
        rw [absRat_mul, absRat_paritySign,
          absRat_of_nonneg hw]
        grind
      have htri := absRat_add_le
        (sumBelow (fun i => paritySign i * w i) (m + d)
          - sumBelow (fun i => paritySign i * w i) m)
        (paritySign (m + d) * w (m + d))
      grind
  have hdeq : m + (n - m) = n := by omega
  have hmain := hstep (n - m) (by rw [hdeq]; exact h)
  rw [hdeq] at hmain
  unfold tailWeight
  exact hmain

/-- The same budget from the mean side: truncating at `m`
changes the proxy by at most `mean / m`.  A mean cap is
therefore also a truncation-accuracy certificate. -/
theorem truncation_parity_error_le_mean_div
    {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) (hm : 0 < m) :
    absRat (parityProxy w n - parityProxy w m)
      ≤ meanPhoton w n / (m : Rat) := by
  have h1 := truncation_parity_error_le_tail hmn h
  have h2 := tailWeight_le_mean_div hmn h hm
  grind

theorem mass_mono_cutoff {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    mass w m ≤ mass w n :=
  sumBelow_mono_cutoff hmn h

theorem mean_mono_cutoff {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    meanPhoton w m ≤ meanPhoton w n := by
  unfold meanPhoton
  apply sumBelow_mono_cutoff hmn
  intro i hi
  have h2 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  exact Rat.mul_nonneg h2 (h i hi)

theorem oddWeight_mono_cutoff {w : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : NonnegOn w n) :
    oddWeight w m ≤ oddWeight w n := by
  unfold oddWeight
  apply sumBelow_mono_cutoff hmn
  intro i hi
  split
  · grind
  · exact h i hi

/-! ## Scaling and normalization -/

/-- Rescaling every weight by a constant.  Normalization
is the choice of the constant that makes mass one. -/
@[expose] def scaleWeights (c : Rat) (w : Nat → Rat)
    (i : Nat) : Rat := c * w i

theorem scaleWeights_mass (c : Rat) (w : Nat → Rat)
    (n : Nat) :
    mass (scaleWeights c w) n = c * mass w n := by
  unfold mass scaleWeights
  exact sumBelow_smul c w n

theorem scaleWeights_mean (c : Rat) (w : Nat → Rat)
    (n : Nat) :
    meanPhoton (scaleWeights c w) n
      = c * meanPhoton w n := by
  unfold meanPhoton scaleWeights
  rw [← sumBelow_smul]
  apply sumBelow_congr
  intro i _; grind

theorem scaleWeights_parity (c : Rat) (w : Nat → Rat)
    (n : Nat) :
    parityProxy (scaleWeights c w) n
      = c * parityProxy w n := by
  unfold parityProxy scaleWeights
  rw [← sumBelow_smul]
  apply sumBelow_congr
  intro i _; grind

theorem scaleWeights_nonneg {c : Rat} (hc : 0 ≤ c)
    {w : Nat → Rat} {n : Nat} (h : NonnegOn w n) :
    NonnegOn (scaleWeights c w) n := by
  intro i hi
  unfold scaleWeights
  exact Rat.mul_nonneg hc (h i hi)

/-- Scaling invariance of the normalized quantities: for
any nonzero scale, mean per unit mass and parity per unit
mass are unchanged.  The tradeoff is a property of the
distribution's shape, not of its units. -/
theorem scaling_ratios_invariant {c : Rat} (hc : c ≠ 0)
    (w : Nat → Rat) (n : Nat) :
    meanPhoton (scaleWeights c w) n
        / mass (scaleWeights c w) n
      = meanPhoton w n / mass w n
    ∧ parityProxy (scaleWeights c w) n
        / mass (scaleWeights c w) n
      = parityProxy w n / mass w n := by
  rw [scaleWeights_mean, scaleWeights_mass,
    scaleWeights_parity]
  constructor <;> grind

/-- Every positive-mass truncation can be normalized by
scaling, and the normalized copy has the same mean and
parity per unit mass as the original. -/
theorem exists_normalized_scaling {w : Nat → Rat}
    {n : Nat} (h : NonnegOn w n) (hm : 0 < mass w n) :
    ∃ v, Normalized v n
      ∧ meanPhoton v n = meanPhoton w n / mass w n
      ∧ parityProxy v n = parityProxy w n / mass w n := by
  have hmne : mass w n ≠ 0 := by grind
  refine ⟨scaleWeights (1 / mass w n) w, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply scaleWeights_nonneg _ h
    have hpos : 0 < (mass w n)⁻¹ := Rat.inv_pos.mpr hm
    have : (0 : Rat) ≤ 1 / mass w n := by grind
    exact this
  · rw [scaleWeights_mass]
    have hmne : mass w n ≠ 0 := by grind
    grind
  · rw [scaleWeights_mean]; grind
  · rw [scaleWeights_parity]; grind

/-- The tradeoff in unnormalized form: parity deficit
relative to mass still costs mean relative to mass, at
the same rate.  Normalization hides nothing. -/
theorem unnormalized_deficit_tradeoff {w : Nat → Rat}
    {n : Nat} (h : NonnegOn w n) {c : Rat}
    (hc : parityProxy w n ≤ -c * mass w n) :
    (1 + c) / 2 * mass w n ≤ meanPhoton w n := by
  have hodd : oddWeight w n
      = (mass w n - parityProxy w n) / 2 := by
    rw [parityProxy_eq_even_sub_odd, mass_eq_even_add_odd]
    grind
  have hle := oddWeight_le_mean h
  grind

end

end LeanPool.WignerMassCompanion
