/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Falsification
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Series-parallel companion: effective-resistance independence

Original finite-core companion by Joe Bolle with Kai,
Apache-2.0.  Human contribution by Joe Bolle: direction,
design, and review.  Kai (AI assistant) carried out the
Lean formalization.  Provenance is therefore mix, with
Joe Bolle the responsible author.  Companion to
Fierthraix's original proposal "Cubic obstruction for
power moments of series-parallel resistance" (LeanPool
issue #1542; Fierthraix/series-parallel-power-means,
Fierthraix's own work): no code or theorem copied, the
original theorem is not reproved or claimed, this package
does not close #1542, and Fierthraix is credited as
original proposer throughout.

Effective resistance is independent of representation in
exactly the senses proved here, and no stronger sense is
claimed.  A branch enters a series or parallel join only
through its effective resistance, so replacing a branch
by any valid network with the same resistance, in
particular by its equivalent single leaf, leaves every
join unchanged.  Commuting or regrouping joins and
mirroring the whole tree (reversing branch order at every
node) also leave resistance unchanged.  Under scaling of
every leaf, resistance itself scales, so it is not
scale-independent; the normalized quantities
`resistance / m1`, `resistance * conductanceSum`, and
the normalized cubic defect are scale-independent.

Equality in the two resistance bounds is characterized,
not merely attained: for a valid network,
`resistance = m1` iff there is no parallel node, and
`1 / resistance = conductanceSum` iff there is no series
node, with strict inequality otherwise.  Equal-leaf
chains attain the bounds and have the corresponding
only-node form.

Fence: this independence does not identify the network.
Networks with the same effective resistance can differ in
moments and leaf count, and networks with identical
moments of every order can differ in resistance; both
are witnessed in the main theorem below and in
`moments_and_resistance_do_not_identify`.
-/

namespace LeanPool.SeriesParallelCompanion

public section

/-! ## Mirroring: reversing branch order everywhere -/

/-- The mirror network: swap the two branches at every
node, keeping every leaf and every node kind.  This is
the global branch-order reversal of the tree. -/
@[expose] def mirror : Network → Network
  | .leaf r => .leaf r
  | .series a b => .series (mirror b) (mirror a)
  | .parallel a b => .parallel (mirror b) (mirror a)

theorem mirror_leaf (r : Rat) : mirror (.leaf r) = .leaf r := rfl

theorem mirror_series (a b : Network) :
    mirror (.series a b) = .series (mirror b) (mirror a) := rfl

theorem mirror_parallel (a b : Network) :
    mirror (.parallel a b)
      = .parallel (mirror b) (mirror a) := rfl

/-- Mirroring is an involution: reversing branch order
twice returns the original network. -/
theorem mirror_mirror : ∀ n : Network, mirror (mirror n) = n
  | .leaf _ => rfl
  | .series a b => by
      simp only [mirror_series, mirror_mirror a, mirror_mirror b]
  | .parallel a b => by
      simp only [mirror_parallel, mirror_mirror a, mirror_mirror b]

/-- Mirroring preserves validity. -/
theorem valid_mirror : ∀ {n : Network} (_h : Valid n), Valid (mirror n)
  | .leaf _r, h => h
  | .series _a _b, h => ⟨valid_mirror h.2, valid_mirror h.1⟩
  | .parallel _a _b, h => ⟨valid_mirror h.2, valid_mirror h.1⟩

/-- Effective resistance is independent of branch order:
mirroring the whole tree leaves it unchanged.  Series
uses commutativity of addition, parallel uses
commutativity of `par`. -/
theorem resistance_mirror : ∀ n : Network,
    resistance (mirror n) = resistance n
  | .leaf _ => rfl
  | .series a b => by
      simp only [mirror_series, resistance_series,
        resistance_mirror a, resistance_mirror b]
      grind
  | .parallel a b => by
      simp only [mirror_parallel, resistance_parallel,
        resistance_mirror a, resistance_mirror b, par_comm]

/-- Moments are likewise independent of branch order. -/
theorem moment_mirror (k : Nat) : ∀ n : Network,
    moment k (mirror n) = moment k n
  | .leaf _ => rfl
  | .series a b => by
      simp only [mirror_series, moment_series,
        moment_mirror k a, moment_mirror k b]
      grind
  | .parallel a b => by
      simp only [mirror_parallel, moment_parallel,
        moment_mirror k a, moment_mirror k b]
      grind

/-- Mirroring preserves leaf count. -/
theorem leafCount_mirror : ∀ n : Network,
    leafCount (mirror n) = leafCount n
  | .leaf _ => rfl
  | .series a b => by
      simp only [mirror_series, leafCount_series,
        leafCount_mirror a, leafCount_mirror b]
      grind
  | .parallel a b => by
      simp only [mirror_parallel, leafCount_parallel,
        leafCount_mirror a, leafCount_mirror b]
      grind

/-! ## A branch enters a join only through its resistance -/

/-- Branch-replacement independence, series join: only
the branch resistance matters, not its internal
representation. -/
theorem resistance_series_congr {a a' b : Network}
    (h : resistance a = resistance a') :
    resistance (.series a b) = resistance (.series a' b) := by
  simp only [resistance_series, h]

/-- Branch-replacement independence, parallel join. -/
theorem resistance_parallel_congr {a a' b : Network}
    (h : resistance a = resistance a') :
    resistance (.parallel a b)
      = resistance (.parallel a' b) := by
  simp only [resistance_parallel, h]

/-- Branch replacement on the right of a series join,
by commutativity. -/
theorem resistance_series_congr_right {a b b' : Network}
    (h : resistance b = resistance b') :
    resistance (.series a b) = resistance (.series a b') := by
  simp only [resistance_series, h]

/-- Branch replacement on the right of a parallel join. -/
theorem resistance_parallel_congr_right {a b b' : Network}
    (h : resistance b = resistance b') :
    resistance (.parallel a b)
      = resistance (.parallel a b') := by
  simp only [resistance_parallel, h]

/-- Collapsing a branch to its equivalent single leaf
leaves a series join unchanged. -/
theorem resistance_series_collapse (a b : Network) :
    resistance (.series (.leaf (resistance a)) b)
      = resistance (.series a b) := by
  simp only [resistance_series, resistance_leaf]

/-- Collapsing a branch to its equivalent single leaf
leaves a parallel join unchanged. -/
theorem resistance_parallel_collapse (a b : Network) :
    resistance (.parallel (.leaf (resistance a)) b)
      = resistance (.parallel a b) := by
  simp only [resistance_parallel, resistance_leaf]

/-- Every valid network has an equivalent single-leaf
representation: a valid leaf with the same effective
resistance and leaf count one.  The leaf need not share
the moments or topology of the original; see the fence
in the main theorem. -/
theorem exists_equivalent_leaf {n : Network} (h : Valid n) :
    ∃ m : Network, Valid m ∧ leafCount m = 1
      ∧ resistance m = resistance n :=
  ⟨.leaf (resistance n), resistance_pos h, rfl, rfl⟩

/-! ## Only-node networks and equality in the bounds -/

/-- No parallel node anywhere: every join is series.
A leaf counts as both only-series and only-parallel. -/
@[expose] def SeriesOnly : Network → Prop
  | .leaf _ => True
  | .series a b => SeriesOnly a ∧ SeriesOnly b
  | .parallel _ _ => False

/-- No series node anywhere: every join is parallel. -/
@[expose] def ParallelOnly : Network → Prop
  | .leaf _ => True
  | .series _ _ => False
  | .parallel a b => ParallelOnly a ∧ ParallelOnly b

theorem seriesOnly_leaf (r : Rat) : SeriesOnly (.leaf r) := trivial

theorem parallelOnly_leaf (r : Rat) :
    ParallelOnly (.leaf r) := trivial

theorem not_seriesOnly_parallel (a b : Network) :
    ¬ SeriesOnly (.parallel a b) := fun h => h

theorem not_parallelOnly_series (a b : Network) :
    ¬ ParallelOnly (.series a b) := fun h => h

/-- A series chain has no parallel node. -/
theorem seriesOnly_seriesChain (r : Rat) :
    ∀ k : Nat, SeriesOnly (seriesChain k r)
  | 0 => trivial
  | k + 1 => ⟨seriesOnly_seriesChain r k, trivial⟩

/-- A parallel chain has no series node. -/
theorem parallelOnly_parallelChain (r : Rat) :
    ∀ k : Nat, ParallelOnly (parallelChain k r)
  | 0 => trivial
  | k + 1 => ⟨parallelOnly_parallelChain r k, trivial⟩

/-- Equality characterization, series side: a valid
network attains `resistance = m1` iff it has no parallel
node.  Attainment by series chains is the forward
witness; any parallel node anywhere, however deeply
nested, makes the bound strict. -/
theorem resistance_eq_m1_iff_seriesOnly :
    ∀ {n : Network} (_h : Valid n),
      resistance n = m1 n ↔ SeriesOnly n
  | .leaf r, _h => by
      simp only [resistance_leaf, m1_leaf]
      trivial
  | .series a b, h => by
      have iha := resistance_eq_m1_iff_seriesOnly h.1
      have ihb := resistance_eq_m1_iff_seriesOnly h.2
      have hle_a := resistance_le_m1 h.1
      have hle_b := resistance_le_m1 h.2
      simp only [resistance_series, m1_series]
      constructor
      · intro heq
        have hea : resistance a = m1 a := by grind
        have heb : resistance b = m1 b := by grind
        exact ⟨iha.mp hea, ihb.mp heb⟩
      · intro honly
        have hea : resistance a = m1 a := iha.mpr honly.1
        have heb : resistance b = m1 b := ihb.mpr honly.2
        grind
  | .parallel a b, h => by
      have hlt := resistance_parallel_lt_m1 h
      constructor
      · intro heq; grind
      · intro honly; exact absurd honly
          (not_seriesOnly_parallel a b)

/-- Strict form: any parallel node anywhere makes
`resistance < m1`. -/
theorem resistance_lt_m1_of_not_seriesOnly {n : Network}
    (h : Valid n) (hnot : ¬ SeriesOnly n) :
    resistance n < m1 n := by
  have hle := resistance_le_m1 h
  by_cases heq : resistance n = m1 n
  · exact absurd ((resistance_eq_m1_iff_seriesOnly h).mp heq)
      hnot
  · grind

/-- Equality characterization, parallel side: a valid
network attains `1 / resistance = conductanceSum` iff
it has no series node.  Any series node anywhere makes
the conductance bound strict. -/
theorem one_div_resistance_eq_conductanceSum_iff_parallelOnly :
    ∀ {n : Network} (_h : Valid n),
      1 / resistance n = conductanceSum n ↔ ParallelOnly n
  | .leaf r, _h => by
      simp only [resistance_leaf, conductanceSum_leaf]
      trivial
  | .series a b, h => by
      have hlt := one_div_resistance_series_lt h
      constructor
      · intro heq; grind
      · intro honly; exact absurd honly
          (not_parallelOnly_series a b)
  | .parallel a b, h => by
      have iha :=
        one_div_resistance_eq_conductanceSum_iff_parallelOnly h.1
      have ihb :=
        one_div_resistance_eq_conductanceSum_iff_parallelOnly h.2
      have hle_a := one_div_resistance_le_conductanceSum h.1
      have hle_b := one_div_resistance_le_conductanceSum h.2
      have hpar : 1 / resistance (.parallel a b)
          = 1 / resistance a + 1 / resistance b := by
        simp only [resistance_parallel]
        exact one_div_par (resistance_pos h.1)
          (resistance_pos h.2)
      rw [hpar, conductanceSum_parallel]
      constructor
      · intro heq
        have hea : 1 / resistance a = conductanceSum a := by
          grind
        have heb : 1 / resistance b = conductanceSum b := by
          grind
        exact ⟨iha.mp hea, ihb.mp heb⟩
      · intro honly
        have hea : 1 / resistance a = conductanceSum a :=
          iha.mpr honly.1
        have heb : 1 / resistance b = conductanceSum b :=
          ihb.mpr honly.2
        grind

/-- Strict form: any series node anywhere makes
`1 / resistance < conductanceSum`. -/
theorem one_div_resistance_lt_conductanceSum_of_not_parallelOnly
    {n : Network} (h : Valid n) (hnot : ¬ ParallelOnly n) :
    1 / resistance n < conductanceSum n := by
  have hle := one_div_resistance_le_conductanceSum h
  by_cases heq : 1 / resistance n = conductanceSum n
  · exact absurd
      ((one_div_resistance_eq_conductanceSum_iff_parallelOnly
        h).mp heq) hnot
  · grind

/-! ## Normalized resistance and scaling independence -/

/-- Normalized resistance `resistance / m1`: the
scale-free share of the leaf sum that survives as
effective resistance.  At most one, with equality iff
there is no parallel node. -/
@[expose] def resistanceRatio (n : Network) : Rat :=
  resistance n / m1 n

/-- Normalized conductance
`(1 / resistance) / conductanceSum`: at most one, with
equality iff there is no series node. -/
@[expose] def conductanceRatio (n : Network) : Rat :=
  (1 / resistance n) / conductanceSum n

theorem resistanceRatio_pos {n : Network} (h : Valid n) :
    0 < resistanceRatio n :=
  div_pos_of_pos (resistance_pos h) (m1_pos h)

theorem resistanceRatio_le_one {n : Network} (h : Valid n) :
    resistanceRatio n ≤ 1 := by
  unfold resistanceRatio
  apply div_le_of_le_mul (m1_pos h)
  have hle := resistance_le_m1 h
  grind

theorem resistanceRatio_eq_one_iff {n : Network} (h : Valid n) :
    resistanceRatio n = 1 ↔ SeriesOnly n := by
  unfold resistanceRatio
  constructor
  · intro heq
    have hm1 : m1 n ≠ 0 := by
      have := m1_pos h; grind
    have heq' : resistance n = m1 n := by grind
    exact (resistance_eq_m1_iff_seriesOnly h).mp heq'
  · intro honly
    have heq : resistance n = m1 n :=
      (resistance_eq_m1_iff_seriesOnly h).mpr honly
    rw [heq]
    have hm1 : m1 n ≠ 0 := by
      have := m1_pos h; grind
    grind

theorem conductanceRatio_pos {n : Network} (h : Valid n) :
    0 < conductanceRatio n :=
  div_pos_of_pos (one_div_pos (resistance_pos h))
    (conductanceSum_pos h)

theorem conductanceRatio_le_one {n : Network} (h : Valid n) :
    conductanceRatio n ≤ 1 := by
  unfold conductanceRatio
  apply div_le_of_le_mul (conductanceSum_pos h)
  have hle := one_div_resistance_le_conductanceSum h
  grind

theorem conductanceRatio_eq_one_iff {n : Network}
    (h : Valid n) :
    conductanceRatio n = 1 ↔ ParallelOnly n := by
  unfold conductanceRatio
  constructor
  · intro heq
    have hC : conductanceSum n ≠ 0 := by
      have := conductanceSum_pos h; grind
    have heq' : 1 / resistance n = conductanceSum n := by
      grind
    exact
      (one_div_resistance_eq_conductanceSum_iff_parallelOnly
        h).mp heq'
  · intro honly
    have heq : 1 / resistance n = conductanceSum n :=
      (one_div_resistance_eq_conductanceSum_iff_parallelOnly
        h).mpr honly
    rw [heq]
    have hC : conductanceSum n ≠ 0 := by
      have := conductanceSum_pos h; grind
    grind

/-- Scaling every leaf by `c > 0` divides total
conductance by `c`: the dual form of resistance scaling. -/
theorem conductanceSum_scale {c : Rat} (hc : 0 < c) :
    ∀ {n : Network} (_h : Valid n),
      conductanceSum (scale c n)
        = (1 / c) * conductanceSum n
  | .leaf r, h => by
      have hr : 0 < r := h
      simp only [scale_leaf, conductanceSum_leaf]
      have h1 : c ≠ 0 := by grind
      have h2 : r ≠ 0 := by grind
      grind
  | .series a b, h => by
      simp only [scale_series, conductanceSum_series,
        conductanceSum_scale hc h.1,
        conductanceSum_scale hc h.2]
      grind
  | .parallel a b, h => by
      simp only [scale_parallel, conductanceSum_parallel,
        conductanceSum_scale hc h.1,
        conductanceSum_scale hc h.2]
      grind

/-- Normalized resistance is independent of leaf scaling:
scaling every leaf leaves `resistance / m1` unchanged,
although resistance itself scales by the same factor. -/
theorem resistanceRatio_scale {c : Rat} (hc : 0 < c)
    {n : Network} (h : Valid n) :
    resistanceRatio (scale c n) = resistanceRatio n := by
  have hR := (scale_resistance_moment hc h 1).1
  have hm1 : m1 (scale c n) = c * m1 n := by
    have h1 := (scale_resistance_moment hc h 1).2
    unfold m1 at h1 ⊢
    rw [h1]; grind
  unfold resistanceRatio
  rw [hR, hm1]
  have h1 : c ≠ 0 := by grind
  have h2 : m1 n ≠ 0 := by
    have := m1_pos h; grind
  grind

/-- Normalized conductance is independent of leaf
scaling. -/
theorem conductanceRatio_scale {c : Rat} (hc : 0 < c)
    {n : Network} (h : Valid n) :
    conductanceRatio (scale c n) = conductanceRatio n := by
  have hR := (scale_resistance_moment hc h 0).1
  have hC := conductanceSum_scale hc h
  unfold conductanceRatio
  rw [hR, hC]
  have h1 : c ≠ 0 := by grind
  have h2 : resistance n ≠ 0 := resistance_ne_zero h
  have h3 : conductanceSum n ≠ 0 := by
    have := conductanceSum_pos h; grind
  grind

/-- The product `resistance * conductanceSum` is
independent of leaf scaling: the two factors scale in
opposite directions and cancel. -/
theorem resistance_mul_conductanceSum_scale {c : Rat}
    (hc : 0 < c) {n : Network} (h : Valid n) :
    resistance (scale c n) * conductanceSum (scale c n)
      = resistance n * conductanceSum n := by
  rw [(scale_resistance_moment hc h 0).1,
    conductanceSum_scale hc h]
  have h1 : c ≠ 0 := by grind
  grind

/-- The normalized cubic defect
`cubicDefect / (m1 * m3)` is independent of leaf
scaling: numerator and denominator both scale by the
fourth power. -/
theorem cubicDefect_ratio_scale {c : Rat} (hc : 0 < c)
    {n : Network} (h : Valid n) :
    cubicDefect (scale c n)
        / (m1 (scale c n) * m3 (scale c n))
      = cubicDefect n / (m1 n * m3 n) := by
  have h1 := (scale_resistance_moment hc h 1).2
  have h3 := (scale_resistance_moment hc h 3).2
  have hm1 : m1 (scale c n) = c * m1 n := by
    unfold m1 at h1 ⊢; rw [h1]; grind
  have hm3 : m3 (scale c n) = c ^ 3 * m3 n := by
    unfold m3 at h3 ⊢; rw [h3]
  rw [cubicDefect_scale hc h, hm1, hm3]
  have hc0 : c ≠ 0 := by grind
  have hm10 : m1 n ≠ 0 := by
    have := m1_pos h; grind
  have hm30 : m3 n ≠ 0 := by
    have := m3_pos h; grind
  grind

/-! ## Main independence results -/

/-- Main result: effective resistance is independent of
representation and branch order, in the exact senses
stated.  Replacing either branch of either join by a
network of equal resistance changes nothing; collapsing
a branch to its equivalent leaf changes nothing; joins
commute and associate; mirroring the whole tree changes
neither resistance, moments, nor leaf count; and every
valid network has an equivalent single leaf.  Fence:
equal resistance does not identify moments or leaf
count, and equal moments of every order do not identify
resistance, witnessed explicitly. -/
theorem effective_resistance_representation_independence :
    (∀ {a a' b : Network} (_h : resistance a = resistance a'),
        resistance (.series a b) = resistance (.series a' b)
          ∧ resistance (.parallel a b)
            = resistance (.parallel a' b)
          ∧ resistance (.series b a)
            = resistance (.series b a')
          ∧ resistance (.parallel b a)
            = resistance (.parallel b a'))
      ∧ (∀ a b : Network,
          resistance (.series (.leaf (resistance a)) b)
            = resistance (.series a b)
            ∧ resistance (.parallel (.leaf (resistance a)) b)
              = resistance (.parallel a b))
      ∧ (∀ a b : Network,
          resistance (.series a b) = resistance (.series b a)
            ∧ resistance (.parallel a b)
              = resistance (.parallel b a))
      ∧ (∀ {a b c : Network} (_ha : Valid a) (_hb : Valid b)
            (_hc : Valid c),
          resistance (.series (.series a b) c)
              = resistance (.series a (.series b c))
            ∧ resistance (.parallel (.parallel a b) c)
              = resistance (.parallel a (.parallel b c)))
      ∧ (∀ n : Network, resistance (mirror n) = resistance n
          ∧ (∀ k : Nat, moment k (mirror n) = moment k n)
          ∧ leafCount (mirror n) = leafCount n
          ∧ mirror (mirror n) = n)
      ∧ (∀ {n : Network} (_h : Valid n),
          ∃ m : Network, Valid m ∧ leafCount m = 1
            ∧ resistance m = resistance n)
      ∧ (∃ a b : Network, Valid a ∧ Valid b
          ∧ resistance a = resistance b ∧ m2 a ≠ m2 b
          ∧ leafCount a ≠ leafCount b)
      ∧ (∃ a b : Network, Valid a ∧ Valid b
          ∧ (∀ k : Nat, moment k a = moment k b)
          ∧ resistance a ≠ resistance b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a a' b h
    exact ⟨resistance_series_congr h,
      resistance_parallel_congr h,
      resistance_series_congr_right h,
      resistance_parallel_congr_right h⟩
  · intro a b
    exact ⟨resistance_series_collapse a b,
      resistance_parallel_collapse a b⟩
  · intro a b
    exact ⟨resistance_series_comm a b,
      resistance_parallel_comm a b⟩
  · intro a b c ha hb hc
    exact ⟨resistance_series_assoc a b c,
      resistance_parallel_assoc ha hb hc⟩
  · intro n
    exact ⟨resistance_mirror n,
      fun k => moment_mirror k n, leafCount_mirror n,
      mirror_mirror n⟩
  · intro n h
    exact exists_equivalent_leaf h
  · refine ⟨.leaf 2, .series (.leaf 1) (.leaf 1),
      show (0 : Rat) < 2 by decide,
      ⟨show (0 : Rat) < 1 by decide,
        show (0 : Rat) < 1 by decide⟩, ?_, ?_, ?_⟩ <;>
      simp only [resistance_leaf, resistance_series,
        m2_leaf, m2_two_leaf, leafCount_leaf,
        leafCount_series] <;> grind
  · refine ⟨.series (.leaf 1) (.leaf 2),
      .parallel (.leaf 1) (.leaf 2),
      ⟨show (0 : Rat) < 1 by decide,
        show (0 : Rat) < 2 by decide⟩,
      ⟨show (0 : Rat) < 1 by decide,
        show (0 : Rat) < 2 by decide⟩,
      fun k => moment_series_eq_parallel k _ _, ?_⟩
    simp only [resistance_series, resistance_parallel,
      resistance_leaf, par]
    grind

/-- Main result: normalized effective resistance is
independent of leaf scaling, while resistance itself is
not.  Scaling every leaf by `c > 0` leaves
`resistanceRatio`, `conductanceRatio`,
`resistance * conductanceSum`, and the normalized cubic
defect unchanged, and leaves the normalized bounds and
their equality cases where they were; the witness at the
end shows the unnormalized resistance does move, so no
stronger scale-independence is claimed. -/
theorem effective_resistance_scale_independence :
    ∀ {c : Rat} (_hc : 0 < c) {n : Network} (_h : Valid n),
      resistanceRatio (scale c n) = resistanceRatio n
        ∧ conductanceRatio (scale c n) = conductanceRatio n
        ∧ resistance (scale c n) * conductanceSum (scale c n)
          = resistance n * conductanceSum n
        ∧ cubicDefect (scale c n)
            / (m1 (scale c n) * m3 (scale c n))
          = cubicDefect n / (m1 n * m3 n)
        ∧ 0 < resistanceRatio n ∧ resistanceRatio n ≤ 1
        ∧ 0 < conductanceRatio n ∧ conductanceRatio n ≤ 1
        ∧ resistance (.leaf 1) ≠ resistance (scale 2 (.leaf 1)) := by
  intro c hc n h
  refine ⟨resistanceRatio_scale hc h,
    conductanceRatio_scale hc h,
    resistance_mul_conductanceSum_scale hc h,
    cubicDefect_ratio_scale hc h, resistanceRatio_pos h,
    resistanceRatio_le_one h, conductanceRatio_pos h,
    conductanceRatio_le_one h, ?_⟩
  simp only [scale_leaf, resistance_leaf]
  grind

/-- Main result: equality and attainment in the
resistance bounds are characterized exactly.  For a
valid network, `resistance = m1` iff there is no
parallel node and `1 / resistance = conductanceSum` iff
there is no series node, with strict inequality in the
complementary cases; the normalized ratios equal one in
exactly the same cases; and equal-leaf series and
parallel chains attain the bounds and have the
corresponding only-node form, so both equality cases
are inhabited at every size. -/
theorem resistance_equality_attainment_characterization :
    (∀ {n : Network} (_h : Valid n),
        (resistance n = m1 n ↔ SeriesOnly n)
          ∧ (1 / resistance n = conductanceSum n
            ↔ ParallelOnly n)
          ∧ (¬ SeriesOnly n → resistance n < m1 n)
          ∧ (¬ ParallelOnly n
            → 1 / resistance n < conductanceSum n)
          ∧ (resistanceRatio n = 1 ↔ SeriesOnly n)
          ∧ (conductanceRatio n = 1 ↔ ParallelOnly n))
      ∧ (∀ {k : Nat} {r : Rat} (_hr : 0 < r),
          SeriesOnly (seriesChain k r)
            ∧ ParallelOnly (parallelChain k r)
            ∧ resistance (seriesChain k r)
              = m1 (seriesChain k r)
            ∧ 1 / resistance (parallelChain k r)
              = conductanceSum (parallelChain k r)
            ∧ resistanceRatio (seriesChain k r) = 1
            ∧ conductanceRatio (parallelChain k r) = 1) := by
  constructor
  · intro n h
    exact ⟨resistance_eq_m1_iff_seriesOnly h,
      one_div_resistance_eq_conductanceSum_iff_parallelOnly h,
      resistance_lt_m1_of_not_seriesOnly h,
      one_div_resistance_lt_conductanceSum_of_not_parallelOnly h,
      resistanceRatio_eq_one_iff h,
      conductanceRatio_eq_one_iff h⟩
  · intro k r hr
    have hseries := valid_seriesChain hr k
    have hparallel := valid_parallelChain hr k
    have honly_s := seriesOnly_seriesChain r k
    have honly_p := parallelOnly_parallelChain r k
    refine ⟨honly_s, honly_p, ?_, ?_, ?_, ?_⟩
    · exact (resistance_eq_m1_iff_seriesOnly hseries).mpr
        honly_s
    · exact
        (one_div_resistance_eq_conductanceSum_iff_parallelOnly
          hparallel).mpr honly_p
    · exact (resistanceRatio_eq_one_iff hseries).mpr honly_s
    · exact (conductanceRatio_eq_one_iff hparallel).mpr
        honly_p

/-! ## Sequential unit attachments

The Calkin–Wilf branches describe the two possible unit attachments. In this family,
the resistance identifies the full history, and the finite levels have exact upper-tail counts.
-/

/-- The outermost unit attachment comes first. True denotes series and false denotes parallel. -/
def attachmentCircuit : List Bool → Network
  | [] => .leaf 1
  | true :: history => .series (attachmentCircuit history) (.leaf 1)
  | false :: history => .parallel (attachmentCircuit history) (.leaf 1)

@[simp] private theorem resistance_attachment_nil : resistance (attachmentCircuit []) = 1 := rfl

@[simp] private theorem resistance_attachment_series (history : List Bool) :
    resistance (attachmentCircuit (true :: history)) =
      resistance (attachmentCircuit history) + 1 := rfl

@[simp] private theorem resistance_attachment_parallel (history : List Bool) :
    resistance (attachmentCircuit (false :: history)) =
      par (resistance (attachmentCircuit history)) 1 := rfl

theorem valid_attachmentCircuit (history : List Bool) : Valid (attachmentCircuit history) := by
  induction history with
  | nil => exact valid_leaf.mpr (by decide)
  | cons branch history ih =>
    cases branch
    · exact valid_parallel.mpr ⟨ih, valid_leaf.mpr (by decide)⟩
    · exact valid_series.mpr ⟨ih, valid_leaf.mpr (by decide)⟩

theorem leafCount_attachmentCircuit (history : List Bool) :
    leafCount (attachmentCircuit history) = history.length + 1 := by
  induction history with
  | nil => rfl
  | cons branch history ih =>
    cases branch
    · simp only [attachmentCircuit, leafCount_parallel, leafCount_leaf, ih, List.length_cons]
    · simp only [attachmentCircuit, leafCount_series, leafCount_leaf, ih, List.length_cons]

private theorem attachmentResistance_pos (history : List Bool) :
    0 < resistance (attachmentCircuit history) :=
  resistance_pos (valid_attachmentCircuit history)

private theorem parallelUnit_lt_one (r : Rat) (hr : 0 < r) : par r 1 < 1 :=
  par_lt_right hr (by decide)

private theorem parallelUnit_injOn : Set.InjOn (fun r : Rat => par r 1) (Set.Ioi 0) := by
  intro a ha b hb equality
  rcases lt_trichotomy a b with less | same | greater
  · exact (ne_of_lt (par_lt_par_left ha hb (by decide) less) equality).elim
  · exact same
  · exact (ne_of_lt (par_lt_par_left hb ha (by decide) greater) equality.symm).elim

/-- Effective resistance identifies the entire history of sequential unit attachments. -/
theorem attachmentResistance_injective :
    Function.Injective (fun history => resistance (attachmentCircuit history)) := by
  intro first
  induction first with
  | nil =>
    rintro (_ | ⟨branch, rest⟩) equality
    · rfl
    cases branch
    · simp only [resistance_attachment_nil, resistance_attachment_parallel] at equality
      have bound := parallelUnit_lt_one _ (attachmentResistance_pos rest)
      linarith
    · simp only [resistance_attachment_nil, resistance_attachment_series] at equality
      have positive := attachmentResistance_pos rest
      linarith
  | cons branch rest ih =>
    rintro (_ | ⟨other, tail⟩) equality
    · cases branch
      · simp only [resistance_attachment_nil, resistance_attachment_parallel] at equality
        have bound := parallelUnit_lt_one _ (attachmentResistance_pos rest)
        linarith
      · simp only [resistance_attachment_nil, resistance_attachment_series] at equality
        have positive := attachmentResistance_pos rest
        linarith
    cases branch <;> cases other
    · simp only [resistance_attachment_parallel] at equality
      rw [ih (parallelUnit_injOn (attachmentResistance_pos rest)
        (attachmentResistance_pos tail) equality)]
    · simp only [resistance_attachment_parallel, resistance_attachment_series] at equality
      have lower := attachmentResistance_pos tail
      have upper := parallelUnit_lt_one _ (attachmentResistance_pos rest)
      linarith
    · simp only [resistance_attachment_parallel, resistance_attachment_series] at equality
      have lower := attachmentResistance_pos rest
      have upper := parallelUnit_lt_one _ (attachmentResistance_pos tail)
      linarith
    · simp only [resistance_attachment_series] at equality
      rw [ih (add_right_cancel equality)]

/-- The set of effective resistances after a given number of sequential unit attachments. -/
def attachmentResistances : Nat → Finset Rat
  | 0 => {1}
  | depth + 1 =>
    ((attachmentResistances depth).image (· + 1)) ∪
      ((attachmentResistances depth).image (fun r => par r 1))

/-- The finite enumeration consists exactly of the resistances of the prescribed circuits. -/
theorem mem_attachmentResistances_iff (depth : Nat) (r : Rat) :
    r ∈ attachmentResistances depth ↔
      ∃ history : List Bool,
        history.length = depth ∧ resistance (attachmentCircuit history) = r := by
  induction depth generalizing r with
  | zero => simp [attachmentResistances, eq_comm]
  | succ depth ih =>
    rw [attachmentResistances, Finset.mem_union]
    simp only [Finset.mem_image, ih]
    constructor
    · rintro (⟨u, ⟨history, length, rfl⟩, rfl⟩ | ⟨u, ⟨history, length, rfl⟩, rfl⟩)
      · exact ⟨true :: history, by simp [length], by simp⟩
      · exact ⟨false :: history, by simp [length], by simp⟩
    · rintro ⟨(_ | ⟨branch, history⟩), length, rfl⟩
      · simp at length
      have hlength := Nat.succ.inj length
      cases branch
      · exact Or.inr ⟨_, ⟨history, hlength, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨history, hlength, rfl⟩, rfl⟩

private theorem attachmentResistances_pos {depth : Nat} {r : Rat}
    (hr : r ∈ attachmentResistances depth) : 0 < r := by
  obtain ⟨history, _, rfl⟩ := (mem_attachmentResistances_iff depth r).mp hr
  exact attachmentResistance_pos history

private theorem card_seriesImage (s : Finset Rat) : (s.image (· + 1)).card = s.card :=
  Finset.card_image_of_injective s fun _ _ h => add_right_cancel h

/-- The level with `n` attachments has `2 ^ n` distinct resistances. -/
theorem card_attachmentResistances (depth : Nat) :
    (attachmentResistances depth).card = 2 ^ depth := by
  induction depth with
  | zero => simp [attachmentResistances]
  | succ depth ih =>
    have disjoint : Disjoint ((attachmentResistances depth).image (· + 1))
        ((attachmentResistances depth).image (fun r => par r 1)) := by
      rw [Finset.disjoint_left]
      intro r hseries hparallel
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hseries
      obtain ⟨b, hb, equality⟩ := Finset.mem_image.mp hparallel
      have hapos := attachmentResistances_pos ha
      have bound := parallelUnit_lt_one b (attachmentResistances_pos hb)
      linarith
    have cardParallel : ((attachmentResistances depth).image (fun r => par r 1)).card =
        (attachmentResistances depth).card :=
      Finset.card_image_of_injOn fun _ ha _ hb =>
        parallelUnit_injOn (attachmentResistances_pos ha) (attachmentResistances_pos hb)
    rw [attachmentResistances, Finset.card_union_of_disjoint disjoint, card_seriesImage,
      cardParallel, ih, pow_succ, Nat.mul_two]

private theorem filter_attachmentResistances_succ (depth threshold : Nat) :
    ((attachmentResistances (depth + 1)).filter (fun r => (threshold : Rat) + 1 < r)) =
      (((attachmentResistances depth).filter (fun r => (threshold : Rat) < r)).image (· + 1)) := by
  ext r
  simp only [attachmentResistances, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), bound⟩
    · exact ⟨u, ⟨hu, by linarith⟩, rfl⟩
    · have hlt := parallelUnit_lt_one u (attachmentResistances_pos hu)
      have hnonnegative : 0 ≤ (threshold : Rat) := by positivity
      linarith
  · rintro ⟨u, ⟨hu, bound⟩, rfl⟩
    exact ⟨Or.inl ⟨u, hu, rfl⟩, by linarith⟩

/-- The exact upper-tail count at every integer threshold up to the attachment depth. -/
theorem card_attachmentResistances_gt (depth threshold : Nat) (h : threshold ≤ depth) :
    ((attachmentResistances depth).filter (fun r => (threshold : Rat) < r)).card =
      2 ^ (depth - threshold) := by
  induction threshold generalizing depth with
  | zero =>
    simp only [Nat.cast_zero, Nat.sub_zero]
    rw [Finset.filter_eq_self.mpr fun _ hr => attachmentResistances_pos hr]
    exact card_attachmentResistances depth
  | succ threshold ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      simp only [Nat.cast_succ, Nat.succ_sub_succ_eq_sub]
      rw [filter_attachmentResistances_succ, card_seriesImage]
      exact ih depth (Nat.le_of_succ_le_succ h)

end

end LeanPool.SeriesParallelCompanion
