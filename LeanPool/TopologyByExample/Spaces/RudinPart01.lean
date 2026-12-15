/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Bases
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Separation.CompletelyRegular
public import LeanPool.TopologyByExample.Theorems.OrdinalEndpoints
public import LeanPool.TopologyByExample.Theorems.PSpaces

/-!
# Rudin's Dowker and related spaces (part 1)

Consolidated module combining the following components:
- `RudinDowker`: The coordinate system and topology of Rudin's Dowker space
- `RudinTopology`: Elementary topology of Rudin's Dowker space
- `RudinCardinalEncoding`: Encoding countably many ambient points in Rudin's space
- `RudinCardinality`: The exact cardinality of Rudin's Dowker space
- `RudinCardinalCases`: Explicit cardinal comparison hypotheses for Rudin's space
- `RudinClosedSequence`: Rudin's decreasing closed sets
- `RudinRealcompactification`: The unrestricted space in Rudin's Section IV
- `RudinRealcompactTopology`: Clopen boxes and the P-space topology on the unrestricted carrier
- `RudinStrata`: Finite strata and coordinate bounds in Rudin's space
- `RudinOrdinalIndex`: Regular ordinal indices for Rudin's transfinite arguments
- `RudinCofinalityTools`: Finite cofinality classes and cofinal coordinate sequences
- `RudinConeChain`: Strict tail chains in Rudin's strata
- `RudinChainLimit`: Limits of strict tail chains

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## The coordinate system and topology of Rudin's Dowker space -/

noncomputable section
open Set Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The closed ordinal interval through the `(n + 1)`st initial ordinal, in `Type`. -/
abbrev Coordinate (n : ℕ) : Type := (Order.succ (Ordinal.omega (n + 1))).ToType

/-- Coordinate functions with their ordinal bounds built into their types. -/
abbrev Ambient : Type := ∀ n : ℕ, Coordinate n

/-- The ordinal represented by a coordinate. -/
def ordinal {n : ℕ} (a : Coordinate n) : Ordinal.{0} := a.toOrd

/-- A coordinate is at most its prescribed initial ordinal. -/
theorem ordinal_le {n : ℕ} (a : Coordinate n) : ordinal a ≤ Ordinal.omega (n + 1) :=
  Order.lt_succ_iff.mp a.toOrd.property

/-- Make a coordinate from an ordinal satisfying its prescribed bound. -/
def coordinate (n : ℕ) (a : Ordinal.{0}) (ha : a ≤ Ordinal.omega (n + 1)) : Coordinate n :=
  Ordinal.ToType.mk ⟨a, Order.lt_succ_iff.mpr ha⟩

@[simp]
theorem ordinal_coordinate (n : ℕ) (a : Ordinal.{0}) (ha : a ≤ Ordinal.omega (n + 1)) :
    ordinal (coordinate n a ha) = a := by
  simp [ordinal, coordinate, Ordinal.ToType.toOrd]

/-- The ordinal representation preserves and reflects strict order. -/
theorem ordinal_lt_ordinal {n : ℕ} {a b : Coordinate n} : ordinal a < ordinal b ↔ a < b :=
  Ordinal.ToType.mk.symm.lt_iff_lt

/-- The ordinal representation preserves and reflects order. -/
theorem ordinal_le_ordinal {n : ℕ} {a b : Coordinate n} : ordinal a ≤ ordinal b ↔ a ≤ b :=
  Ordinal.ToType.mk.symm.le_iff_le

/-- The bottom ambient function. -/
def zero : Ambient := fun n ↦ coordinate n 0 (by exact bot_le)

/-- The top ambient function; it is not a point of Rudin's space. -/
def top : Ambient := fun n ↦ coordinate n (Ordinal.omega (n + 1)) le_rfl

/-- Rudin's original Dowker space, with a finite uniform bound on each point's
coordinate cofinalities. -/
@[ext] structure Space where
  /-- The bounded coordinate function. -/
  coord : Ambient
  /-- All coordinate cofinalities are uncountable and below a single finite aleph. -/
  cofinalities : ∃ i : ℕ, ∀ n : ℕ,
    ℵ₀ < (ordinal (coord n)).cof ∧ (ordinal (coord n)).cof < Cardinal.aleph i

/-- Every coordinate of a point has uncountable cofinality. -/
theorem uncountable_cofinality (x : Space) (n : ℕ) : ℵ₀ < (ordinal (x.coord n)).cof :=
  (x.cofinalities.choose_spec n).1

/-- Every coordinate of a point is strictly positive. -/
theorem zero_lt_coord (x : Space) (n : ℕ) : zero n < x.coord n := by
  rw [← ordinal_lt_ordinal, zero, ordinal_coordinate]
  apply pos_iff_ne_zero.2
  intro h
  have hc := uncountable_cofinality x n
  simp [h] at hc

/-- The basic half-open box with coordinatewise lower and upper bounds. -/
def box (lower upper : Ambient) : Set Space :=
  {x | ∀ n, lower n < x.coord n ∧ x.coord n ≤ upper n}

/-- The family of Rudin's basic half-open boxes. -/
def boxes : Set (Set Space) := {U | ∃ lower upper, U = box lower upper}

instance : TopologicalSpace Space := generateFrom boxes

/-- Basic half-open boxes are open in Rudin's topology. -/
theorem isOpen_box (lower upper : Ambient) : IsOpen (box lower upper) :=
  isOpen_generateFrom_of_mem ⟨lower, upper, rfl⟩

/-- A point lies in the box bounded below by zero and above by itself. -/
theorem mem_box_zero_self (x : Space) : x ∈ box zero x.coord :=
  fun n ↦ ⟨zero_lt_coord x n, le_rfl⟩

/-- The full space is one of the basic boxes. -/
theorem univ_mem_boxes : univ ∈ boxes := by
  refine ⟨zero, top, ?_⟩
  ext x
  simp only [mem_univ, true_iff, box, mem_ofPred_eq]
  intro n
  refine ⟨zero_lt_coord x n, ?_⟩
  rw [← ordinal_le_ordinal, top, ordinal_coordinate]
  exact ordinal_le _

/-- Intersections of basic boxes are again basic boxes. -/
theorem inter_mem_boxes {U V : Set Space} (hU : U ∈ boxes) (hV : V ∈ boxes) :
    U ∩ V ∈ boxes := by
  obtain ⟨l, u, rfl⟩ := hU
  obtain ⟨l', u', rfl⟩ := hV
  refine ⟨fun n ↦ max (l n) (l' n), fun n ↦ min (u n) (u' n), ?_⟩
  ext x
  simp only [box, mem_inter_iff, mem_ofPred_eq, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨h, h'⟩ n
    exact ⟨⟨(h n).1, (h' n).1⟩, (h n).2, (h' n).2⟩
  · intro h
    exact ⟨fun n ↦ ⟨(h n).1.1, (h n).2.1⟩, fun n ↦ ⟨(h n).1.2, (h n).2.2⟩⟩

/-- Rudin's half-open boxes form a topological basis. -/
theorem basis : IsTopologicalBasis boxes := by
  simpa only [insert_eq_of_mem univ_mem_boxes] using
    isTopologicalBasis_of_subbasis_of_inter (r := boxes) rfl
      (fun _ hU _ hV ↦ inter_mem_boxes hU hV)

/-- Every open neighbourhood contains a basic box with the point as its upper bound. -/
theorem exists_box_self_subset {x : Space} {U : Set Space} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ lower : Ambient, x ∈ box lower x.coord ∧ box lower x.coord ⊆ U := by
  obtain ⟨V, ⟨l, u, rfl⟩, hxV, hVU⟩ := basis.exists_subset_of_mem_open hx hU
  refine ⟨l, fun n ↦ ⟨(hxV n).1, le_rfl⟩, ?_⟩
  intro y hy
  exact hVU (fun n ↦ ⟨(hy n).1, (hy n).2.trans (hxV n).2⟩)

end TopologyByExample.RudinDowker
end

/-! ## Elementary topology of Rudin's Dowker space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Distinct coordinates represent distinct ordinals. -/
theorem ordinal_injective {n : ℕ} : Function.Injective (@ordinal n) := by
  intro a b h
  apply le_antisymm
  · exact ordinal_le_ordinal.1 h.le
  · exact ordinal_le_ordinal.1 h.ge

/-- The constant function with value `ω₁` belongs to Rudin's space. -/
def constantOmegaOne : Space where
  coord n := coordinate n ω₁ (Ordinal.omega_le_omega.2 (by norm_cast; omega))
  cofinalities := by
    refine ⟨2, fun n ↦ ?_⟩
    simp only [ordinal_coordinate, Cardinal.cof_omega_one]
    exact ⟨Cardinal.aleph0_lt_aleph_one, Cardinal.aleph.strictMono (by norm_num)⟩

instance : Nonempty Space := ⟨constantOmegaOne⟩

/-- Every basic half-open box is closed. -/
theorem isClosed_box (lower upper : Ambient) : IsClosed (box lower upper) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ (∀ n, lower n < x.coord n ∧ x.coord n ≤ upper n) at hx
  obtain ⟨n, hn⟩ := not_forall.1 hx
  by_cases hlo : lower n < x.coord n
  · have hhi : upper n < x.coord n := lt_of_not_ge (fun h ↦ hn ⟨hlo, h⟩)
    let l : Ambient := Function.update zero n (upper n)
    have hxl : x ∈ box l x.coord := by
      intro k
      by_cases hk : k = n
      · subst k
        simpa [l] using And.intro hhi (le_refl (x.coord n))
      · simpa [l, hk] using And.intro (zero_lt_coord x k) (le_refl (x.coord k))
    apply mem_of_superset ((isOpen_box l x.coord).mem_nhds hxl)
    intro y hy hybox
    have hyl : upper n < y.coord n := by simpa [l] using (hy n).1
    exact (not_lt_of_ge (hybox n).2) hyl
  · apply mem_of_superset ((isOpen_box zero x.coord).mem_nhds (mem_box_zero_self x))
    intro y hy hybox
    exact hlo ((hybox n).1.trans_le (hy n).2)

/-- Rudin's defining boxes are clopen. -/
theorem isClopen_box (lower upper : Ambient) : IsClopen (box lower upper) :=
  ⟨isClosed_box lower upper, isOpen_box lower upper⟩

instance : ZeroDimensionalSpace Space := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  apply basis.of_isOpen_of_subset
  · exact fun U hU ↦ hU.isOpen
  · rintro U ⟨l, u, rfl⟩
    exact isClopen_box l u

/-- A coordinate inequality yields disjoint clopen neighbourhoods. -/
theorem exists_disjoint_nhds_of_coord_lt {x y : Space} {n : ℕ}
    (h : x.coord n < y.coord n) :
    ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  refine ⟨box zero x.coord, (box zero x.coord)ᶜ, isOpen_box _ _,
    (isClosed_box _ _).isOpen_compl, mem_box_zero_self x, ?_, disjoint_compl_right⟩
  intro hy
  exact (not_lt_of_ge (hy n).2) h

instance : T2Space Space where
  t2 x y hxy := by
    have hc : ∃ n, x.coord n ≠ y.coord n := by
      by_contra! h
      exact hxy (Space.ext (funext h))
    obtain ⟨n, hn⟩ := hc
    rcases lt_or_gt_of_ne hn with h | h
    · exact exists_disjoint_nhds_of_coord_lt h
    · obtain ⟨U, V, hUo, hVo, hyU, hxV, hUV⟩ := exists_disjoint_nhds_of_coord_lt h
      exact ⟨V, U, hVo, hUo, hxV, hyU, hUV.symm⟩

/-- Countably many strict coordinate lower bounds have a common strict upper bound
below a point of Rudin's space. -/
theorem exists_upper_bound_below (x : Space) (lower : ℕ → Ambient)
    (h : ∀ i n, lower i n < x.coord n) :
    ∃ l : Ambient, (∀ n, l n < x.coord n) ∧ ∀ i n, lower i n ≤ l n := by
  let s : ℕ → Ordinal := fun n ↦ ⨆ i, ordinal (lower i n)
  have hs : ∀ n, s n < ordinal (x.coord n) := by
    intro n
    exact Ordinal.iSup_lt_of_lt_cof (by simpa using uncountable_cofinality x n)
      (fun i ↦ ordinal_lt_ordinal.2 (h i n))
  let l : Ambient := fun n ↦ coordinate n (s n) ((hs n).le.trans (ordinal_le _))
  refine ⟨l, ?_, ?_⟩
  · intro n
    exact ordinal_lt_ordinal.1 (by simpa [l] using hs n)
  · intro i n
    apply ordinal_le_ordinal.1
    simpa only [l, ordinal_coordinate] using Ordinal.le_iSup (fun i ↦ ordinal (lower i n)) i

/-- Rudin's space is a P-space. -/
instance : PSpace Space where
  isOpen_of_isGδ S hS := by
    classical
    obtain ⟨U, hUo, rfl⟩ := hS.eq_iInter_nat
    rw [isOpen_iff_mem_nhds]
    intro x hx
    choose lower hxlower hsubset using fun i ↦
      exists_box_self_subset (hUo i) (mem_iInter.1 hx i)
    obtain ⟨l, hl, hll⟩ := exists_upper_bound_below x lower (fun i n ↦ (hxlower i n).1)
    apply mem_of_superset ((isOpen_box l x.coord).mem_nhds (fun n ↦ ⟨hl n, le_rfl⟩))
    intro y hy
    exact mem_iInter.2 fun i ↦ hsubset i (fun n ↦ ⟨(hll i n).trans_lt (hy n).1, (hy n).2⟩)

end TopologyByExample.RudinDowker
end

/-! ## Encoding countably many ambient points in Rudin's space -/

noncomputable section
open Set
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- An injective ordinal encoding with fixed uncountable cofinality. -/
def inflate (a : Ordinal.{0}) : Ordinal.{0} := ω₁ * (a + 1)

/-- The encoding is strictly increasing. -/
theorem inflate_strictMono : StrictMono inflate := by
  intro a b hab
  apply mul_lt_mul_of_pos_left _ (Ordinal.omega_pos 1)
  simpa only [Order.succ_eq_add_one] using (Order.succ_lt_succ hab)

/-- Every encoded ordinal has cofinality `ℵ₁`. -/
theorem cof_inflate (a : Ordinal.{0}) : (inflate a).cof = ℵ₁ := by
  rw [inflate, mul_add, mul_one, Ordinal.cof_add _ (Ordinal.omega_pos _).ne',
    Cardinal.cof_omega_one]

/-- Moving one coordinate upward leaves enough room for the ordinal encoding. -/
theorem inflate_lt_next {m k : ℕ} (hmk : m ≤ k) (a : Coordinate m) :
    inflate (ordinal a) < Ordinal.omega (k + 2) := by
  apply Ordinal.isPrincipal_mul_omega
  · exact Ordinal.omega_strictMono (by norm_cast; omega)
  · apply (Cardinal.isSuccLimit_omega (k + 2)).add_one_lt
    exact (ordinal_le a).trans_lt (Ordinal.omega_strictMono (by norm_cast; omega))

/-- Encode a countable array of bounded coordinates as one point of the space. -/
def encodeAmbientSequence (x : ℕ → Ambient) : Space where
  coord
    | 0 => coordinate 0 ω₁ (by simp)
    | k + 1 => coordinate (k + 1)
        (inflate (ordinal (x (Nat.unpair k).1 (Nat.unpair k).2)))
        (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          (inflate_lt_next (Nat.unpair_right_le k)
            (x (Nat.unpair k).1 (Nat.unpair k).2)).le)
  cofinalities := by
    refine ⟨2, fun n ↦ ?_⟩
    cases n <;> simp only [ordinal_coordinate, Cardinal.cof_omega_one, cof_inflate]
    all_goals exact ⟨Cardinal.aleph0_lt_aleph_one,
      Cardinal.aleph.strictMono (by norm_num)⟩

/-- The diagonal encoding loses no coordinate of any input point. -/
theorem encodeAmbientSequence_injective : Function.Injective encodeAmbientSequence := by
  intro x y h
  funext i m
  apply ordinal_injective
  apply inflate_strictMono.injective
  have he := congrArg (fun z : Space ↦ ordinal (z.coord (Nat.pair i m + 1))) h
  simp only [encodeAmbientSequence, ordinal_coordinate] at he
  rw [Nat.unpair_pair] at he
  exact he

/-- The space is large enough to encode a countable sequence of ambient points. -/
theorem cardinal_ambient_sequence_le : Cardinal.mk (ℕ → Ambient) ≤ Cardinal.mk Space :=
  Cardinal.mk_le_of_injective encodeAmbientSequence_injective

end TopologyByExample.RudinDowker
end

/-! ## The exact cardinality of Rudin's Dowker space -/

noncomputable section
open Set
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- A bounded coordinate interval has its corresponding infinite cardinality. -/
theorem cardinal_coordinate (n : ℕ) : Cardinal.mk (Coordinate n) = Cardinal.aleph (n + 1) := by
  simp only [Coordinate, Cardinal.mk_toType, Order.succ_eq_add_one, Ordinal.card_add_one,
    Ordinal.card_omega, Cardinal.add_one_eq (Cardinal.aleph0_le_aleph _)]

/-- Evaluation at any coordinate is surjective on the ambient product. -/
theorem ambient_eval_surjective (n : ℕ) : Function.Surjective (fun x : Ambient ↦ x n) := by
  classical
  intro a
  exact ⟨Function.update zero n a, Function.update_self n a zero⟩

/-- The ambient product dominates every finite aleph. -/
theorem aleph_nat_le_cardinal_ambient (n : ℕ) : Cardinal.aleph n ≤ Cardinal.mk Ambient := by
  calc
    Cardinal.aleph n ≤ Cardinal.aleph (n + 1) := Cardinal.aleph.monotone le_self_add
    _ = Cardinal.mk (Coordinate n) := (cardinal_coordinate n).symm
    _ ≤ Cardinal.mk Ambient := Cardinal.mk_le_of_surjective (ambient_eval_surjective n)

/-- The ambient product has cardinality at least `ℵ_ω`. -/
theorem aleph_omega_le_cardinal_ambient : Cardinal.aleph.{0} ω ≤ Cardinal.mk Ambient := by
  rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
  apply ciSup_le'
  intro a
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 a.property
  simpa only [hn] using aleph_nat_le_cardinal_ambient n

/-- The ambient product is bounded by the countable power of `ℵ_ω`. -/
theorem cardinal_ambient_le : Cardinal.mk Ambient ≤ Cardinal.aleph.{0} ω ^ ℵ₀ := by
  rw [Cardinal.mk_pi]
  calc
    Cardinal.prod (fun n : ℕ ↦ Cardinal.mk (Coordinate n)) ≤
        Cardinal.prod (fun _ : ℕ ↦ Cardinal.aleph.{0} ω) := by
      apply Cardinal.prod_le_prod
      intro n
      rw [cardinal_coordinate]
      exact Cardinal.aleph.monotone (by
        simpa only [Nat.cast_add, Nat.cast_one] using (Ordinal.natCast_lt_omega0 (n + 1)).le)
    _ = Cardinal.aleph.{0} ω ^ ℵ₀ := by simp [Cardinal.prod_const]

/-- Rudin's exact source carrier has cardinality `ℵ_ω ^ ℵ₀`. -/
theorem cardinality : Cardinal.mk Space = Cardinal.aleph.{0} ω ^ ℵ₀ := by
  apply le_antisymm
  · exact (Cardinal.mk_le_of_injective (fun x y h ↦ Space.ext h)).trans cardinal_ambient_le
  · calc
      Cardinal.aleph.{0} ω ^ ℵ₀ ≤ Cardinal.mk Ambient ^ ℵ₀ :=
        Cardinal.power_le_power_right aleph_omega_le_cardinal_ambient
      _ = Cardinal.mk (ℕ → Ambient) := by simp
      _ ≤ Cardinal.mk Space := cardinal_ambient_sequence_le

/-- The space has at least continuum many points. -/
theorem continuum_le_cardinal : Cardinal.continuum.{0} ≤ Cardinal.mk Space := by
  rw [cardinality, Cardinal.continuum]
  exact Cardinal.power_le_power_right
    ((Cardinal.natCast_le_aleph0 (n := 2)).trans (Cardinal.aleph0_le_aleph _))

/-- The space also has at least `ℵ_ω` points. -/
theorem aleph_omega_le_cardinal : Cardinal.aleph.{0} ω ≤ Cardinal.mk Space := by
  rw [cardinality]
  exact Cardinal.self_le_power _ Cardinal.one_le_aleph0

/-- Comparison with a cardinal fixed by countable powers reduces to `ℵ_ω`. -/
theorem cardinal_le_iff {c : Cardinal.{0}} (hc : c ^ ℵ₀ = c) :
    Cardinal.mk Space ≤ c ↔ Cardinal.aleph.{0} ω ≤ c := by
  constructor
  · exact aleph_omega_le_cardinal.trans
  · intro h
    rw [cardinality]
    exact (Cardinal.power_le_power_right h).trans_eq hc

/-- Rudin's space has cardinality continuum exactly when `ℵ_ω ≤ 𝔠`. -/
theorem cardinal_eq_continuum_iff :
    Cardinal.mk Space = Cardinal.continuum.{0} ↔ Cardinal.aleph.{0} ω ≤ Cardinal.continuum.{0} := by
  rw [le_antisymm_iff, and_iff_left continuum_le_cardinal]
  apply cardinal_le_iff
  rw [Cardinal.continuum, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-- The power-set comparison is likewise equivalent to an explicit inequality. -/
theorem cardinal_le_two_power_continuum_iff :
    Cardinal.mk Space ≤ 2 ^ Cardinal.continuum.{0} ↔
      Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum.{0} := by
  apply cardinal_le_iff
  rw [← Cardinal.power_mul,
    Cardinal.mul_eq_left Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
      Cardinal.aleph0_ne_zero]

end TopologyByExample.RudinDowker
end

/-! ## Explicit cardinal comparison hypotheses for Rudin's space -/

section
open scoped Cardinal Ordinal

namespace TopologyByExample

/-- A lower bound by the continuum also gives a lower bound by its power set. -/
theorem alephOmega_le_power_continuum_of_le_continuum
    (h : Cardinal.aleph.{0} ω ≤ Cardinal.continuum) :
    Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum :=
  h.trans (Cardinal.cantor _).le

namespace RudinDowker

/-- Under the large-continuum comparison Rudin's space has cardinality continuum. -/
theorem cardinalityContinuum_of_alephOmega_le
    (h : Cardinal.aleph.{0} ω ≤ Cardinal.continuum) : Cardinal.mk Space = Cardinal.continuum :=
  cardinal_eq_continuum_iff.2 h

/-- Failure of that comparison rules out cardinality continuum. -/
theorem not_cardinalityContinuum_of_not_alephOmega_le
    (h : ¬Cardinal.aleph.{0} ω ≤ Cardinal.continuum) : ¬Cardinal.mk Space = Cardinal.continuum :=
  fun he ↦ h (cardinal_eq_continuum_iff.1 he)

/-- The power-set comparison supplies the corresponding upper bound. -/
theorem cardinalityAtMostPowerContinuum_of_alephOmega_le
    (h : Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum) :
    Cardinal.mk Space ≤ 2 ^ Cardinal.continuum :=
  cardinal_le_two_power_continuum_iff.2 h

/-- Failure of the power-set comparison rules out that upper bound. -/
theorem not_cardinalityAtMostPowerContinuum_of_not_alephOmega_le
    (h : ¬Cardinal.aleph.{0} ω ≤ 2 ^ Cardinal.continuum) :
    ¬Cardinal.mk Space ≤ 2 ^ Cardinal.continuum :=
  fun he ↦ h (cardinal_le_two_power_continuum_iff.1 he)

end RudinDowker
end TopologyByExample
end

/-! ## Rudin's decreasing closed sets -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The cofinality of a coordinate is at most the corresponding finite aleph. -/
theorem cof_coordinate_le {n : ℕ} (a : Coordinate n) :
    (ordinal a).cof ≤ Cardinal.aleph (n + 1) := by
  exact (Ordinal.cof_le_card _).trans (by
    simpa only [Ordinal.card_omega] using Ordinal.card_le_card (ordinal_le a))

/-- Changing one coordinate to another value of uncountable cofinality preserves
membership in Rudin's space. -/
def replaceCoordinate (x : Space) (n : ℕ) (a : Coordinate n)
    (ha : ℵ₀ < (ordinal a).cof) : Space where
  coord := Function.update x.coord n a
  cofinalities := by
    classical
    obtain ⟨i, hi⟩ := x.cofinalities
    refine ⟨max i (n + 2), fun k ↦ ?_⟩
    by_cases hk : k = n
    · subst k
      simp only [Function.update_self]
      refine ⟨ha, (cof_coordinate_le a).trans_lt (Cardinal.aleph.strictMono ?_)⟩
      exact_mod_cast (show n + 1 < max i (n + 2) by omega)
    · simp only [Function.update_of_ne hk]
      refine ⟨(hi k).1, (hi k).2.trans_le (Cardinal.aleph.monotone ?_)⟩
      exact_mod_cast le_max_left i (n + 2)

/-- A top coordinate has the successor aleph as its cofinality. -/
theorem cof_top (n : ℕ) : (ordinal (top n)).cof = Cardinal.aleph (n + 1) := by
  simp only [top, ordinal_coordinate, Cardinal.cof_omega_add_one]

/-- Points whose coordinate at some index at least `n` reaches its upper endpoint. -/
def closedTail (n : ℕ) : Set Space := {x | ∃ k, n ≤ k ∧ x.coord k = top k}

/-- Rudin's closed sets decrease with their index. -/
theorem closedTail_antitone : Antitone closedTail := by
  intro n m hnm x hx
  obtain ⟨k, hmk, hk⟩ := hx
  exact ⟨k, hnm.trans hmk, hk⟩

/-- Rudin's tail sets are closed. -/
theorem isClosed_closedTail (n : ℕ) : IsClosed (closedTail n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  apply mem_of_superset ((isOpen_box zero x.coord).mem_nhds (mem_box_zero_self x))
  intro y hy ⟨k, hk, hyk⟩
  apply hx
  refine ⟨k, hk, ?_⟩
  apply le_antisymm
  · apply ordinal_le_ordinal.1
    simpa only [top, ordinal_coordinate] using ordinal_le (x.coord k)
  · simpa only [hyk] using (hy k).2

/-- The finite uniform cofinality bound prevents a point from lying in every tail set. -/
theorem iInter_closedTail : ⋂ n, closedTail n = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨i, hi⟩ := x.cofinalities
  obtain ⟨k, hik, hk⟩ := mem_iInter.1 hx i
  have hc := (hi k).2
  rw [hk, cof_top] at hc
  have hle : Cardinal.aleph i ≤ Cardinal.aleph (k + 1) :=
    Cardinal.aleph.monotone (by exact_mod_cast Nat.le_add_right_of_le hik)
  exact hc.not_ge hle

/-- Every member of the decreasing closed sequence is nonempty. -/
theorem closedTail_nonempty (n : ℕ) : (closedTail n).Nonempty := by
  have htop : ℵ₀ < (ordinal (top n)).cof := by
    rw [cof_top]
    exact Cardinal.aleph0_lt_aleph.2 (by positivity)
  refine ⟨replaceCoordinate constantOmegaOne n (top n) htop, n, le_rfl, ?_⟩
  simp only [replaceCoordinate, Function.update_self]

end TopologyByExample.RudinDowker
end

/-! ## The unrestricted space in Rudin's Section IV -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- The original bounded coordinate functions with all cofinalities uncountable. -/
@[ext] structure Space where
  /-- The same coordinate function as in Rudin's original construction. -/
  coord : Ambient
  /-- Every coordinate has uncountable cofinality, without a finite uniform bound. -/
  cofinalities : ∀ n : ℕ, ℵ₀ < (ordinal (coord n)).cof

/-- The natural inclusion of the original Dowker space. -/
def inclusion (x : RudinDowker.Space) : Space :=
  ⟨x.coord, RudinDowker.uncountable_cofinality x⟩

/-- The original point is recovered from its coordinates after inclusion. -/
theorem inclusion_injective : Function.Injective inclusion := by
  intro x y h
  exact RudinDowker.Space.ext (congrArg Space.coord h)

instance : Nonempty Space := ⟨inclusion constantOmegaOne⟩

/-- Every coordinate of an unrestricted point is strictly positive. -/
theorem zero_lt_coord (x : Space) (n : ℕ) : zero n < x.coord n := by
  rw [← ordinal_lt_ordinal, zero, ordinal_coordinate]
  apply pos_iff_ne_zero.2
  intro h
  have hc := x.cofinalities n
  simp [h] at hc

/-- A half-open box in the unrestricted space. -/
def box (lower upper : Ambient) : Set Space :=
  {x | ∀ n, lower n < x.coord n ∧ x.coord n ≤ upper n}

/-- The family of all coordinatewise half-open boxes. -/
def boxes : Set (Set Space) := {U | ∃ lower upper, U = box lower upper}

instance : TopologicalSpace Space := generateFrom boxes

/-- Every defining box is open. -/
theorem isOpen_box (lower upper : Ambient) : IsOpen (box lower upper) :=
  isOpen_generateFrom_of_mem ⟨lower, upper, rfl⟩

/-- The zero lower bound and a point itself define a neighbourhood of that point. -/
theorem mem_box_zero_self (x : Space) : x ∈ box zero x.coord :=
  fun n ↦ ⟨zero_lt_coord x n, le_rfl⟩

/-- The full unrestricted space is a defining box. -/
theorem univ_mem_boxes : univ ∈ boxes := by
  refine ⟨zero, top, ?_⟩
  ext x
  simp only [mem_univ, true_iff, box, mem_ofPred_eq]
  intro n
  refine ⟨zero_lt_coord x n, ?_⟩
  rw [← ordinal_le_ordinal, top, ordinal_coordinate]
  exact ordinal_le _

/-- Intersect boxes by taking maxima of lower bounds and minima of upper bounds. -/
theorem inter_mem_boxes {U V : Set Space} (hU : U ∈ boxes) (hV : V ∈ boxes) :
    U ∩ V ∈ boxes := by
  obtain ⟨l, u, rfl⟩ := hU
  obtain ⟨l', u', rfl⟩ := hV
  refine ⟨fun n ↦ max (l n) (l' n), fun n ↦ min (u n) (u' n), ?_⟩
  ext x
  simp only [box, mem_inter_iff, mem_ofPred_eq, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨h, h'⟩ n
    exact ⟨⟨(h n).1, (h' n).1⟩, (h n).2, (h' n).2⟩
  · intro h
    exact ⟨fun n ↦ ⟨(h n).1.1, (h n).2.1⟩, fun n ↦ ⟨(h n).1.2, (h n).2.2⟩⟩

/-- The defining boxes form a topological basis. -/
theorem basis : IsTopologicalBasis boxes := by
  simpa only [insert_eq_of_mem univ_mem_boxes] using
    isTopologicalBasis_of_subbasis_of_inter (r := boxes) rfl
      (fun _ hU _ hV ↦ inter_mem_boxes hU hV)

/-- An open neighbourhood contains a box with the point as upper endpoint. -/
theorem exists_box_self_subset {x : Space} {U : Set Space} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ lower : Ambient, x ∈ box lower x.coord ∧ box lower x.coord ⊆ U := by
  obtain ⟨V, ⟨l, u, rfl⟩, hxV, hVU⟩ := basis.exists_subset_of_mem_open hx hU
  refine ⟨l, fun n ↦ ⟨(hxV n).1, le_rfl⟩, ?_⟩
  intro y hy
  exact hVU (fun n ↦ ⟨(hy n).1, (hy n).2.trans (hxV n).2⟩)

/-- Taking the preimage of a box recovers exactly the original box. -/
theorem preimage_box (lower upper : Ambient) :
    inclusion ⁻¹' box lower upper = RudinDowker.box lower upper := rfl

/-- The topology on the original space is the induced unrestricted topology. -/
theorem isEmbedding_inclusion : IsEmbedding inclusion := by
  refine ⟨⟨?_⟩, inclusion_injective⟩
  change generateFrom RudinDowker.boxes = (generateFrom boxes).induced inclusion
  rw [induced_generateFrom_eq]
  congr 1
  ext U
  constructor
  · rintro ⟨l, u, rfl⟩
    exact ⟨box l u, ⟨l, u, rfl⟩, rfl⟩
  · rintro ⟨V, ⟨l, u, rfl⟩, rfl⟩
    exact ⟨l, u, rfl⟩

/-- Every nonempty self-bounded box contains a point of the original space. -/
theorem exists_original_in_box (x : Space) (lower : Ambient)
    (h : ∀ n, lower n < x.coord n) : ∃ y : RudinDowker.Space, inclusion y ∈ box lower x.coord := by
  let b : ℕ → Ordinal.{0} := fun n ↦ ordinal (lower n) + ω₁
  have hb (n : ℕ) : b n ≤ ordinal (x.coord n) :=
    add_omegaOne_le_of_uncountable_cofinality (ordinal_lt_ordinal.2 (h n)) (x.cofinalities n)
  let y : RudinDowker.Space := {
    coord := fun n ↦ coordinate n (b n) ((hb n).trans (ordinal_le _))
    cofinalities := by
      refine ⟨2, fun n ↦ ?_⟩
      simp only [ordinal_coordinate, b, Ordinal.cof_add _ (Ordinal.omega_pos _).ne',
        Cardinal.cof_omega_one]
      exact ⟨Cardinal.aleph0_lt_aleph_one, Cardinal.aleph.strictMono (by norm_num)⟩ }
  refine ⟨y, fun n ↦ ⟨?_, ?_⟩⟩
  · apply ordinal_lt_ordinal.1
    change ordinal (lower n) < ordinal (coordinate n (b n) ((hb n).trans (ordinal_le _)))
    rw [ordinal_coordinate]
    exact lt_add_of_pos_right _ (Ordinal.omega_pos _)
  · apply ordinal_le_ordinal.1
    change ordinal (coordinate n (b n) ((hb n).trans (ordinal_le _))) ≤ ordinal (x.coord n)
    simpa only [ordinal_coordinate] using hb n

/-- The original Rudin space is dense in the unrestricted space. -/
theorem denseRange_inclusion : DenseRange inclusion := by
  change Dense (range inclusion)
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, hxl, hlU⟩ := exists_box_self_subset hU hx
  obtain ⟨y, hy⟩ := exists_original_in_box x l (fun n ↦ (hxl n).1)
  exact ⟨inclusion y, hlU hy, mem_range_self y⟩

/-- The original inclusion is a dense embedding. -/
theorem isDenseEmbedding_inclusion : IsDenseEmbedding inclusion :=
  ⟨⟨isEmbedding_inclusion.isInducing, denseRange_inclusion⟩, inclusion_injective⟩

end TopologyByExample.RudinRealcompactification
end

/-! ## Clopen boxes and the P-space topology on the unrestricted carrier -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal
open TopologyByExample.RudinDowker

namespace TopologyByExample.RudinRealcompactification

/-- Every basic half-open box is closed. -/
theorem isClosed_box (lower upper : Ambient) : IsClosed (box lower upper) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ (∀ n, lower n < x.coord n ∧ x.coord n ≤ upper n) at hx
  obtain ⟨n, hn⟩ := not_forall.1 hx
  by_cases hlo : lower n < x.coord n
  · have hhi : upper n < x.coord n := lt_of_not_ge (fun h ↦ hn ⟨hlo, h⟩)
    let l : Ambient := Function.update zero n (upper n)
    have hxl : x ∈ box l x.coord := by
      intro k
      by_cases hk : k = n
      · subst k
        simpa [l] using And.intro hhi (le_refl (x.coord n))
      · simpa [l, hk] using And.intro (zero_lt_coord x k) (le_refl (x.coord k))
    apply mem_of_superset ((isOpen_box l x.coord).mem_nhds hxl)
    intro y hy hybox
    have hyl : upper n < y.coord n := by simpa [l] using (hy n).1
    exact (not_lt_of_ge (hybox n).2) hyl
  · apply mem_of_superset ((isOpen_box zero x.coord).mem_nhds (mem_box_zero_self x))
    intro y hy hybox
    exact hlo ((hybox n).1.trans_le (hy n).2)

/-- The unrestricted defining boxes are clopen. -/
theorem isClopen_box (lower upper : Ambient) : IsClopen (box lower upper) :=
  ⟨isClosed_box lower upper, isOpen_box lower upper⟩

instance : ZeroDimensionalSpace Space := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  apply basis.of_isOpen_of_subset
  · exact fun U hU ↦ hU.isOpen
  · rintro U ⟨l, u, rfl⟩
    exact isClopen_box l u

/-- A coordinate inequality yields disjoint clopen neighbourhoods. -/
theorem exists_disjoint_nhds_of_coord_lt {x y : Space} {n : ℕ}
    (h : x.coord n < y.coord n) :
    ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  refine ⟨box zero x.coord, (box zero x.coord)ᶜ, isOpen_box _ _,
    (isClosed_box _ _).isOpen_compl, mem_box_zero_self x, ?_, disjoint_compl_right⟩
  intro hy
  exact (not_lt_of_ge (hy n).2) h

instance : T2Space Space where
  t2 x y hxy := by
    have hc : ∃ n, x.coord n ≠ y.coord n := by
      by_contra! h
      exact hxy (Space.ext (funext h))
    obtain ⟨n, hn⟩ := hc
    rcases lt_or_gt_of_ne hn with h | h
    · exact exists_disjoint_nhds_of_coord_lt h
    · obtain ⟨U, V, hUo, hVo, hyU, hxV, hUV⟩ := exists_disjoint_nhds_of_coord_lt h
      exact ⟨V, U, hVo, hUo, hxV, hyU, hUV.symm⟩

/-- Countably many strict coordinate lower bounds have a common strict upper bound
below a point of the unrestricted space. -/
theorem exists_upper_bound_below (x : Space) (lower : ℕ → Ambient)
    (h : ∀ i n, lower i n < x.coord n) :
    ∃ l : Ambient, (∀ n, l n < x.coord n) ∧ ∀ i n, lower i n ≤ l n := by
  let s : ℕ → Ordinal := fun n ↦ ⨆ i, ordinal (lower i n)
  have hs : ∀ n, s n < ordinal (x.coord n) := by
    intro n
    exact Ordinal.iSup_lt_of_lt_cof (by simpa using x.cofinalities n)
      (fun i ↦ ordinal_lt_ordinal.2 (h i n))
  let l : Ambient := fun n ↦ coordinate n (s n) ((hs n).le.trans (ordinal_le _))
  refine ⟨l, ?_, ?_⟩
  · intro n
    exact ordinal_lt_ordinal.1 (by simpa [l] using hs n)
  · intro i n
    apply ordinal_le_ordinal.1
    simpa only [l, ordinal_coordinate] using Ordinal.le_iSup (fun i ↦ ordinal (lower i n)) i

/-- The unrestricted space is a P-space. -/
instance : PSpace Space where
  isOpen_of_isGδ S hS := by
    classical
    obtain ⟨U, hUo, rfl⟩ := hS.eq_iInter_nat
    rw [isOpen_iff_mem_nhds]
    intro x hx
    choose lower hxlower hsubset using fun i ↦
      exists_box_self_subset (hUo i) (mem_iInter.1 hx i)
    obtain ⟨l, hl, hll⟩ := exists_upper_bound_below x lower (fun i n ↦ (hxlower i n).1)
    apply mem_of_superset ((isOpen_box l x.coord).mem_nhds (fun n ↦ ⟨hl n, le_rfl⟩))
    intro y hy
    exact mem_iInter.2 fun i ↦ hsubset i (fun n ↦ ⟨(hll i n).trans_lt (hy n).1, (hy n).2⟩)

/-- Bounding one coordinate defines a clopen subset. -/
theorem isClopen_coordinate_le (k : ℕ) (a : Coordinate k) :
    IsClopen {x : Space | x.coord k ≤ a} := by
  classical
  have he : {x : Space | x.coord k ≤ a} = box zero (Function.update top k a) := by
    ext x
    constructor
    · intro hx j
      change x.coord k ≤ a at hx
      refine ⟨zero_lt_coord x j, ?_⟩
      by_cases hj : j = k
      · subst j
        simpa only [Function.update_self] using hx
      · rw [Function.update_of_ne hj]
        apply ordinal_le_ordinal.1
        simpa only [top, ordinal_coordinate] using ordinal_le (x.coord j)
    · intro hx
      change x.coord k ≤ a
      simpa only [Function.update_self] using (hx k).2
  rw [he]
  exact isClopen_box _ _

end TopologyByExample.RudinRealcompactification
end

/-! ## Finite strata and coordinate bounds in Rudin's space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The first `n` coordinates are at their top endpoints, and all later ones are below them. -/
def stratum (n : ℕ) : Set Space :=
  {x | (∀ k < n, x.coord k = top k) ∧ (∀ k, n ≤ k → x.coord k < top k)}

/-- Coordinatewise strict inequality on a tail. -/
def TailLT (n : ℕ) (x y : Ambient) : Prop := ∀ k, n ≤ k → x k < y k

/-- A small enough family of ordinal bounds on a tail admits a simultaneous
strict upper bound in the corresponding stratum. -/
theorem exists_stratum_above {n : ℕ} (hn : 1 ≤ n) {ι : Type}
    (hι : Cardinal.mk ι < Cardinal.aleph (n + 1))
    (a : ι → ℕ → Ordinal.{0})
    (ha : ∀ i k, n ≤ k → a i k < Ordinal.omega (k + 1)) :
    ∃ x ∈ stratum n, ∀ i k, n ≤ k → a i k < ordinal (x.coord k) := by
  classical
  let b : ℕ → Ordinal := fun k ↦ (⨆ i, a i k) + ω₁
  have hb : ∀ k, n ≤ k → b k < Ordinal.omega (k + 1) := by
    intro k hk
    apply Ordinal.isPrincipal_add_omega
    · apply Ordinal.iSup_lt_of_lt_cof
      · rw [Cardinal.cof_omega_add_one]
        exact hι.trans_le (Cardinal.aleph.monotone (by exact_mod_cast Nat.add_le_add_right hk 1))
      · exact fun i ↦ ha i k hk
    · apply Ordinal.omega_strictMono
      exact_mod_cast (show 1 < k + 1 by omega)
  let f : Ambient := fun k ↦ if hk : k < n then top k
    else coordinate k (b k) ((hb k (Nat.le_of_not_gt hk)).le)
  have hfearly : ∀ k, k < n → f k = top k := by
    intro k hk
    simp only [f, dite_eq_left hk]
  have hflate : ∀ k, n ≤ k → ordinal (f k) = b k := by
    intro k hk
    simp only [f, dite_eq_right (Nat.not_lt.2 hk), ordinal_coordinate]
  have hfc : ∀ k, n ≤ k → (ordinal (f k)).cof = Cardinal.aleph 1 := by
    intro k hk
    rw [hflate k hk]
    dsimp only [b]
    rw [Ordinal.cof_add _ (Ordinal.omega_pos _).ne', Cardinal.cof_omega_one]
  have hpoint : ∃ i : ℕ, ∀ k, ℵ₀ < (ordinal (f k)).cof ∧
      (ordinal (f k)).cof < Cardinal.aleph i := by
    refine ⟨n + 2, fun k ↦ ?_⟩
    by_cases hk : k < n
    · rw [hfearly k hk, cof_top]
      exact ⟨Cardinal.aleph0_lt_aleph.2 (by positivity),
        Cardinal.aleph.strictMono (by exact_mod_cast (show k + 1 < n + 2 by omega))⟩
    · rw [hfc k (Nat.le_of_not_gt hk)]
      exact ⟨Cardinal.aleph0_lt_aleph_one,
        Cardinal.aleph.strictMono (by exact_mod_cast (show 1 < n + 2 by omega))⟩
  refine ⟨⟨f, hpoint⟩, ⟨hfearly, ?_⟩, ?_⟩
  · intro k hk
    apply ordinal_lt_ordinal.1
    simpa only [hflate k hk, top, ordinal_coordinate] using hb k hk
  · intro i k hk
    change a i k < ordinal (f k)
    rw [hflate k hk]
    exact (Ordinal.le_iSup (fun i ↦ a i k) i).trans_lt
      (lt_add_of_pos_right _ (Ordinal.omega_pos _))

/-- Every positive-index stratum is nonempty. -/
theorem stratum_nonempty {n : ℕ} (hn : 1 ≤ n) : (stratum n).Nonempty := by
  obtain ⟨x, hx, -⟩ := exists_stratum_above hn
    (ι := PEmpty) (by simpa using Cardinal.aleph_pos (n + 1))
    (fun i ↦ PEmpty.elim i) (fun i ↦ PEmpty.elim i)
  exact ⟨x, hx⟩

/-- The next stratum is contained in the preceding closed tail. -/
theorem stratum_succ_subset_closedTail (n : ℕ) : stratum (n + 1) ⊆ closedTail n := by
  intro x hx
  exact ⟨n, le_rfl, hx.1 n (Nat.lt_succ_self n)⟩

end TopologyByExample.RudinDowker
end

/-! ## Regular ordinal indices for Rudin's transfinite arguments -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- A small type of order type `ω_(n+1)`. -/
abbrev Index (n : ℕ) : Type := (Ordinal.omega (n + 1)).ToType

instance (n : ℕ) : Nonempty (Index n) :=
  Ordinal.nonempty_toType_iff.2 (Ordinal.omega_pos _).ne'

instance (n : ℕ) : NoMaxOrder (Index n) := by
  apply Ordinal.isSuccPrelimit_type_lt_iff.1
  simpa only [Ordinal.type_toType] using (Cardinal.isSuccLimit_omega (n + 1)).isSuccPrelimit

/-- The index type has its expected cardinality. -/
theorem cardinal_index (n : ℕ) : Cardinal.mk (Index n) = Cardinal.aleph (n + 1) := by
  simp only [Index, Cardinal.mk_toType, Ordinal.card_omega]

/-- Every proper initial segment of the index type has smaller cardinality. -/
theorem cardinal_initial_lt {n : ℕ} (a : Index n) :
    Cardinal.mk (Iio a) < Cardinal.aleph (n + 1) := by
  rw [← cardinal_index]
  exact Cardinal.mk_Iio_lt a (by simp only [Index, Cardinal.mk_toType,
    Ordinal.card_omega, Cardinal.ord_aleph, Ordinal.type_toType])

instance (a : Index 0) : Countable (Iio a) := by
  apply Cardinal.mk_le_aleph0_iff.1
  apply Cardinal.lt_aleph_one_iff.1
  simpa using cardinal_initial_lt a

/-- The index type is regular. -/
theorem cof_index (n : ℕ) : Order.cof (Index n) = Cardinal.aleph (n + 1) := by
  simp only [Index, Ordinal.cof_toType, Cardinal.cof_omega_add_one]

/-- A strictly increasing ordinal sequence of this length has the same cofinality. -/
theorem cof_iSup_index {n : ℕ} {f : Index n → Ordinal.{0}} (hf : StrictMono f) :
    (⨆ i, f i).cof = Cardinal.aleph (n + 1) := by
  rw [Ordinal.cof_iSup hf, cof_index]

/-- Fewer than `ℵ_(n+1)` chosen indices have a common strict upper bound. -/
theorem exists_index_above {n : ℕ} {ι : Type}
    (hι : Cardinal.mk ι < Cardinal.aleph (n + 1)) (f : ι → Index n) :
    ∃ a : Index n, ∀ i, f i < a := by
  let b : Ordinal := ⨆ i, ((f i).toOrd : Ordinal) + 1
  have hb : b < Ordinal.omega (n + 1) :=
    Ordinal.iSup_add_one_lt_of_lt_cof (by simpa only [Cardinal.cof_omega_add_one] using hι)
      (fun i ↦ (f i).toOrd.property)
  refine ⟨Ordinal.ToType.mk ⟨b, hb⟩, fun i ↦ ?_⟩
  have hi : (f i).toOrd < (⟨b, hb⟩ : Iio (Ordinal.omega (n + 1))) := by
    change ((f i).toOrd : Ordinal) < b
    exact (lt_add_one ((f i).toOrd : Ordinal)).trans_le
      (Ordinal.le_iSup (fun i ↦ ((f i).toOrd : Ordinal) + 1) i)
  simpa only [Ordinal.ToType.toOrd, OrderIso.apply_symm_apply] using
    (Ordinal.ToType.mk (o := Ordinal.omega (n + 1))).strictMono hi

end TopologyByExample.RudinDowker
end

/-! ## Finite cofinality classes and cofinal coordinate sequences -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Cardinals above `ℵ₀` and at most a finite successor aleph have a finite aleph index. -/
theorem exists_finite_aleph_index {c : Cardinal.{0}} (hc : ℵ₀ < c) (n : ℕ)
    (hn : c ≤ Cardinal.aleph (n + 1)) :
    ∃ i : ℕ, i ≤ n ∧ c = Cardinal.aleph (i + 1) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, hn.antisymm ?_⟩
    simpa using Cardinal.aleph_one_le_iff.2 hc
  | succ n ih =>
    rcases lt_or_eq_of_le hn with hlt | heq
    · have hle : c ≤ Cardinal.aleph (n + 1) := by
        apply Order.lt_succ_iff.1
        simpa only [Cardinal.succ_aleph, Nat.cast_add, Nat.cast_one, add_assoc] using hlt
      obtain ⟨i, hi, hci⟩ := ih hle
      exact ⟨i, Nat.le_succ_of_le hi, hci⟩
    · exact ⟨n + 1, le_rfl, heq⟩

/-- An ordinal with the prescribed cofinality has a small strictly increasing
cofinal sequence, in the strict form used for neighbourhood bounds. -/
theorem exists_cofinal_index_map {n : ℕ} {a : Ordinal.{0}}
    (ha : a.cof = Cardinal.aleph (n + 1)) :
    ∃ f : Index n → Ordinal.{0}, StrictMono f ∧ (∀ i, f i < a) ∧
      ∀ b < a, ∃ i, b < f i := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := a)
    (a := Ordinal.omega (n + 1)) (by rw [ha, Cardinal.ord_aleph])
  let g : Index n → Ordinal := fun i ↦ (f i.toOrd).val
  refine ⟨g, ?_, fun i ↦ (f i.toOrd).property, ?_⟩
  · intro i j hij
    exact hf.strictMono (Ordinal.ToType.mk.symm.strictMono hij)
  · intro b hb
    have hlim : Order.IsSuccLimit a := Ordinal.one_lt_cof_iff.1 (by
      rw [ha]
      exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _))
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨b + 1, hlim.add_one_lt hb⟩
    refine ⟨Ordinal.ToType.mk i, ?_⟩
    have hlt : b < (f i).val := (lt_add_one b).trans_le hi
    simpa only [g, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hlt

end TopologyByExample.RudinDowker
end

/-! ## Strict tail chains in Rudin's strata -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Tail strict inequality is transitive. -/
theorem TailLT.trans {n : ℕ} {a b c : Ambient} (h : TailLT n a b) (h' : TailLT n b c) :
    TailLT n a c := fun k hk ↦ (h k hk).trans (h' k hk)

/-- A set meeting every strict tail cone contains a chain of the regular length
associated with that stratum, above a prescribed lower bound. -/
theorem exists_strict_tail_chain {n : ℕ} (hn : 1 ≤ n) {S : Set Space}
    (hS : S ⊆ stratum n)
    (hcofinal : ∀ g ∈ stratum n, ∃ x ∈ S, TailLT n g.coord x.coord)
    (lower : Ambient) (hlower : ∀ k, n ≤ k → lower k < top k) :
    ∃ c : Index n → S,
      (∀ a, TailLT n lower (c a).val.coord) ∧
      (∀ a b, a < b → TailLT n (c a).val.coord (c b).val.coord) := by
  classical
  have stage (a : Index n) (prev : ∀ b, b < a → S) :
      ∃ x : S, TailLT n lower x.val.coord ∧
        ∀ b (hb : b < a), TailLT n (prev b hb).val.coord x.val.coord := by
    let bounds : Option (Iio a) → ℕ → Ordinal := fun i k ↦
      match i with
      | none => ordinal (lower k)
      | some b => ordinal ((prev b.val b.property).val.coord k)
    have hsize : Cardinal.mk (Option (Iio a)) < Cardinal.aleph (n + 1) := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_one_lt_of_lt (Cardinal.aleph0_le_aleph _) (cardinal_initial_lt a)
    have hbounds : ∀ i k, n ≤ k → bounds i k < Ordinal.omega (k + 1) := by
      intro i k hk
      cases i with
      | none => simpa only [bounds, top, ordinal_coordinate] using
          ordinal_lt_ordinal.2 (hlower k hk)
      | some b => simpa only [bounds, top, ordinal_coordinate] using
          ordinal_lt_ordinal.2 ((hS (prev b.val b.property).property).2 k hk)
    obtain ⟨g, hg, hgb⟩ := exists_stratum_above hn hsize bounds hbounds
    obtain ⟨x, hx, hgx⟩ := hcofinal g hg
    refine ⟨⟨x, hx⟩, ?_, ?_⟩
    · intro k hk
      exact (ordinal_lt_ordinal.1 (hgb none k hk)).trans (hgx k hk)
    · intro b hb k hk
      exact (ordinal_lt_ordinal.1 (hgb (some ⟨b, hb⟩) k hk)).trans (hgx k hk)
  let c : Index n → S := wellFounded_lt.fix fun a prev ↦ (stage a prev).choose
  have hc (a : Index n) :
      TailLT n lower (c a).val.coord ∧
        ∀ b, b < a → TailLT n (c b).val.coord (c a).val.coord := by
    have he : c a = (stage a (fun b _ ↦ c b)).choose := by
      dsimp only [c]
      rw [WellFounded.fix_eq]
    rw [he]
    exact (stage a (fun b _ ↦ c b)).choose_spec
  exact ⟨c, fun a ↦ (hc a).1, fun a b hab ↦ (hc b).2 a hab⟩

end TopologyByExample.RudinDowker
end

/-! ## Limits of strict tail chains -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- A strict tail chain of regular length has a supremum in the next stratum,
and that supremum belongs to the closure of the chain. -/
theorem exists_strict_tail_chain_limit {n : ℕ} (c : Index n → Space)
    (hc : ∀ a, c a ∈ stratum n)
    (hstrict : ∀ a b, a < b → TailLT n (c a).coord (c b).coord) :
    ∃ x ∈ stratum (n + 1),
      (∀ k, ordinal (x.coord k) = ⨆ a, ordinal ((c a).coord k)) ∧
      x ∈ closure (range c) := by
  classical
  let s : ℕ → Ordinal.{0} := fun k ↦ ⨆ a, ordinal ((c a).coord k)
  have hsle (k : ℕ) : s k ≤ Ordinal.omega (k + 1) :=
    Ordinal.iSup_le fun a ↦ ordinal_le _
  have hsearly (k : ℕ) (hk : k < n) : s k = Ordinal.omega (k + 1) := by
    simp only [s, fun a ↦ (hc a).1 k hk, top, ordinal_coordinate, ciSup_const]
  have hscof (k : ℕ) (hk : n ≤ k) : (s k).cof = Cardinal.aleph (n + 1) := by
    apply cof_iSup_index
    intro a b hab
    exact ordinal_lt_ordinal.2 (hstrict a b hab k hk)
  have hsindex : s n = Ordinal.omega (n + 1) := by
    apply (hsle n).eq_of_not_lt
    intro hlt
    have hcard : (s n).card < Cardinal.aleph (n + 1) :=
      Cardinal.lt_ord.1 (by simpa only [Cardinal.ord_aleph] using hlt)
    exact hcard.not_ge (by rw [← hscof n le_rfl]; exact Ordinal.cof_le_card _)
  have hslate (k : ℕ) (hk : n + 1 ≤ k) : s k < Ordinal.omega (k + 1) := by
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [cardinal_index, Cardinal.cof_omega_add_one]
      exact Cardinal.aleph.strictMono (by exact_mod_cast (show n + 1 < k + 1 by omega))
    · intro a
      simpa only [top, ordinal_coordinate] using
        ordinal_lt_ordinal.2 ((hc a).2 k (by omega))
  let f : Ambient := fun k ↦ coordinate k (s k) (hsle k)
  have hfc : ∃ i : ℕ, ∀ k, ℵ₀ < (ordinal (f k)).cof ∧
      (ordinal (f k)).cof < Cardinal.aleph i := by
    refine ⟨n + 2, fun k ↦ ?_⟩
    simp only [f, ordinal_coordinate]
    by_cases hk : k < n
    · rw [hsearly k hk, Cardinal.cof_omega_add_one]
      exact ⟨Cardinal.aleph0_lt_aleph.2 (by positivity),
        Cardinal.aleph.strictMono (by exact_mod_cast (show k + 1 < n + 2 by omega))⟩
    · rw [hscof k (Nat.le_of_not_gt hk)]
      exact ⟨Cardinal.aleph0_lt_aleph.2 (by positivity),
        Cardinal.aleph.strictMono (by exact_mod_cast (show n + 1 < n + 2 by omega))⟩
  let x : Space := ⟨f, hfc⟩
  have hxord (k : ℕ) : ordinal (x.coord k) = s k := ordinal_coordinate k (s k) (hsle k)
  refine ⟨x, ⟨?_, ?_⟩, hxord, ?_⟩
  · intro k hk
    apply ordinal_injective
    rw [hxord, top, ordinal_coordinate]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
    · exact hsearly k hkn
    · exact hsindex
  · intro k hk
    apply ordinal_lt_ordinal.1
    simpa only [hxord, top, ordinal_coordinate] using hslate k hk
  · rw [mem_closure_iff]
    intro U hUo hxU
    obtain ⟨l, hxl, hlU⟩ := exists_box_self_subset hUo hxU
    have hl : ∀ k, ∃ a, ordinal (l k) < ordinal ((c a).coord k) := by
      intro k
      apply Ordinal.lt_iSup_iff.1
      change ordinal (l k) < s k
      rw [← hxord k]
      exact ordinal_lt_ordinal.2 (hxl k).1
    choose a ha using hl
    have hcount : Cardinal.mk ℕ < Cardinal.aleph (n + 1) := by
      simp
    obtain ⟨b, hb⟩ := exists_index_above hcount a
    refine ⟨c b, hlU (fun k ↦ ⟨?_, ?_⟩), mem_range_self b⟩
    · by_cases hk : k < n
      · have he : (c (a k)).coord k = (c b).coord k :=
          ((hc (a k)).1 k hk).trans ((hc b).1 k hk).symm
        exact he ▸ ordinal_lt_ordinal.1 (ha k)
      · exact (ordinal_lt_ordinal.1 (ha k)).trans
          (hstrict (a k) b (hb k) k (Nat.le_of_not_gt hk))
    · apply ordinal_le_ordinal.1
      rw [hxord]
      exact Ordinal.le_iSup (fun a ↦ ordinal ((c a).coord k)) b

end TopologyByExample.RudinDowker
end
