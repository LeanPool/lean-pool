/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.RelativePositions
public import LeanPool.TwentySevenLines.Automorphisms

/-!
# The stabiliser of three disjoint trihedral pairs

The `120` Steiner trihedral pairs fall into `40` partitions of the twenty-seven lines into three
trihedral pairs (`card_trihedralTriples`). Here we study the stabiliser of such a partition `T`
in the automorphism group of the intersection graph.

## Main results

* `exists_iso_trihedralTriple`: the automorphisms are transitive on the `40` partitions;
* `card_tripleStabilizer`: the stabiliser of a partition has order `1296 = 51840 / 40`, and
  `exists_mem_tripleStabilizer`: it is transitive on the three trihedral pairs of the partition;
* `eq_one_of_fix_nineDiagonals`: for the partition `{pair₀, pair₁, pair₂}`, an element of the
  stabiliser fixing each of the nine diagonals of the three trihedral pairs is the identity;
* `diagonalAction_injective_range`: the action on the nine diagonals, indexed by `Fin 3 × Fin 3`
  (the first coordinate naming the trihedral pair), is an isomorphism of the stabiliser onto the
  group `wreathProduct` of the permutations of `Fin 3 × Fin 3` preserving the fibres of the first
  projection, the wreath product `𝔖₃ ≀ 𝔖₃` of order `6 · 6³ = 1296`.

## Implementation notes

The order comes from the transitivity on the `40` partitions and the order `51840` of the group.
The faithfulness is a kernel computation: a line is determined by the numbers of lines it meets in
each of the nine diagonals (`diagonalIndex_separates`). An explicit automorphism (`cycleTable`)
permutes `pair₀ → pair₁ → pair₂ → pair₀`.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

open Function

/-! ## Partitions into three trihedral pairs -/

/-- The partition of the lines into the trihedral pairs `pair₀`, `pair₁`, `pair₂`. -/
def baseTrihedralTriple : Finset (Finset (Fin 27)) := {pair₀, pair₁, pair₂}

theorem mem_trihedralTriples {T : Finset (Finset (Fin 27))} :
    T ∈ trihedralTriples ↔ T ⊆ trihedralPairs ∧ T.card = 3 ∧
      ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → Disjoint X Y := by
  rw [trihedralTriples, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

theorem baseTrihedralTriple_mem : baseTrihedralTriple ∈ trihedralTriples := by
  obtain ⟨h12, h01, h02, -, -⟩ := trihedralPair_partition
  have n01 : pair₀ ≠ pair₁ := by decide
  have n02 : pair₀ ≠ pair₂ := by decide
  have n12 : pair₁ ≠ pair₂ := by decide
  refine mem_trihedralTriples.2 ⟨fun X hX => ?_, Finset.card_eq_three.2
    ⟨_, _, _, n01, n02, n12, rfl⟩, fun X hX Y hY hXY => ?_⟩
  · simp only [baseTrihedralTriple, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    exacts [pair₀_mem, pair₁₂_mem.1, pair₁₂_mem.2]
  · simp only [baseTrihedralTriple, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    exacts [(hXY rfl).elim, h01, h02, h01.symm, (hXY rfl).elim, h12, h02.symm, h12.symm,
      (hXY rfl).elim]

/-- Moving a family of sets of lines by an automorphism. -/
def moveFamily (h : meetGraph ≃g meetGraph) (T : Finset (Finset (Fin 27))) :
    Finset (Finset (Fin 27)) :=
  T.image (Finset.image h)

theorem moveFamily_mul (a b : meetGraph ≃g meetGraph) (T : Finset (Finset (Fin 27))) :
    moveFamily (a * b) T = moveFamily a (moveFamily b T) := by
  rw [moveFamily, moveFamily, moveFamily, Finset.image_image]
  refine Finset.image_congr fun X _ => ?_
  change X.image (a ∘ b) = (X.image b).image a
  rw [Finset.image_image]

theorem moveFamily_one (T : Finset (Finset (Fin 27))) : moveFamily 1 T = T := by
  rw [moveFamily]
  refine (Finset.image_congr fun X _ => ?_).trans Finset.image_id
  exact Finset.image_id

theorem moveFamily_symm (h : meetGraph ≃g meetGraph) (T : Finset (Finset (Fin 27))) :
    moveFamily h.symm (moveFamily h T) = T := by
  rw [moveFamily, moveFamily, Finset.image_image]
  exact (Finset.image_congr fun X _ => image_symm h X).trans Finset.image_id

theorem mem_moveFamily (h : meetGraph ≃g meetGraph) {T : Finset (Finset (Fin 27))}
    {X : Finset (Fin 27)} (hX : X ∈ T) : X.image h ∈ moveFamily h T :=
  Finset.mem_image_of_mem _ hX

theorem moveFamily_mem_trihedralTriples (h : meetGraph ≃g meetGraph)
    {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples) :
    moveFamily h T ∈ trihedralTriples := by
  obtain ⟨hs, h3, hd⟩ := mem_trihedralTriples.1 hT
  have inj : Injective (Finset.image h) := Finset.image_injective h.injective
  refine mem_trihedralTriples.2 ⟨fun Y hY => ?_, by
    rw [moveFamily, Finset.card_image_of_injective _ inj, h3], fun Y hY Z hZ hYZ => ?_⟩
  · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
    exact image_mem_trihedralPairs h (hs hX)
  · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hZ
    exact (Finset.disjoint_image h.injective).2 (hd X hX W hW fun e => hYZ (by rw [e]))

/-- **The automorphisms are transitive on the partitions into three trihedral pairs.** -/
theorem exists_iso_trihedralTriple {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples) :
    ∃ h : meetGraph ≃g meetGraph, T = moveFamily h baseTrihedralTriple := by
  obtain ⟨X, hX⟩ : T.Nonempty := Finset.card_pos.1 (by rw [(mem_trihedralTriples.1 hT).2.1]; decide)
  obtain ⟨h, hXh⟩ := exists_iso_trihedralPair ((mem_trihedralTriples.1 hT).1 hX)
  have h0 : pair₀ ∈ moveFamily h.symm T := by
    have := mem_moveFamily h.symm hX
    rwa [hXh, image_symm] at this
  have hb : pair₀ ∈ baseTrihedralTriple := by decide
  have hm := moveFamily_mem_trihedralTriples h.symm hT
  obtain ⟨S, hS⟩ := Finset.card_eq_one.1 ((card_trihedralTriples).2 pair₀ pair₀_mem)
  have e1 : moveFamily h.symm T ∈ ({S} : Finset _) := by
    rw [← hS]
    exact Finset.mem_filter.2 ⟨hm, h0⟩
  have e2 : baseTrihedralTriple ∈ ({S} : Finset _) := by
    rw [← hS]
    exact Finset.mem_filter.2 ⟨baseTrihedralTriple_mem, hb⟩
  rw [Finset.mem_singleton] at e1 e2
  refine ⟨h, ?_⟩
  rw [e2, ← e1, ← moveFamily_mul, show h * h.symm = 1 from mul_inv_cancel h, moveFamily_one]

theorem exists_iso_between {T S : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    (hS : S ∈ trihedralTriples) : ∃ k : meetGraph ≃g meetGraph, S = moveFamily k T := by
  obtain ⟨a, rfl⟩ := exists_iso_trihedralTriple hT
  obtain ⟨b, rfl⟩ := exists_iso_trihedralTriple hS
  refine ⟨b * a⁻¹, ?_⟩
  rw [moveFamily_mul, ← moveFamily_mul a⁻¹ a, inv_mul_cancel, moveFamily_one]

/-! ## The stabiliser -/

/-- The stabiliser of a family of sets of lines. -/
def tripleStabilizer (T : Finset (Finset (Fin 27))) : Subgroup (meetGraph ≃g meetGraph) where
  carrier := {g | moveFamily g T = T}
  mul_mem' {a b} ha hb := by
    change moveFamily (a * b) T = T
    rw [moveFamily_mul, show moveFamily b T = T from hb, show moveFamily a T = T from ha]
  one_mem' := moveFamily_one T
  inv_mem' {a} ha := by
    change moveFamily a⁻¹ T = T
    conv_lhs => rw [← show moveFamily a T = T from ha]
    exact moveFamily_symm a T

theorem mem_tripleStabilizer {T : Finset (Finset (Fin 27))} {g : meetGraph ≃g meetGraph} :
    g ∈ tripleStabilizer T ↔ moveFamily g T = T := Iff.rfl

theorem image_mem_of_mem_tripleStabilizer {T : Finset (Finset (Fin 27))}
    {g : meetGraph ≃g meetGraph} (hg : g ∈ tripleStabilizer T) {X : Finset (Fin 27)}
    (hX : X ∈ T) : X.image g ∈ T := by
  rw [← mem_tripleStabilizer.1 hg]
  exact mem_moveFamily g hX

theorem conj_mem_tripleStabilizer {T : Finset (Finset (Fin 27))} {k : meetGraph ≃g meetGraph}
    (hk : k ∈ tripleStabilizer T) (h : meetGraph ≃g meetGraph) :
    h * k * h⁻¹ ∈ tripleStabilizer (moveFamily h T) := by
  have e : h * k * h⁻¹ * h = h * k := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [mem_tripleStabilizer, ← moveFamily_mul, e, moveFamily_mul, mem_tripleStabilizer.1 hk]

/-- **The stabiliser of a partition into three trihedral pairs has order `1296`**,
`51840 / 40`. -/
theorem card_tripleStabilizer {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples) :
    Nat.card (tripleStabilizer T) = 1296 := by
  have : Finite (meetGraph ≃g meetGraph) :=
    Nat.finite_of_card_ne_zero (by rw [card_automorphisms]; decide)
  let im : (meetGraph ≃g meetGraph) → {S // S ∈ trihedralTriples} := fun g =>
    ⟨moveFamily g T, moveFamily_mem_trihedralTriples g hT⟩
  have fib : ∀ S : {S // S ∈ trihedralTriples}, Nat.card {g // im g = S} =
      Nat.card (tripleStabilizer T) := by
    rintro ⟨S, hS⟩
    obtain ⟨k, rfl⟩ := exists_iso_between hT hS
    refine Nat.card_congr ⟨fun g => ⟨k⁻¹ * g.val, ?_⟩, fun s => ⟨k * s.val, ?_⟩,
      fun g => ?_, fun s => ?_⟩
    · have e : moveFamily g.val T = moveFamily k T := Subtype.ext_iff.1 g.property
      rw [mem_tripleStabilizer, moveFamily_mul, e, ← moveFamily_mul, inv_mul_cancel,
        moveFamily_one]
    · refine Subtype.ext ?_
      change moveFamily (k * s.val) T = moveFamily k T
      rw [moveFamily_mul, mem_tripleStabilizer.1 s.property]
    · exact Subtype.ext (by simp only [mul_inv_cancel_left])
    · exact Subtype.ext (by simp only [inv_mul_cancel_left])
  have h := card_automorphisms
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv im), Nat.card_sigma,
    Finset.sum_congr rfl fun S _ => fib S, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, (card_trihedralTriples).1, smul_eq_mul] at h
  omega

/-! ## Transitivity on the three trihedral pairs -/

/-- An automorphism sending `pair₀` to `pair₁`, `pair₁` to `pair₂` and `pair₂` to `pair₀` (found
by a program). -/
def cycleTable : Fin 27 → Fin 27 :=
  ![3, 9, 26, 15, 19, 22, 4, 10, 25, 14, 18, 21, 24, 11, 6, 7, 8, 5, 0, 1, 2, 17, 13, 12, 23, 20,
    16]

theorem cycleTable_spec : Injective cycleTable ∧ ∀ u v, meetB (cycleTable u) (cycleTable v) =
    meetB u v := by
  refine ⟨fun u v h => ?_, ?_⟩
  · revert u v
    decide
  · decide +kernel

/-- The automorphism `cycleTable`. -/
noncomputable def cycleIso : meetGraph ≃g meetGraph :=
  isoOf cycleTable cycleTable_spec.1 cycleTable_spec.2

theorem cycleIso_image : pair₀.image cycleIso = pair₁ ∧ pair₁.image cycleIso = pair₂ ∧
    pair₂.image cycleIso = pair₀ := by
  change pair₀.image cycleTable = pair₁ ∧ pair₁.image cycleTable = pair₂ ∧
    pair₂.image cycleTable = pair₀
  decide

theorem cycleIso_mem : cycleIso ∈ tripleStabilizer baseTrihedralTriple := by
  obtain ⟨e0, e1, e2⟩ := cycleIso_image
  rw [mem_tripleStabilizer, moveFamily, baseTrihedralTriple, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton, e0, e1, e2]
  decide

theorem image_mul_apply (a b : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) :
    X.image (a * b) = (X.image b).image a := by
  rw [Finset.image_image]
  rfl

theorem exists_base_mem_tripleStabilizer {Z : Finset (Fin 27)} (hZ : Z ∈ baseTrihedralTriple) :
    ∃ k ∈ tripleStabilizer baseTrihedralTriple, pair₀.image k = Z := by
  simp only [baseTrihedralTriple, Finset.mem_insert, Finset.mem_singleton] at hZ
  rcases hZ with rfl | rfl | rfl
  · exact ⟨1, one_mem _, Finset.image_id⟩
  · exact ⟨cycleIso, cycleIso_mem, cycleIso_image.1⟩
  · refine ⟨cycleIso * cycleIso, mul_mem cycleIso_mem cycleIso_mem, ?_⟩
    rw [image_mul_apply, cycleIso_image.1, cycleIso_image.2.1]

/-- **The stabiliser of a partition into three trihedral pairs is transitive on them.** -/
theorem exists_mem_tripleStabilizer {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    {X Y : Finset (Fin 27)} (hX : X ∈ T) (hY : Y ∈ T) :
    ∃ g ∈ tripleStabilizer T, X.image g = Y := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralTriple hT
  obtain ⟨X₀, hX₀, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨Y₀, hY₀, rfl⟩ := Finset.mem_image.1 hY
  obtain ⟨a, ha, haX⟩ := exists_base_mem_tripleStabilizer hX₀
  obtain ⟨b, hb, hbY⟩ := exists_base_mem_tripleStabilizer hY₀
  refine ⟨h * (b * a⁻¹) * h⁻¹, conj_mem_tripleStabilizer (mul_mem hb (inv_mem ha)) h, ?_⟩
  simp only [image_mul_apply]
  rw [show h⁻¹ = h.symm from rfl, image_symm, ← haX, show a⁻¹ = a.symm from rfl, image_symm, hbY]

/-! ## The nine diagonals -/

/-- The nine diagonals of the trihedral pairs `pair₀`, `pair₁`, `pair₂`. -/
def nineDiagonals : Finset (Finset (Fin 27)) :=
  diagonals pair₀ ∪ diagonals pair₁ ∪ diagonals pair₂

/-- The three trihedral pairs of `baseTrihedralTriple`, indexed. -/
def basePair : Fin 3 → Finset (Fin 27) := ![pair₀, pair₁, pair₂]

theorem basePair_injective : Injective basePair := fun k l h => by
  revert k l
  decide

theorem mem_baseTrihedralTriple {Z : Finset (Fin 27)} :
    Z ∈ baseTrihedralTriple ↔ ∃ k, basePair k = Z := by
  constructor
  · intro hZ
    simp only [baseTrihedralTriple, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨k, rfl⟩
    revert k
    decide

theorem basePair_mem (k : Fin 3) : basePair k ∈ trihedralPairs :=
  (mem_trihedralTriples.1 baseTrihedralTriple_mem).1 (mem_baseTrihedralTriple.2 ⟨k, rfl⟩)

/-- The diagonal of index `(k, j)`: the `j`-th diagonal of `basePair k`. -/
def diagonalIndex (p : Fin 3 × Fin 3) : Finset (Fin 27) :=
  (diagonalOfPair₀ p.2).image cycleTable^[p.1.val]

theorem diagonalIndex_injective : Injective diagonalIndex := by
  decide +kernel

theorem basePair_eq_iterate (k : Fin 3) : basePair k = pair₀.image cycleIso^[k.val] := by
  have e : ∀ k : Fin 3, basePair k = pair₀.image cycleTable^[k.val] := by decide +kernel
  exact e k

theorem image_iterate (X : Finset (Fin 27)) (n : ℕ) :
    X.image cycleIso^[n] = X.image (cycleIso ^ n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ, ← Finset.image_image, ih, pow_succ, image_mul_apply]

theorem diagonalIndex_eq (p : Fin 3 × Fin 3) :
    diagonalIndex p = (diagonalOfPair₀ p.2).image (cycleIso ^ p.1.val) := by
  rw [← image_iterate]
  rfl

theorem diagonals_basePair (k : Fin 3) :
    diagonals (basePair k) = Finset.univ.image fun j => diagonalIndex (k, j) := by
  rw [basePair_eq_iterate, image_iterate, diagonals_image, diagonals_pair₀, Finset.image_image]
  refine Finset.image_congr fun j _ => ?_
  rw [diagonalIndex_eq]
  rfl

theorem nineDiagonals_eq : nineDiagonals = Finset.univ.image diagonalIndex := by
  have e0 : diagonals pair₀ = Finset.univ.image fun j => diagonalIndex (0, j) :=
    diagonals_basePair 0
  have e1 : diagonals pair₁ = Finset.univ.image fun j => diagonalIndex (1, j) :=
    diagonals_basePair 1
  have e2 : diagonals pair₂ = Finset.univ.image fun j => diagonalIndex (2, j) :=
    diagonals_basePair 2
  ext d
  simp only [nineDiagonals, Finset.mem_union, e0, e1, e2, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    exacts [⟨(0, j), rfl⟩, ⟨(1, j), rfl⟩, ⟨(2, j), rfl⟩]
  · rintro ⟨⟨k, j⟩, rfl⟩
    match k with
    | 0 => exact Or.inl (Or.inl ⟨j, rfl⟩)
    | 1 => exact Or.inl (Or.inr ⟨j, rfl⟩)
    | 2 => exact Or.inr ⟨j, rfl⟩

/-- **The trihedral pairs `pair₀, pair₁, pair₂` have nine diagonals in all.** -/
theorem card_nineDiagonals : nineDiagonals.card = 9 := by
  rw [nineDiagonals_eq, Finset.card_image_of_injective _ diagonalIndex_injective]
  rfl

/-- A line is determined by the numbers of lines it meets in each of the nine diagonals. -/
theorem diagonalIndex_separates : ∀ x y : Fin 27, (∀ p, ((diagonalIndex p).filter fun z =>
    meetB x z = true).card = ((diagonalIndex p).filter fun z => meetB y z = true).card) →
    x = y := by
  decide +kernel

theorem card_filter_meetB_image {g : meetGraph ≃g meetGraph} {A : Finset (Fin 27)}
    (hA : A.image g = A) (y : Fin 27) :
    (A.filter fun x => meetB (g y) x = true).card = (A.filter fun x => meetB y x = true).card := by
  conv_lhs => rw [← hA]
  rw [Finset.filter_image, Finset.card_image_of_injective _ g.injective]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  rw [← adj_iff, ← adj_iff, g.map_adj_iff]

/-- **The action on the nine diagonals is faithful**: an automorphism fixing each of the nine
diagonals of `pair₀`, `pair₁`, `pair₂` is the identity. -/
theorem eq_one_of_fix_nineDiagonals {g : meetGraph ≃g meetGraph}
    (hg : ∀ d ∈ nineDiagonals, d.image g = d) : g = 1 := by
  refine RelIso.ext fun x => diagonalIndex_separates (g x) x fun p => ?_
  refine card_filter_meetB_image (hg _ ?_) x
  rw [nineDiagonals_eq]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p)

/-! ## The wreath product -/

/-- The permutations of `Fin 3 × Fin 3` preserving the partition into the fibres of the first
projection: the wreath product `𝔖₃ ≀ 𝔖₃`, the group of a nine-element set with a partition into
three parts of three elements. -/
def wreathProduct : Subgroup (Equiv.Perm (Fin 3 × Fin 3)) where
  carrier := {σ | ∃ π : Equiv.Perm (Fin 3), ∀ p, (σ p).1 = π p.1}
  mul_mem' {a b} ha hb := by
    obtain ⟨π, hπ⟩ := ha
    obtain ⟨ρ, hρ⟩ := hb
    exact ⟨π * ρ, fun p => by rw [Equiv.Perm.mul_apply, hπ, hρ, Equiv.Perm.mul_apply]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' {a} ha := by
    obtain ⟨π, hπ⟩ := ha
    refine ⟨π⁻¹, fun p => ?_⟩
    have e := hπ (a⁻¹ p)
    rw [show a (a⁻¹ p) = p from a.apply_symm_apply p] at e
    rw [e]
    exact (π.symm_apply_apply _).symm

theorem fibre_injective {σ : Equiv.Perm (Fin 3 × Fin 3)} (hσ : σ ∈ wreathProduct) (i : Fin 3) :
    Injective fun j => (σ (i, j)).2 := fun j l h => by
  obtain ⟨π, hπ⟩ := hσ
  have e : σ (i, j) = σ (i, l) := Prod.ext (by rw [hπ, hπ]) h
  exact congrArg Prod.snd (σ.injective e)

/-- A permutation preserving the partition: the permutation of the parts and those of the
fibres. -/
noncomputable def wreathData (σ : wreathProduct) :
    Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 3)) :=
  (Classical.choose σ.property, fun i =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (fibre_injective σ.property i)))

theorem wreathData_injective : Injective wreathData := fun σ τ e => by
  refine Subtype.ext (Equiv.ext fun p => Prod.ext ?_ ?_)
  · rw [Classical.choose_spec σ.property p, Classical.choose_spec τ.property p]
    exact congrArg (fun x => x.1 p.1) e
  · exact congrArg (fun x => x.2 p.1 p.2) e

theorem card_wreathProduct_le : Nat.card wreathProduct ≤ 1296 := by
  refine (Nat.card_le_card_of_injective _ wreathData_injective).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)),
    Fintype.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-! ## The action on the nine diagonals -/

theorem diagonalIndex_mem (p : Fin 3 × Fin 3) : diagonalIndex p ∈ diagonals (basePair p.1) := by
  rw [diagonals_basePair]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p.2)

/-- The index of the trihedral pair `(basePair k).image g`. -/
noncomputable def pairIndexOf (g : meetGraph ≃g meetGraph) (k : Fin 3) : Fin 3 :=
  invFun basePair ((basePair k).image g)

theorem pairIndexOf_spec {g : meetGraph ≃g meetGraph}
    (hg : g ∈ tripleStabilizer baseTrihedralTriple) (k : Fin 3) :
    basePair (pairIndexOf g k) = (basePair k).image g :=
  invFun_eq (mem_baseTrihedralTriple.1
    (image_mem_of_mem_tripleStabilizer hg (mem_baseTrihedralTriple.2 ⟨k, rfl⟩)))

theorem pairIndexOf_injective {g : meetGraph ≃g meetGraph}
    (hg : g ∈ tripleStabilizer baseTrihedralTriple) : Injective (pairIndexOf g) := fun k l h => by
  have e := congrArg basePair h
  rw [pairIndexOf_spec hg, pairIndexOf_spec hg] at e
  exact basePair_injective (Finset.image_injective g.injective e)

theorem image_diagonalIndex {g : meetGraph ≃g meetGraph}
    (hg : g ∈ tripleStabilizer baseTrihedralTriple) (p : Fin 3 × Fin 3) :
    ∃ j, diagonalIndex (pairIndexOf g p.1, j) = (diagonalIndex p).image g := by
  have h := Finset.mem_image_of_mem (Finset.image g) (diagonalIndex_mem p)
  rw [← diagonals_image, ← pairIndexOf_spec hg, diagonals_basePair] at h
  obtain ⟨j, -, e⟩ := Finset.mem_image.1 h
  exact ⟨j, e⟩

/-- The action of `g` on the indices of the nine diagonals. -/
noncomputable def diagonalMap (g : meetGraph ≃g meetGraph) (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  invFun diagonalIndex ((diagonalIndex p).image g)

theorem diagonalMap_spec {g : meetGraph ≃g meetGraph}
    (hg : g ∈ tripleStabilizer baseTrihedralTriple) (p : Fin 3 × Fin 3) :
    diagonalIndex (diagonalMap g p) = (diagonalIndex p).image g :=
  invFun_eq ⟨_, (image_diagonalIndex hg p).choose_spec⟩

theorem diagonalMap_fst {g : meetGraph ≃g meetGraph}
    (hg : g ∈ tripleStabilizer baseTrihedralTriple) (p : Fin 3 × Fin 3) :
    (diagonalMap g p).1 = pairIndexOf g p.1 := by
  obtain ⟨j, e⟩ := image_diagonalIndex hg p
  rw [← diagonalMap_spec hg] at e
  rw [← diagonalIndex_injective e]

theorem diagonalMap_injective {g : meetGraph ≃g meetGraph}
    (hg : g ∈ tripleStabilizer baseTrihedralTriple) : Injective (diagonalMap g) := fun p q h => by
  have e := congrArg diagonalIndex h
  rw [diagonalMap_spec hg, diagonalMap_spec hg] at e
  exact diagonalIndex_injective (Finset.image_injective g.injective e)

/-- The permutation of the nine diagonals (indexed by `Fin 3 × Fin 3`, the first coordinate
naming the trihedral pair) induced by an element of the stabiliser of `baseTrihedralTriple`. -/
noncomputable def diagonalAction :
    tripleStabilizer baseTrihedralTriple →* Equiv.Perm (Fin 3 × Fin 3) where
  toFun g := Equiv.ofBijective (diagonalMap g.val)
    (Finite.injective_iff_bijective.mp (diagonalMap_injective g.property))
  map_one' := Equiv.ext fun p => diagonalIndex_injective (by
    change diagonalIndex (diagonalMap 1 p) = diagonalIndex p
    rw [diagonalMap_spec (one_mem _)]
    exact Finset.image_id)
  map_mul' g h := Equiv.ext fun p => diagonalIndex_injective (by
    change diagonalIndex (diagonalMap (g.val * h.val) p) =
      diagonalIndex (diagonalMap g.val (diagonalMap h.val p))
    rw [diagonalMap_spec (mul_mem g.property h.property), diagonalMap_spec g.property,
      diagonalMap_spec h.property, image_mul_apply])

/-- `diagonalAction g` sends the diagonal of index `p` to its image by `g`. -/
theorem diagonalIndex_diagonalAction (g : tripleStabilizer baseTrihedralTriple)
    (p : Fin 3 × Fin 3) : diagonalIndex (diagonalAction g p) = (diagonalIndex p).image g.val :=
  diagonalMap_spec g.property p

theorem diagonalAction_mem (g : tripleStabilizer baseTrihedralTriple) :
    diagonalAction g ∈ wreathProduct :=
  ⟨Equiv.ofBijective (pairIndexOf g.val)
    (Finite.injective_iff_bijective.mp (pairIndexOf_injective g.property)),
    fun p => diagonalMap_fst g.property p⟩

theorem diagonalAction_injective : Injective diagonalAction := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine Subtype.ext (eq_one_of_fix_nineDiagonals fun d hd => ?_)
  rw [nineDiagonals_eq] at hd
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hd
  rw [← diagonalIndex_diagonalAction, hg]
  rfl

/-- **The stabiliser of `pair₀, pair₁, pair₂` is the wreath product `𝔖₃ ≀ 𝔖₃`.** Its action on
the nine diagonals of the three trihedral pairs is injective, with image the group of the
permutations of `Fin 3 × Fin 3` preserving the fibres of the first projection, of order
`1296`. -/
theorem diagonalAction_injective_range :
    Injective diagonalAction ∧ diagonalAction.range = wreathProduct ∧
      Nat.card wreathProduct = 1296 := by
  have hle : diagonalAction.range ≤ wreathProduct := by
    rintro _ ⟨g, rfl⟩
    exact diagonalAction_mem g
  have hcard : Nat.card diagonalAction.range = 1296 := by
    rw [← card_tripleStabilizer baseTrihedralTriple_mem]
    exact (Nat.card_congr (MonoidHom.ofInjective diagonalAction_injective).toEquiv).symm
  have he : diagonalAction.range = wreathProduct :=
    Subgroup.eq_of_le_of_card_ge hle (card_wreathProduct_le.trans hcard.ge)
  exact ⟨diagonalAction_injective, he, he ▸ hcard⟩

end LeanPool.TwentySevenLines
