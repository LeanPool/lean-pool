/-
Copyright (c) 2026 The Artin Quintic Green 98 Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.FinCases

/-!
# The Odd-Order Wreath Product Group $G = C_3 \wr C_3$ Acting on `Fin 11`

We represent elements of $G = C_3 \wr C_3$ ($|G| = 81$) explicitly as quadruples
`GElement := Fin 3 × Fin 3 × Fin 3 × Fin 3`:
- `(a, b, c, d)` rotates the three 3-blocks `{0,1,2}`, `{3,4,5}`, `{6,7,8}` internally by
  `a`, `b`, `c` respectively, and then shifts the three blocks cyclically by `d`
  (fixing coordinates `9` and `10`).

Every nonzero boolean vector `u : Fin 11 → Bool` is normalized structurally into one of the
**95 canonical orbit representatives** `canonicalDescs95`.
-/

@[expose] public section

namespace ArtinQuintic

/-- Elements of $G = C_3 \wr C_3$ ($|G| = 81$). -/
abbrev GElement := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- Group multiplication on $G = C_3 \wr C_3$ matching `actFn g₁ (actFn g₂ i)`. -/
def gmul (g₁ g₂ : GElement) : GElement :=
  let (a₁, b₁, c₁, d₁) := g₁
  let (a₂, b₂, c₂, d₂) := g₂
  let r (k : Fin 3) : Fin 3 :=
    match k with
    | 0 => a₁
    | 1 => b₁
    | 2 => c₁
  (a₂ + r d₂, b₂ + r (d₂ + 1), c₂ + r (d₂ + 2), d₁ + d₂)

/-- Group inverse on $G = C_3 \wr C_3$. -/
def ginv (g : GElement) : GElement :=
  let (a, b, c, d) := g
  let r (k : Fin 3) : Fin 3 :=
    match k with
    | 0 => a
    | 1 => b
    | 2 => c
  (-r (-d), -r (1 - d), -r (2 - d), -d)

/-- Explicit action of `g : GElement` on `Fin 11` (fixing `9` and `10`). -/
def actFn (g : GElement) (i : Fin 11) : Fin 11 :=
  let (a, b, c, d) := g
  if h : i.val < 9 then
    let blk : Fin 3 := ⟨i.val / 3, by omega⟩
    let pos : Fin 3 := ⟨i.val % 3, by omega⟩
    let rot : Fin 3 :=
      match blk with
      | 0 => a
      | 1 => b
      | 2 => c
    let nblk : Fin 3 := blk + d
    let npos : Fin 3 := pos + rot
    ⟨3 * nblk.val + npos.val, by omega⟩
  else
    i

private theorem fin3_add_assoc (x y z : Fin 3) : x + y + z = x + (y + z) := by
  revert x y z; decide

private theorem fin3_blk_add (blk d₁ d₂ : Fin 3) : blk + d₂ + d₁ = blk + (d₁ + d₂) := by
  revert blk d₁ d₂; decide

private theorem fin3_match_gmul (a₁ b₁ c₁ a₂ b₂ c₂ d₂ blk : Fin 3) :
    (match blk with | 0 => a₂ | 1 => b₂ | 2 => c₂) +
      (match blk + d₂ with | 0 => a₁ | 1 => b₁ | 2 => c₁) =
      match blk with
      | 0 => a₂ + (match d₂ with | 0 => a₁ | 1 => b₁ | 2 => c₁)
      | 1 => b₂ + (match d₂ + 1 with | 0 => a₁ | 1 => b₁ | 2 => c₁)
      | 2 => c₂ + (match d₂ + 2 with | 0 => a₁ | 1 => b₁ | 2 => c₁) := by
  fin_cases blk <;> fin_cases d₂ <;> rfl

theorem actFn_gmul (g₁ g₂ : GElement) (i : Fin 11) :
    actFn g₁ (actFn g₂ i) = actFn (gmul g₁ g₂) i := by
  rcases g₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases g₂ with ⟨a₂, b₂, c₂, d₂⟩
  dsimp only [actFn, gmul]
  by_cases h : i.val < 9
  · simp only [dite_eq_left h]
    set blk : Fin 3 := ⟨i.val / 3, by omega⟩
    set pos : Fin 3 := ⟨i.val % 3, by omega⟩
    set r₂ : Fin 3 := match blk with | 0 => a₂ | 1 => b₂ | 2 => c₂
    have hlt : 3 * (blk + d₂).val + (pos + r₂).val < 9 := by omega
    rw [dite_eq_left hlt]
    apply Fin.ext
    dsimp only
    have hdiv : (⟨(3 * (blk + d₂).val + (pos + r₂).val) / 3, by omega⟩ : Fin 3) = blk + d₂ := by
      apply Fin.ext; dsimp only; omega
    have hmod : (⟨(3 * (blk + d₂).val + (pos + r₂).val) % 3, by omega⟩ : Fin 3) = pos + r₂ := by
      apply Fin.ext; dsimp only; omega
    rw [hdiv, hmod, fin3_blk_add, fin3_add_assoc, fin3_match_gmul]
  · simp only [dite_eq_right h]

theorem actFn_one (i : Fin 11) : actFn (0, 0, 0, 0) i = i := by
  fin_cases i <;> rfl

theorem gmul_ginv_left (g : GElement) : gmul (ginv g) g = (0, 0, 0, 0) := by
  rcases g with ⟨a, b, c, d⟩
  revert a b c d; decide

theorem gmul_ginv_right (g : GElement) : gmul g (ginv g) = (0, 0, 0, 0) := by
  rcases g with ⟨a, b, c, d⟩
  revert a b c d; decide

theorem gmul_one_left (g : GElement) : gmul (0, 0, 0, 0) g = g := by
  rcases g with ⟨a, b, c, d⟩
  fin_cases d <;> simp [gmul]

theorem gmul_one_right (g : GElement) : gmul g (0, 0, 0, 0) = g := by
  rcases g with ⟨a, b, c, d⟩
  fin_cases d <;> simp [gmul]

theorem gmul_assoc (g₁ g₂ g₃ : GElement) : gmul (gmul g₁ g₂) g₃ = gmul g₁ (gmul g₂ g₃) := by
  rcases g₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases g₂ with ⟨a₂, b₂, c₂, d₂⟩
  rcases g₃ with ⟨a₃, b₃, c₃, d₃⟩
  fin_cases d₁ <;> fin_cases d₂ <;> fin_cases d₃ <;> simp [gmul, fin3_add_assoc]

/-- Left multiplication by `g` is a bijection on `GElement`. -/
def gmulLeftEquiv (g : GElement) : GElement ≃ GElement where
  toFun h := gmul g h
  invFun h := gmul (ginv g) h
  left_inv h := by dsimp only; rw [← gmul_assoc, gmul_ginv_left, gmul_one_left]
  right_inv h := by dsimp only; rw [← gmul_assoc, gmul_ginv_right, gmul_one_left]

/-- Right multiplication by `g` is a bijection on `GElement`. -/
def gmulRightEquiv (g : GElement) : GElement ≃ GElement where
  toFun h := gmul h g
  invFun h := gmul h (ginv g)
  left_inv h := by dsimp only; rw [gmul_assoc, gmul_ginv_right, gmul_one_right]
  right_inv h := by dsimp only; rw [gmul_assoc, gmul_ginv_left, gmul_one_right]

/-- `actFn g` as a permutation of `Fin 11`. -/
def actPerm (g : GElement) : Equiv.Perm (Fin 11) where
  toFun := actFn g
  invFun := actFn (ginv g)
  left_inv i := by rw [actFn_gmul, gmul_ginv_left, actFn_one]
  right_inv i := by rw [actFn_gmul, gmul_ginv_right, actFn_one]

/-- Cyclic shift `Fin 3` mapping a 3-bit block `(b0, b1, b2)` to canonical form by weight. -/
def blockShift (b0 b1 b2 : Bool) : Fin 3 :=
  match b0, b1, b2 with
  | false, false, false => 0
  | false, false, true  => 0
  | false, true,  false => 2
  | true,  false, false => 1
  | false, true,  true  => 0
  | true,  false, true  => 1
  | true,  true,  false => 2
  | true,  true,  true  => 0

/-- Weight `0..3` of a 3-bit block as `Fin 4`. -/
def blockWeight (b0 b1 b2 : Bool) : Fin 4 :=
  match b0, b1, b2 with
  | false, false, false => 0
  | false, false, true  => 1
  | false, true,  false => 1
  | true,  false, false => 1
  | false, true,  true  => 2
  | true,  false, true  => 2
  | true,  true,  false => 2
  | true,  true,  true  => 3

/-- Canonical bit `p : Fin 3` of a 3-bit block of weight `w : Fin 4` (`000, 001, 011, 111`). -/
def canonBit (w : Fin 4) (p : Fin 3) : Bool :=
  match w, p with
  | 0, _ => false
  | 1, 2 => true
  | 1, _ => false
  | 2, 0 => false
  | 2, _ => true
  | 3, _ => true

/-- Lexicographic order on triples `(Fin 4 × Fin 4 × Fin 4)`. -/
def lexLe3 (a b : Fin 4 × Fin 4 × Fin 4) : Bool :=
  let (a0, a1, a2) := a
  let (b0, b1, b2) := b
  (a0.val < b0.val) ||
    ((a0.val == b0.val) && ((a1.val < b1.val) || ((a1.val == b1.val) && (a2.val ≤ b2.val))))

/-- Predicate for the 24 lexicographically minimal cyclic rotations of `(w0, w1, w2) ∈ (Fin 4)³`. -/
def isCanonTripleWeights (w0 w1 w2 : Fin 4) : Bool :=
  lexLe3 (w0, w1, w2) (w1, w2, w0) && lexLe3 (w0, w1, w2) (w2, w0, w1)

/-- Cyclic block shift `d : Fin 3` sending `(w0, w1, w2)` to its canonical cyclic rotation
`(w_{d}, w_{d+1}, w_{d+2})`. -/
def outerShift (w0 w1 w2 : Fin 4) : Fin 3 :=
  if lexLe3 (w0, w1, w2) (w1, w2, w0) && lexLe3 (w0, w1, w2) (w2, w0, w1) then 0
  else if lexLe3 (w1, w2, w0) (w2, w0, w1) then 1
  else 2

/-- Descriptor of a canonical representative: `(w0, w1, w2, b9, b10)`. -/
abbrev CanonDesc := Fin 4 × Fin 4 × Fin 4 × Bool × Bool

/-- Expand a canonical descriptor into a boolean vector `Fin 11 → Bool`. -/
def descToBool (c : CanonDesc) (i : Fin 11) : Bool :=
  let (w0, w1, w2, b9, b10) := c
  match i with
  | 0 => canonBit w0 0 | 1 => canonBit w0 1 | 2 => canonBit w0 2
  | 3 => canonBit w1 0 | 4 => canonBit w1 1 | 5 => canonBit w1 2
  | 6 => canonBit w2 0 | 7 => canonBit w2 1 | 8 => canonBit w2 2
  | 9 => b9 | 10 => b10

/-- The explicit list of all **95 canonical nonzero $G$-orbit descriptors**. -/
def canonicalDescs95 : List CanonDesc :=
  (List.finRange 4).flatMap fun w0 =>
    (List.finRange 4).flatMap fun w1 =>
      (List.finRange 4).flatMap fun w2 =>
        if isCanonTripleWeights w0 w1 w2 then
          [false, true].flatMap fun b9 =>
            [false, true].filterMap fun b10 =>
              if w0 == 0 && w1 == 0 && w2 == 0 && !b9 && !b10 then none
              else some (w0, w1, w2, b9, b10)
        else []

theorem canonicalDescs95_length : canonicalDescs95.length = 95 := by
  decide

/-- Normalizing group element for `u : Fin 11 → Bool`. -/
def normG (u : Fin 11 → Bool) : GElement :=
  let a := blockShift (u 0) (u 1) (u 2)
  let b := blockShift (u 3) (u 4) (u 5)
  let c := blockShift (u 6) (u 7) (u 8)
  let w0 := blockWeight (u 0) (u 1) (u 2)
  let w1 := blockWeight (u 3) (u 4) (u 5)
  let w2 := blockWeight (u 6) (u 7) (u 8)
  let d := outerShift w0 w1 w2
  gmul (a, b, c, 0) (0, 0, 0, d)

/-- Canonical descriptor produced by `normG u`. -/
def normDesc (u : Fin 11 → Bool) : CanonDesc :=
  let w0 := blockWeight (u 0) (u 1) (u 2)
  let w1 := blockWeight (u 3) (u 4) (u 5)
  let w2 := blockWeight (u 6) (u 7) (u 8)
  match outerShift w0 w1 w2 with
  | 0 => (w0, w1, w2, u 9, u 10)
  | 1 => (w1, w2, w0, u 9, u 10)
  | 2 => (w2, w0, w1, u 9, u 10)

private theorem blockShift_spec (b0 b1 b2 : Bool) (p : Fin 3) :
    (match p + blockShift b0 b1 b2 with | 0 => b0 | 1 => b1 | 2 => b2) =
      canonBit (blockWeight b0 b1 b2) p := by
  revert b0 b1 b2 p
  decide

private theorem outerShift_spec (w0 w1 w2 : Fin 4) :
    let (v0, v1, v2) :=
      match outerShift w0 w1 w2 with
      | 0 => (w0, w1, w2)
      | 1 => (w1, w2, w0)
      | 2 => (w2, w0, w1)
    isCanonTripleWeights v0 v1 v2 = true := by
  revert w0 w1 w2
  decide

private theorem canonicalDescs95_mem (w0 w1 w2 : Fin 4) (b9 b10 : Bool)
    (hc : isCanonTripleWeights w0 w1 w2 = true)
    (hnz : ¬(w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ b9 = false ∧ b10 = false)) :
    (w0, w1, w2, b9, b10) ∈ canonicalDescs95 := by
  unfold canonicalDescs95
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨w0, w1, w2, ?_⟩
  rw [ite_eq_left hc]
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨b9, by cases b9 <;> simp, b10, by cases b10 <;> simp, ?_⟩
  have hcond : (w0 == 0 && w1 == 0 && w2 == 0 && !b9 && !b10) = false := by
    by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    exact hnz ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  rw [hcond]
  rfl

private theorem actFn_block_shift (u : Fin 11 → Bool) (blk p : Fin 3) :
    let a := blockShift (u 0) (u 1) (u 2)
    let b := blockShift (u 3) (u 4) (u 5)
    let c := blockShift (u 6) (u 7) (u 8)
    let w := match blk with
      | 0 => blockWeight (u 0) (u 1) (u 2)
      | 1 => blockWeight (u 3) (u 4) (u 5)
      | 2 => blockWeight (u 6) (u 7) (u 8)
    u (actFn (a, b, c, 0) ⟨3 * blk.val + p.val, by omega⟩) = canonBit w p := by
  intro a b c w
  have hidx : actFn (a, b, c, 0) ⟨3 * blk.val + p.val, by omega⟩ =
      ⟨3 * blk.val + (p + match blk with | 0 => a | 1 => b | 2 => c).val, by omega⟩ := by
    have hlt : 3 * blk.val + p.val < 9 := by omega
    dsimp only [actFn]
    rw [dite_eq_left hlt]
    apply Fin.ext
    dsimp only
    have hdiv : (⟨(3 * blk.val + p.val) / 3, by omega⟩ : Fin 3) = blk := by
      apply Fin.ext; dsimp only; omega
    have hmod : (⟨(3 * blk.val + p.val) % 3, by omega⟩ : Fin 3) = p := by
      apply Fin.ext; dsimp only; omega
    have hzero : blk + (0 : Fin 3) = blk := by
      have : ∀ x : Fin 3, x + 0 = x := by decide
      exact this blk
    rw [hdiv, hmod, hzero]
  rw [hidx]
  fin_cases blk
  · dsimp only
    have hq : ∀ q : Fin 3, u ⟨3 * 0 + q.val, by omega⟩ =
        match q with | 0 => u 0 | 1 => u 1 | 2 => u 2 := by intro q; fin_cases q <;> rfl
    rw [hq]; exact blockShift_spec (u 0) (u 1) (u 2) p
  · dsimp only
    have hq : ∀ q : Fin 3, u ⟨3 * 1 + q.val, by omega⟩ =
        match q with | 0 => u 3 | 1 => u 4 | 2 => u 5 := by intro q; fin_cases q <;> rfl
    rw [hq]; exact blockShift_spec (u 3) (u 4) (u 5) p
  · dsimp only
    have hq : ∀ q : Fin 3, u ⟨3 * 2 + q.val, by omega⟩ =
        match q with | 0 => u 6 | 1 => u 7 | 2 => u 8 := by intro q; fin_cases q <;> rfl
    rw [hq]; exact blockShift_spec (u 6) (u 7) (u 8) p

theorem actFn_normG_eq_descToBool (u : Fin 11 → Bool) :
    (fun i => u (actFn (normG u) i)) = descToBool (normDesc u) := by
  funext i
  dsimp only [normG, normDesc]
  rw [← actFn_gmul]
  generalize outerShift (blockWeight (u 0) (u 1) (u 2))
    (blockWeight (u 3) (u 4) (u 5)) (blockWeight (u 6) (u 7) (u 8)) = d
  fin_cases d <;> fin_cases i
  all_goals
    first
    | rfl
    | exact actFn_block_shift u 0 0
    | exact actFn_block_shift u 0 1
    | exact actFn_block_shift u 0 2
    | exact actFn_block_shift u 1 0
    | exact actFn_block_shift u 1 1
    | exact actFn_block_shift u 1 2
    | exact actFn_block_shift u 2 0
    | exact actFn_block_shift u 2 1
    | exact actFn_block_shift u 2 2

/-- **Orbit Coverage Theorem**: Every nonzero boolean vector `u : Fin 11 → Bool` is mapped by
`actFn (normG u)` to `descToBool c` for some `c ∈ canonicalDescs95`. -/
theorem exists_mem_canonicalDescs95 (u : Fin 11 → Bool) (hu : ∃ i : Fin 11, u i = true) :
    ∃ (g : GElement) (c : CanonDesc), c ∈ canonicalDescs95 ∧
      (fun i => u (actFn g i)) = descToBool c := by
  refine ⟨normG u, normDesc u, ?_, actFn_normG_eq_descToBool u⟩
  have hnz : ¬((normDesc u).1 = 0 ∧ (normDesc u).2.1 = 0 ∧ (normDesc u).2.2.1 = 0 ∧
      (normDesc u).2.2.2.1 = false ∧ (normDesc u).2.2.2.2 = false) := by
    rintro ⟨h0, h1, h2, h9, h10⟩
    have heq := actFn_normG_eq_descToBool u
    have hall : ∀ j : Fin 11, descToBool (normDesc u) j = false := by
      rcases hnd : normDesc u with ⟨w0, w1, w2, b9, b10⟩
      rw [hnd] at h0 h1 h2 h9 h10
      subst h0 h1 h2 h9 h10
      intro j; fin_cases j <;> rfl
    rcases hu with ⟨i, hi⟩
    have hj := congrFun heq (actFn (ginv (normG u)) i)
    rw [actFn_gmul, gmul_ginv_right, actFn_one, hi, hall] at hj
    exact Bool.noConfusion hj
  set w0 := blockWeight (u 0) (u 1) (u 2)
  set w1 := blockWeight (u 3) (u 4) (u 5)
  set w2 := blockWeight (u 6) (u 7) (u 8)
  have hcanon := outerShift_spec w0 w1 w2
  dsimp only [normDesc] at hnz ⊢
  generalize outerShift w0 w1 w2 = d at hcanon hnz ⊢
  fin_cases d
  · exact canonicalDescs95_mem w0 w1 w2 (u 9) (u 10) hcanon hnz
  · exact canonicalDescs95_mem w1 w2 w0 (u 9) (u 10) hcanon hnz
  · exact canonicalDescs95_mem w2 w0 w1 (u 9) (u 10) hcanon hnz

end ArtinQuintic
