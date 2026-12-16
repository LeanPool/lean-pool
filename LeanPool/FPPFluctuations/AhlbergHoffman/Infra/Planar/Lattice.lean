/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Circular.ZMod
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The square lattice `ℤ²`

The nearest-neighbour graph `AhlbergHoffman.Planar.squareLattice` on `ℤ × ℤ`, one-sided and
two-sided infinite simple paths (`IsRay`, `IsLine`), walks along sequences and along straight
segments, the counterclockwise order of the four unit directions (`dirIndex`, `CcwSBtw`), the
quarter turn `rot90`, the reflection `reflect`, and discrete intermediate values along walks.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.Planar

/-- The nearest-neighbour graph of `ℤ²`, as the box product of two copies of the Hasse
graph of `ℤ`. -/
def squareLattice : SimpleGraph (ℤ × ℤ) := SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ

/-- Adjacency in coordinates: one coordinate agrees and the other differs by one. -/
theorem squareLattice_adj_iff {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔
      (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
        (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1) := by
  simp only [squareLattice, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Order.covBy_iff_add_one_eq]
  omega

theorem squareLattice_adj {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔ |x.1 - y.1| + |x.2 - y.2| = 1 := by
  rw [squareLattice_adj_iff]
  rcases le_total 0 (x.1 - y.1) with h1 | h1 <;>
    [rw [abs_of_nonneg h1]; rw [abs_of_nonpos h1]] <;>
    rcases le_total 0 (x.2 - y.2) with h2 | h2 <;>
    [rw [abs_of_nonneg h2]; rw [abs_of_nonpos h2]; rw [abs_of_nonneg h2];
      rw [abs_of_nonpos h2]] <;> omega

/-- The bridge to the nearest-neighbour graph written with `SimpleGraph.fromRel`. -/
theorem squareLattice_eq_fromRel :
    squareLattice = SimpleGraph.fromRel fun x y : ℤ × ℤ => y = x + (1, 0) ∨ y = x + (0, 1) := by
  ext x y
  rw [squareLattice_adj_iff, SimpleGraph.fromRel_adj]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk_add_mk, Prod.mk.injEq, ne_eq, add_zero]
  omega

theorem squareLattice_adj_add_iff {x y v : ℤ × ℤ} :
    squareLattice.Adj (x + v) (y + v) ↔ squareLattice.Adj x y := by
  simp only [squareLattice_adj_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- Translation by `v`, as a graph homomorphism. -/
def translateHom (v : ℤ × ℤ) : squareLattice →g squareLattice where
  toFun x := x + v
  map_rel' h := squareLattice_adj_add_iff.2 h

/-! ### Rays and lines -/

/-- A one-sided infinite simple path. -/
structure IsRay {V : Type*} (G : SimpleGraph V) (g : ℕ → V) : Prop where
  adj : ∀ n, G.Adj (g n) (g (n + 1))
  injective : Function.Injective g

/-- A two-sided infinite simple path. -/
structure IsLine {V : Type*} (G : SimpleGraph V) (ℓ : ℤ → V) : Prop where
  adj : ∀ n, G.Adj (ℓ n) (ℓ (n + 1))
  injective : Function.Injective ℓ

/-- A ray escapes every finite set. -/
theorem IsRay.tendsto_cofinite {V : Type*} {G : SimpleGraph V} {g : ℕ → V} (hg : IsRay G g) :
    Tendsto g atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact hg.injective.tendsto_cofinite

/-! ### Walks along sequences -/

/-- The walk `f i, f (i + 1), …, f (i + k)` along a sequence of successively adjacent vertices. -/
def seqWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1)))
    (i : ℕ) : (k : ℕ) → G.Walk (f i) (f (i + k))
  | 0 => SimpleGraph.Walk.nil
  | k + 1 => (seqWalk f hf i k).concat (hf (i + k))

theorem support_seqWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (i k : ℕ) :
    (seqWalk f hf i k).support = (List.range (k + 1)).map fun j => f (i + j) := by
  induction k with
  | zero => simp [seqWalk]
  | succ k ih =>
    rw [seqWalk, SimpleGraph.Walk.support_concat, ih, List.range_succ (n := k + 1),
      List.map_append]
    simp

theorem mem_support_seqWalk_iff {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (i k : ℕ) {v : V} :
    v ∈ (seqWalk f hf i k).support ↔ ∃ j ≤ k, f (i + j) = v := by
  rw [support_seqWalk, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩

theorem length_seqWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (i k : ℕ) : (seqWalk f hf i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqWalk, ih]

theorem darts_seqWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (i k : ℕ) :
    (seqWalk f hf i k).darts.map (·.toProd) =
      (List.range k).map fun j => (f (i + j), f (i + j + 1)) := by
  induction k with
  | zero => simp [seqWalk]
  | succ k ih =>
    rw [seqWalk, SimpleGraph.Walk.darts_concat, List.map_concat, ih, List.range_succ,
      List.map_append, List.concat_eq_append]
    rfl

theorem isPath_seqWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (i k : ℕ)
    (hinj : ∀ a ≤ k, ∀ b ≤ k, f (i + a) = f (i + b) → a = b) : (seqWalk f hf i k).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_seqWalk]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb h
  rw [List.mem_range] at ha hb
  exact hinj a (by omega) b (by omega) h

/-! ### Straight segments -/

theorem adj_add_one_fst (x : ℤ × ℤ) : squareLattice.Adj x (x.1 + 1, x.2) := by
  rw [squareLattice_adj_iff]; omega

theorem adj_add_one_snd (x : ℤ × ℤ) : squareLattice.Adj x (x.1, x.2 + 1) := by
  rw [squareLattice_adj_iff]; omega

/-- The horizontal walk from `(x₁, y)` to `(x₂, y)`. -/
def hWalk (y x₁ x₂ : ℤ) : squareLattice.Walk (x₁, y) (x₂, y) :=
  if h : x₁ ≤ x₂ then
    (seqWalk (fun n : ℕ => (x₁ + n, y)) (fun n => by
      have := adj_add_one_fst ((x₁ + n, y) : ℤ × ℤ); simpa [add_assoc] using this) 0
        (x₂ - x₁).toNat).copy (by simp) (by simp; omega)
  else
    ((seqWalk (fun n : ℕ => (x₂ + n, y)) (fun n => by
      have := adj_add_one_fst ((x₂ + n, y) : ℤ × ℤ); simpa [add_assoc] using this) 0
        (x₁ - x₂).toNat).copy (by simp) (by simp; omega)).reverse

/-- The vertical walk from `(x, y₁)` to `(x, y₂)`. -/
def vWalk (x y₁ y₂ : ℤ) : squareLattice.Walk (x, y₁) (x, y₂) :=
  if h : y₁ ≤ y₂ then
    (seqWalk (fun n : ℕ => (x, y₁ + n)) (fun n => by
      have := adj_add_one_snd ((x, y₁ + n) : ℤ × ℤ); simpa [add_assoc] using this) 0
        (y₂ - y₁).toNat).copy (by simp) (by simp; omega)
  else
    ((seqWalk (fun n : ℕ => (x, y₂ + n)) (fun n => by
      have := adj_add_one_snd ((x, y₂ + n) : ℤ × ℤ); simpa [add_assoc] using this) 0
        (y₁ - y₂).toNat).copy (by simp) (by simp; omega)).reverse

theorem mem_support_hWalk {y x₁ x₂ : ℤ} {v : ℤ × ℤ} (hv : v ∈ (hWalk y x₁ x₂).support) :
    v.2 = y ∧ (x₁ ≤ v.1 ∧ v.1 ≤ x₂ ∨ x₂ ≤ v.1 ∧ v.1 ≤ x₁) := by
  unfold hWalk at hv
  split_ifs at hv with h
  · rw [SimpleGraph.Walk.support_copy, mem_support_seqWalk_iff] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hj' : (j : ℤ) ≤ x₂ - x₁ := by
      have h2 : (j : ℤ) ≤ ((x₂ - x₁).toNat : ℤ) := by exact_mod_cast hj
      rwa [Int.toNat_of_nonneg (by omega)] at h2
    simp only [Nat.zero_add, true_and]
    omega
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy,
      mem_support_seqWalk_iff] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hj' : (j : ℤ) ≤ x₁ - x₂ := by
      have h2 : (j : ℤ) ≤ ((x₁ - x₂).toNat : ℤ) := by exact_mod_cast hj
      rwa [Int.toNat_of_nonneg (by omega)] at h2
    simp only [Nat.zero_add, true_and]
    omega

theorem mem_support_vWalk {x y₁ y₂ : ℤ} {v : ℤ × ℤ} (hv : v ∈ (vWalk x y₁ y₂).support) :
    v.1 = x ∧ (y₁ ≤ v.2 ∧ v.2 ≤ y₂ ∨ y₂ ≤ v.2 ∧ v.2 ≤ y₁) := by
  unfold vWalk at hv
  split_ifs at hv with h
  · rw [SimpleGraph.Walk.support_copy, mem_support_seqWalk_iff] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hj' : (j : ℤ) ≤ y₂ - y₁ := by
      have h2 : (j : ℤ) ≤ ((y₂ - y₁).toNat : ℤ) := by exact_mod_cast hj
      rwa [Int.toNat_of_nonneg (by omega)] at h2
    simp only [Nat.zero_add, true_and]
    omega
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy,
      mem_support_seqWalk_iff] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hj' : (j : ℤ) ≤ y₁ - y₂ := by
      have h2 : (j : ℤ) ≤ ((y₁ - y₂).toNat : ℤ) := by exact_mod_cast hj
      rwa [Int.toNat_of_nonneg (by omega)] at h2
    simp only [Nat.zero_add, true_and]
    omega

/-! ### Directions -/

/-- Index of a unit vector in counterclockwise order: east `0`, north `1`, west `2`, south `3`.
Every other vector also gets `3`; the theorems only evaluate `dirIndex` at differences of
adjacent vertices (adjacency hypotheses in `squareLattice`). -/
def dirIndex (d : ℤ × ℤ) : Fin 4 :=
  if d = (1, 0) then 0 else if d = (0, 1) then 1 else if d = (-1, 0) then 2 else 3

/-- The unit vector with a given counterclockwise index. -/
def unitVec : Fin 4 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- For unit vectors: turning counterclockwise from `a`, one meets `b` strictly before `c`. -/
def CcwSBtw (a b c : ℤ × ℤ) : Prop := sbtw (dirIndex a) (dirIndex b) (dirIndex c)

instance instDecidableFinFourStrictBetween (a b c : Fin 4) : Decidable (sbtw a b c) :=
  decidable_of_iff _ (Fin.sbtw_iff (a := a) (b := b) (c := c)).symm

instance (a b c : ℤ × ℤ) : Decidable (CcwSBtw a b c) :=
  inferInstanceAs (Decidable (sbtw (dirIndex a) (dirIndex b) (dirIndex c)))

theorem dirIndex_unitVec (i : Fin 4) : dirIndex (unitVec i) = i := by
  fin_cases i <;> rfl

theorem unitVec_dirIndex_sub {x y : ℤ × ℤ} (h : squareLattice.Adj x y) :
    unitVec (dirIndex (y - x)) = y - x := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [squareLattice_adj_iff] at h
  simp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [dirIndex, unitVec, Prod.ext_iff]

theorem adj_iff_exists_unitVec {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔ ∃ i : Fin 4, y = x + unitVec i := by
  constructor
  · intro h
    exact ⟨dirIndex (y - x), by rw [unitVec_dirIndex_sub h]; exact (add_sub_cancel x y).symm⟩
  · rintro ⟨i, rfl⟩
    rw [squareLattice_adj_iff]
    fin_cases i <;> simp [unitVec] <;> omega

theorem eq_of_dirIndex_sub_eq {x y y' : ℤ × ℤ} (h : squareLattice.Adj x y)
    (h' : squareLattice.Adj x y') (he : dirIndex (y - x) = dirIndex (y' - x)) : y = y' := by
  have h1 := unitVec_dirIndex_sub h
  have h2 := unitVec_dirIndex_sub h'
  rw [he] at h1
  have : y - x = y' - x := h1.symm.trans h2
  simpa using this

/-! ### Symmetries -/

/-- Rotation by a quarter turn counterclockwise. -/
def rot90 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp

/-- Reflection in the first coordinate axis. -/
def reflect : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp

@[simp] theorem rot90_apply (z : ℤ × ℤ) : rot90 z = (-z.2, z.1) := rfl

@[simp] theorem reflect_apply (z : ℤ × ℤ) : reflect z = (z.1, -z.2) := rfl

theorem rot90_adj_iff {x y : ℤ × ℤ} :
    squareLattice.Adj (rot90 x) (rot90 y) ↔ squareLattice.Adj x y := by
  simp only [squareLattice_adj_iff, rot90_apply]
  omega

theorem reflect_adj_iff {x y : ℤ × ℤ} :
    squareLattice.Adj (reflect x) (reflect y) ↔ squareLattice.Adj x y := by
  simp only [squareLattice_adj_iff, reflect_apply]
  omega

/-- The quarter turn as a graph homomorphism. -/
def rot90Hom : squareLattice →g squareLattice where
  toFun := rot90
  map_rel' h := rot90_adj_iff.2 h

/-- The reflection as a graph homomorphism. -/
def reflectHom : squareLattice →g squareLattice where
  toFun := reflect
  map_rel' h := reflect_adj_iff.2 h

theorem rot90_sub (x y : ℤ × ℤ) : rot90 y - rot90 x = rot90 (y - x) := by
  ext <;> simp only [rot90_apply, Prod.fst_sub, Prod.snd_sub]; omega

theorem reflect_sub (x y : ℤ × ℤ) : reflect y - reflect x = reflect (y - x) := by
  ext <;> simp only [reflect_apply, Prod.fst_sub, Prod.snd_sub]; omega

theorem dirIndex_rot90_sub {x y : ℤ × ℤ} (h : squareLattice.Adj x y) :
    dirIndex (rot90 y - rot90 x) = dirIndex (y - x) + 1 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [squareLattice_adj_iff] at h
  simp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [dirIndex, Prod.ext_iff]

theorem dirIndex_reflect_sub {x y : ℤ × ℤ} (h : squareLattice.Adj x y) :
    dirIndex (reflect y - reflect x) = -dirIndex (y - x) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [squareLattice_adj_iff] at h
  simp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [reflect_apply, neg_add_rev, Int.reduceNeg, Prod.mk_sub_mk, sub_self,
      sub_neg_eq_add, neg_add_cancel_right, add_sub_cancel_left, sub_sub_cancel_left, neg_sub,
      sub_add_cancel] <;> decide

theorem sbtw_add_fin4 (a b c d : Fin 4) : sbtw (a + d) (b + d) (c + d) ↔ sbtw a b c := by
  simp only [Fin.sbtw_iff]; revert a b c d; decide

theorem sbtw_neg_fin4 (a b c : Fin 4) : sbtw (-a) (-b) (-c) ↔ sbtw c b a := by
  simp only [Fin.sbtw_iff]; revert a b c; decide

theorem ccwSBtw_rot90_iff {x a b c : ℤ × ℤ} (ha : squareLattice.Adj x a)
    (hb : squareLattice.Adj x b) (hc : squareLattice.Adj x c) :
    CcwSBtw (rot90 a - rot90 x) (rot90 b - rot90 x) (rot90 c - rot90 x) ↔
      CcwSBtw (a - x) (b - x) (c - x) := by
  simp only [CcwSBtw, dirIndex_rot90_sub ha, dirIndex_rot90_sub hb, dirIndex_rot90_sub hc,
    sbtw_add_fin4]

theorem ccwSBtw_reflect_iff {x a b c : ℤ × ℤ} (ha : squareLattice.Adj x a)
    (hb : squareLattice.Adj x b) (hc : squareLattice.Adj x c) :
    CcwSBtw (reflect a - reflect x) (reflect b - reflect x) (reflect c - reflect x) ↔
      CcwSBtw (c - x) (b - x) (a - x) := by
  simp only [CcwSBtw, dirIndex_reflect_sub ha, dirIndex_reflect_sub hb, dirIndex_reflect_sub hc,
    sbtw_neg_fin4]

/-- Of two distinct directions `a ≠ c` and a third `b` distinct from both, `b` lies strictly
between them on exactly one side. -/
theorem sbtw_or_sbtw_fin4 {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sbtw a b c ∨ sbtw c b a := by
  simp only [Fin.sbtw_iff]; revert a b c; decide

theorem not_sbtw_and_sbtw_fin4 (a b c : Fin 4) : ¬ (sbtw a b c ∧ sbtw c b a) := by
  simp only [Fin.sbtw_iff]; revert a b c; decide

/-! ### Discrete intermediate values -/

/-- Discrete intermediate values: a walk from column `≤ M` to column `≥ M` visits column `M`. -/
theorem exists_mem_support_fst_eq {u v : ℤ × ℤ} (w : squareLattice.Walk u v) {M : ℤ}
    (hu : u.1 ≤ M) (hv : M ≤ v.1) : ∃ x ∈ w.support, x.1 = M := by
  induction w with
  | nil => exact ⟨_, SimpleGraph.Walk.start_mem_support _, le_antisymm hu hv⟩
  | @cons a b c h p ih =>
    by_cases ha : a.1 = M
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, ha⟩
    · have hb : b.1 ≤ M := by rw [squareLattice_adj_iff] at h; omega
      obtain ⟨x, hx, hxM⟩ := ih hb hv
      exact ⟨x, by simp [hx], hxM⟩

theorem exists_mem_support_snd_eq {u v : ℤ × ℤ} (w : squareLattice.Walk u v) {M : ℤ}
    (hu : u.2 ≤ M) (hv : M ≤ v.2) : ∃ x ∈ w.support, x.2 = M := by
  induction w with
  | nil => exact ⟨_, SimpleGraph.Walk.start_mem_support _, le_antisymm hu hv⟩
  | @cons a b c h p ih =>
    by_cases ha : a.2 = M
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, ha⟩
    · have hb : b.2 ≤ M := by rw [squareLattice_adj_iff] at h; omega
      obtain ⟨x, hx, hxM⟩ := ih hb hv
      exact ⟨x, by simp [hx], hxM⟩

/-! ### Connectivity -/

theorem squareLattice_connected : squareLattice.Connected := by
  rw [squareLattice, SimpleGraph.connected_boxProd]
  exact ⟨⟨SimpleGraph.preconnected_hasse_of_succOrder ℤ⟩,
    ⟨SimpleGraph.preconnected_hasse_of_succOrder ℤ⟩⟩

/-- A walk from outside a set to inside it has a last vertex outside before its first vertex
inside: a vertex `y ∉ S`, reached from the start by a walk avoiding `S`, adjacent to some
`b ∈ S`. -/
theorem exists_adj_mem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {z x : V}
    (p : G.Walk z x) (hz : z ∉ S) (hx : x ∈ S) :
    ∃ y b, y ∉ S ∧ b ∈ S ∧ G.Adj y b ∧ ∃ q : G.Walk z y, ∀ v ∈ q.support, v ∉ S := by
  induction p with
  | nil => exact absurd hx hz
  | @cons a b c h p ih =>
    by_cases hb : b ∈ S
    · exact ⟨a, b, hz, hb, h, SimpleGraph.Walk.nil, by simpa using hz⟩
    · obtain ⟨y, b', hy, hb', hyb, q, hq⟩ := ih hb hx
      refine ⟨y, b', hy, hb', hyb, SimpleGraph.Walk.cons h q, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hz
      · exact hq v hv

end AhlbergHoffman.Planar
