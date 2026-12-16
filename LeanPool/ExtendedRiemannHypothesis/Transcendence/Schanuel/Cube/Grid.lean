/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Grid combinatorics for the tensor cube -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped BigOperators

open scoped Classical in
/-- Two-dimensional real Euclidean vectors. -/
abbrev Vec := EuclideanSpace ℝ (Fin 2)

open scoped Classical in
/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n

open scoped Classical in
/-- Closed grid. -/
def box (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := grid ι (n+1)

open scoped Classical in
/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}

open scoped Classical in
@[simp] lemma step_self (i : ι) (k : ℕ) : step i k i = k := ite_eq_left rfl

open scoped Classical in
lemma step_of_ne {j i : ι} (h : j ≠ i) (k : ℕ) : step i k j = 0 := ite_eq_right h

open scoped Classical in
lemma step_le (i : ι) (k : ℕ) (j : ι) : step i k j ≤ k := by
  unfold step; split <;> simp

open scoped Classical in
lemma step_add (i : ι) (k l : ℕ) : step i (k+l) = step i k + step i l := by
  ext j
  by_cases h : j = i <;> simp [step, h]

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

open scoped Classical in
lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]

open scoped Classical in
lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]

open scoped Classical in
lemma zero_grid (hn : 0 < n) : (0 : ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn

open scoped Classical in
lemma grid_nonempty (hn : 0 < n) : (grid ι n).Nonempty := ⟨0, zero_grid hn⟩

open scoped Classical in
lemma zero_box (n : ℕ) : (0 : ι → ℕ) ∈ box ι n := zero_grid n.succ_pos

open scoped Classical in
lemma card_grid (ι : Type) [Fintype ι] (n : ℕ) :
    #(grid ι n) = n ^ Fintype.card ι := by simp [grid]

open scoped Classical in
lemma grid_box (hx : x ∈ grid ι n) : x ∈ box ι n :=
  mem_box.mpr fun i => (mem_grid.mp hx i).le

open scoped Classical in
lemma grid_unit_step (hx : x ∈ grid ι n) (i : ι) : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)

open scoped Classical in
lemma box_add (hx : x ∈ box ι m) (hy : y ∈ box ι n) : x+y ∈ box ι (m+n) :=
  mem_box.mpr fun i => Nat.add_le_add (mem_box.mp hx i) (mem_box.mp hy i)

section Telescoping

open Function

open scoped Classical in
lemma expect_reset (hn : 0 < n) (f : (ι → ℕ) → ℝ) (i : ι) :
    (𝔼 x ∈ grid ι n, f x) = 𝔼 x ∈ grid ι n, 𝔼 k ∈ range n, f (update x i k) := by
  symm
  let σ : (ι → ℕ) × ℕ → _ := fun ⟨x,k⟩ => (update x i k, x i)
  let t := grid ι n ×ˢ range n
  have inv : ∀ a ∈ t, σ (σ a) = a := by
    rintro ⟨x,k⟩ -
    simp [σ]
  have mem : ∀ a ∈ t, σ a ∈ t := by
    simp only [σ, t, Prod.forall, mem_product, mem_grid, mem_range]
    rintro x k ⟨hx,hk⟩
    refine ⟨fun j => ?_, hx _⟩
    by_cases h : j = i
    · simpa [h]
    rw [update_of_ne h]; exact hx j
  rw [← expect_product']
  refine (expect_nbij' (g := fun p => f p.1) σ σ mem mem inv inv (fun _ _ => rfl)).trans ?_
  simp [t, expect_product, expect_const (nonempty_range_iff.mpr hn.ne')]

open scoped Classical in
lemma expect_derivative_bound (hm : 0 < m) (hn : n ≤ 2 * m) (i : ι)
    {f : (ι → ℕ) → ℝ} {C : ℝ} (hf : ∀ x ∈ box ι m, |f x| ≤ C) :
    |𝔼 x ∈ grid ι m, (n:ℝ) * (f x - f (x + step i 1))| ≤ 4*C := by
  have hc := (abs_nonneg _).trans (hf 0 (zero_box _))
  rw [expect_reset hm _ i]
  refine (abs_expect_le ..).trans (expect_le (grid_nonempty hm) fun x hx => ?_)
  have e (k : ℕ) : update x i k + step i 1 = update x i (k+1) := by
    ext j
    by_cases h : j = i
    · simp [h]
    simp [update_of_ne h, step_of_ne h]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' (fun k => f (update x i k))]
  have hx' (k : ℕ) (hk : k ≤ m) : update x i k ∈ box ι m := by
    apply mem_box.mpr
    intro j
    by_cases h : j = i
    · simpa [h]
    rw [update_of_ne h]
    exact (mem_grid.mp hx _).le
  rw [← mul_div_assoc, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*m : ℝ) * (C+C) :=
      mul_le_mul (by exact_mod_cast hn)
        ((abs_sub ..).trans (add_le_add (hf _ (hx' _ (by omega))) (hf _ (hx' _ le_rfl))))
        (by positivity) (by positivity)
    _ = _ := by ring

end Telescoping

section Positions

variable (v : ι → Vec)

open scoped Classical in
/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : Vec := ∑ i, ((x i : ℝ) / n) • v i

open scoped Classical in
/-- Sum of the lengths of the specified displacement directions. -/
def extent : ℝ := ∑ i, ‖v i‖

open scoped Classical in
lemma extent_nonneg : 0 ≤ extent v := sum_nonneg fun _ _ => norm_nonneg _

open scoped Classical in
lemma norm_le_extent (i : ι) : ‖v i‖ ≤ extent v :=
  single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ _)

open scoped Classical in
lemma pos_add (n : ℕ) (x y : ι → ℕ) : pos v n (x+y) = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

open scoped Classical in
lemma pos_step (n : ℕ) (i : ι) (k : ℕ) :
    pos v n (step i k) = ((k:ℝ)/n) • v i := by
  unfold pos
  rw [sum_eq_single i]
  · rw [step_self]
  · intro j _ h
    simp [step_of_ne h]
  · simp

open scoped Classical in
lemma dist_pos_step (n : ℕ) (x : ι → ℕ) (i : ι) (k : ℕ) :
    dist (pos v n x) (pos v n (x + step i k)) = ((k:ℝ)/n) * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg (by positivity)]

open scoped Classical in
lemma norm_pos (hx : x ∈ box ι m) (n : ℕ) :
    ‖pos v n x‖ ≤ ((m : ℝ)/n) * extent v := by
  refine (norm_sum_le ..).trans ?_
  rw [extent, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact mem_box.mp hx i

open scoped Classical in
lemma norm_pos_self (hn : 0 < n) (hx : x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show (n:ℝ) ≠ 0 by positivity] using norm_pos v hx n

open scoped Classical in
lemma dist_pos_add (x : ι → ℕ) (hy : y ∈ box ι m) (n : ℕ) :
    dist (pos v n x) (pos v n (x+y)) ≤ ((m : ℝ)/n) * extent v := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left]
  exact norm_pos v hy n

end Positions

section Cells

variable {b : ℕ}

open scoped Classical in
/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b

open scoped Classical in
lemma cell_box (hb : 0 < b) (hx : x ∈ box ι (n * b)) : cell b x ∈ box ι n :=
  mem_box.mpr fun i => (Nat.div_le_div_right (mem_box.mp hx i)).trans (Nat.mul_div_cancel _ hb).le

open scoped Classical in
omit [Fintype ι] in
lemma cell_step (hb : 0 < b) (x : ι → ℕ) (i : ι) (l : ℕ) :
    cell b (x + step i (l*b)) = cell b x + step i l := by
  ext j
  by_cases h : j = i
  · simp [cell, h, Nat.add_mul_div_right _ _ hb]
  · simp [cell, step_of_ne h]

open scoped Classical in
lemma cell_add (hb : 0 < b) (x : ι → ℕ) (hy : y ∈ box ι b) :
    ∃ z ∈ box ι 1, cell b (x+y) = cell b x + z := by
  have h (i) : cell b x i ≤ cell b (x+y) i := Nat.div_le_div_right (Nat.le_add_right ..)
  refine ⟨cell b (x+y) - cell b x, mem_box.mpr (fun i => ?_), ?_⟩
  · have : cell b (x+y) i ≤ cell b x i + 1 := by
      calc
        _ ≤ (x i + b)/b := Nat.div_le_div_right (Nat.add_le_add_left (mem_box.mp hy i) _)
        _ = _ := Nat.add_div_right _ hb
    simp only [Pi.sub_apply]; omega
  · ext i; exact (Nat.add_sub_of_le (h i)).symm

open scoped Classical in
lemma cell_dist (hb : 0 < b) (v : ι → Vec) (n : ℕ) (x : ι → ℕ) :
    dist (pos v n (cell b x)) (pos v (n*b) x) ≤ (n:ℝ)⁻¹ * extent v := by
  let y : ι → ℕ := fun i => cell b x i * b
  let z : ι → ℕ := fun i => x i % b
  have py : pos v n (cell b x) = pos v (n*b) y := by
    simp [pos, y, mul_div_mul_right _ _ (show (b:ℝ) ≠ 0 by positivity)]
  have hz : z ∈ box ι b := mem_box.mpr fun _ => (Nat.mod_lt _ hb).le
  have e : y+z = x := by
    ext i
    change (x i / b) * b + _ = _
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  rw [py]
  have := dist_pos_add v y hz (n*b)
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self (by positivity), one_div] at this
  exact this

end Cells

/-! ### Parameters for the two meshes -/

open scoped Classical in
/-- A dyadic length. -/
structure Batch where
  /-- Integer scale parameter of the grid batch. -/
  n : ℕ
  pow : ∃ k : ℕ, n = 2^k
  two_le : 2 ≤ n

variable (r b : Batch)

open scoped Classical in
/-- Reciprocal length. -/
def Batch.h : ℝ := (r.n:ℝ)⁻¹

open scoped Classical in
/-- Side in cells for the anchor grid (we allow an extra cell). -/
def Batch.side : ℕ := r.n*r.n

open scoped Classical in
/-- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def N : ℕ := r.side * b.n

open scoped Classical in
/-- Smoothing length (for the lower bound). -/
def L : ℕ := r.n * b.n

open scoped Classical in
/-- Trimmed side, after removing a strip to allow smoothing. -/
def core : ℕ := N r b - L r b

open scoped Classical in
lemma Batch.pos : 0 < r.n := by have := r.two_le; omega

open scoped Classical in
lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos

open scoped Classical in
lemma Batch.one_le : 1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos

open scoped Classical in
lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real

open scoped Classical in
lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le

open scoped Classical in
lemma Batch.side_pos : 0 < r.side := Nat.mul_pos r.pos r.pos

open scoped Classical in
lemma Batch.inv_side : (r.side:ℝ)⁻¹ = r.h^2 := by simp [Batch.side, Batch.h, sq]

open scoped Classical in
lemma Batch.n_mul_h : (r.n:ℝ) * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'

open scoped Classical in
lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos

open scoped Classical in
lemma L_pow : ∃ k : ℕ, L r b = 2^k := by
  obtain ⟨i, hi⟩ := r.pow
  obtain ⟨j, hj⟩ := b.pow
  exact ⟨i+j, by rw [L, hi, hj, pow_add]⟩

open scoped Classical in
lemma L_pos : 0 < L r b := Nat.mul_pos r.pos b.pos

open scoped Classical in
lemma n_le_N : b.n ≤ N r b := Nat.le_mul_of_pos_left _ r.side_pos

open scoped Classical in
lemma twice_L_le : 2 * L r b ≤ N r b := by
  rw [L, N, Batch.side, mul_assoc]
  exact Nat.mul_le_mul_right _ r.two_le

open scoped Classical in
lemma core_le : core r b ≤ N r b := Nat.sub_le ..

open scoped Classical in
lemma core_twice : N r b ≤ 2*core r b := by
  have := twice_L_le r b
  unfold core
  omega

open scoped Classical in
lemma core_pos : 0 < core r b := by
  have := N_pos r b
  have := core_twice r b
  omega

open scoped Classical in
lemma core_L : core r b + L r b = N r b := by
  have := twice_L_le r b
  unfold core; omega

open scoped Classical in
lemma L_div_N : (L r b : ℝ)/(N r b) = r.h := by
  have hn : N r b = r.n * L r b := mul_assoc ..
  rw [hn, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self (by exact_mod_cast (L_pos r b).ne'), one_div]
  rfl

open scoped Classical in
lemma cell_div_N : (b.n:ℝ)/(N r b) = r.h^2 := by
  rw [N, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self b.pos_real.ne', one_div, r.inv_side]

open scoped Classical in
lemma core_div_N : (core r b : ℝ)/(N r b) = 1-r.h := by
  apply eq_sub_of_add_eq
  rw [← L_div_N r b, ← add_div, ← Nat.cast_add, core_L,
    div_self (by exact_mod_cast (N_pos r b).ne')]

open scoped Classical in
/-- Grid batch at the dyadic scale with denominator two to the power k plus one. -/
def Batch.of (k : ℕ) : Batch where
  n := 2^(k+1)
  pow := ⟨k+1, rfl⟩
  two_le := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)

open scoped Classical in
lemma Batch.exists_ge (k : ℕ) : ∃ b : Batch, k ≤ b.n :=
  ⟨of k, le_trans (Nat.le_succ _) (Nat.lt_two_pow_self).le⟩

open Filter Topology

open scoped Classical in
lemma Batch.tendsto_h : Tendsto (fun k => (of k).h) atTop (𝓝 0) := by
  unfold h
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
    (fun k => le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) tendsto_id)

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

open scoped Classical in
/-- Points of the natural-number box with the given side bound. -/
abbrev BP (ι : Type) [Fintype ι] (n : ℕ) := ↥(box ι n)

open scoped Classical in
/-- The all-zero point in the bounded box. -/
def boxZero : BP ι n := ⟨0, zero_box _⟩

open scoped Classical in
instance boxPointNonempty : Nonempty ↥(box ι n) := ⟨boxZero⟩

open scoped Classical in
/-- Use the given point when it belongs to the box and zero otherwise. -/
def clip (n : ℕ) (x : ι → ℕ) : BP ι n :=
  if h : x ∈ box ι n then ⟨x,h⟩ else boxZero

open scoped Classical in
lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp [clip, hx]

open scoped Classical in
@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)

variable (ι)
open scoped Classical in
/-- Coarse cells indexed by points of the batch's side box. -/
abbrev Cell (r : Batch) := BP ι r.side
open scoped Classical in
/-- Corners of the unit grid cell. -/
abbrev Corner := BP ι 1
open scoped Classical in
/-- Boundary indices for anchors and the marked far directions. -/
abbrev Boundary (r : Batch) := BP ι (r.side+1) ⊕ Option ι
open scoped Classical in
/-- Hidden indices in the refined grid box. -/
abbrev Hidden (r b : Batch) := BP ι (N r b)
open scoped Classical in
/-- Interior grid indices of the refined tiling. -/
abbrev Tile (r b : Batch) := ↥(grid ι (N r b))
open scoped Classical in
/-- Sites consisting of boundary indices and hidden refined-grid indices. -/
abbrev Sites (r b : Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}

open scoped Classical in
/-- Boundary anchor at a bounded grid index. -/
def anchor (x : ι → ℕ) : Boundary ι r := .inl (clip _ x)

open scoped Classical in
/-- Boundary marker for the far endpoint in a given direction. -/
def far (i : ι) : Boundary ι r := .inr (some i)

open scoped Classical in
/-- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}

open scoped Classical in
lemma ref_anchor (v : ι → Vec) (hx : x ∈ box ι (r.side + 1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

open scoped Classical in
lemma ref_unit (r) (v : ι → Vec) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simp [pos, refPos]

open scoped Classical in
/-- Legs of the corner label. -/
def pins (c : Cell ι r) (z : Corner ι) : Boundary ι r :=
  anchor r (c.val + z.val)

open scoped Classical in
lemma pins_zero (c : Cell ι r) : pins c boxZero = anchor r c.val := by
  simp [pins, boxZero]

open scoped Classical in
lemma pins_mem (c : Cell ι r) (z : Corner ι) :
    c.val + z.val ∈ box ι (r.side+1) := box_add c.property z.property

open scoped Classical in
lemma cell_plus (c : Cell ι r) : c.val ∈ box ι (r.side+1) :=
  mem_box.mpr fun i => Nat.le_succ_of_le (mem_box.mp c.property i)

open scoped Classical in
lemma ref_pins (v : ι → Vec) (c : Cell ι r) (z : Corner ι) :
    dist (refPos r v (anchor r c.val)) (refPos r v (pins c z)) ≤ r.h^2 * extent v := by
  rw [ref_anchor _ (cell_plus c), pins, ref_anchor _ (pins_mem c z), ← r.inv_side]
  simpa only [Nat.cast_one, one_div] using dist_pos_add v c.val z.property r.side

open scoped Classical in
/-- Index the corner posts and the hidden grid points lying inside a cell. -/
abbrev Posts (b : Batch) (c : Cell ι r) :=
  Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

open scoped Classical in
/-- Legs of a full scaffold label. -/
def span (b) (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl (pins c z)
  | .inr x => .inr x.val

open scoped Classical in
/-- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b :=
  ⟨x.val + step i 1, grid_unit_step x.property i⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube
