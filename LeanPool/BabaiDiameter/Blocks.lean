/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Observations

/-! # The movement-specific matrix after relabelling -/

@[expose] public section

namespace BabaiDiameter

-- HexLastPair.lean
section

namespace Hexagon.Anchor
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s i : ℕ}
    {S : Finset (Perm V)} {R : ℕ}

/-- The matrix given by `WithLp.toLp 2 (fun e => entry (μ e.1) d e.2.1 e.2.2)`. -/
def matrix (μ : Layer V m → Prob V) (s d : ℕ) : Rows (Entry V m s) :=
  WithLp.toLp 2 (fun e => entry (μ e.1) d e.2.1 e.2.2)

theorem as_E (p : Prob V) (d : ℕ) (z t : Tuple V s) :
    entry p d z t = p.E
      (fun g => if onTuple s g z = t then if g.supportFinset.card = d then 1 else 0 else 0) := by
  unfold entry Prob.E
  refine sum_congr rfl fun g _ => ?_
  simp only [cut, mul_ite, mul_one, mul_zero]

theorem entry_moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (d : ℕ) (z t : Tuple V s) :
    entry (moved hi hm μ σ P) d z t = relabel i σ.w (matrix μ s d) (index P, z, t) := by
  rw [as_E, moved_E, relabel, walk_apply]
  refine sum_congr rfl fun h _ => ?_
  change _ = σ.w h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then
        entry (μ Q) d (onTuple s h z) (onTuple s h t) else 0)
  rw [← mul_assoc, mul_one_div, mul_sum]
  refine sum_congr rfl fun Q _ => ?_
  unfold ClassWalk.coeff
  split
  · rw [as_E]
    congr 1
    apply congrArg (μ Q).E
    funext g
    have hsize : (h⁻¹ * g * h).supportFinset.card = g.supportFinset.card := by
      simpa only [inv_inv] using conjugate_size h⁻¹ g
    have he : onTuple s (h⁻¹ * g * h) z = t ↔ onTuple s g (onTuple s h z) = onTuple s h t := by
      rw [← (onTuple s h).injective.eq_iff,← onTuple_mul,← mul_assoc,← mul_assoc,
        mul_inv_cancel, one_mul, onTuple_mul]
    rw [hsize, if_congr he rfl rfl]
  rw [zero_mul, mul_zero]

theorem pair (P : Tuple V i) (p q : Prob V) (hp : p.w 1 ≤ 1 / 2)
    (hn : 1 < Fintype.card V) (hs : width (Fintype.card V) ≤ Fintype.card V)
    (hp' : ∀ g, p.w g ≠ 0 → fixes P g ∧ g ∈ ball S (4 * R))
    (hq' : ∀ g, q.w g ≠ 0 → fixes P g)
    (hsym : ∀ t, fixes P t → ∀ g, q.w (t * g * t⁻¹) = q.w g)
    (hns : ¬ Small S (12 * R))
    (hnum : let n := Fintype.card V
            4 * n * ((n : ℝ) ^ width n * error n ^ 2) ≤ error n ∧ error n < 1)
    (he : ∀ d ≤ Fintype.card V, ∀ z t : Tuple V (width (Fintype.card V)),
      |entry p d z t - entry q d z t| ≤ error (Fintype.card V) ^ 2) :
    Nonempty (Witness S R P) := by
  let n := Fintype.card V
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  let a := (n : ℝ) ^ width n * error n ^ 2
  obtain ⟨d, hd, hdn, hweight⟩ := choose_weight p hn hp
  have hpos : 0 < weight p d := pos_of_mul_pos_right
    (show 0 < (n : ℝ) * weight p d by linarith only [hweight]) hn0.le
  have hc : |weight p d - weight q d| ≤ a := by
    simpa only [mul_one, weight] using test_compare hs (sq_nonneg _) (he d hdn) ∅
      (by simp) (fun _ => 1) (fun _ _ _ => rfl) (by simp)
  obtain ⟨h₁, h₂⟩ := hnum
  change 4 * (n : ℝ) * a ≤ error n at h₁
  have hq : 0 < weight q d := by
    apply pos_of_mul_pos_right _ hn0.le
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hn0.le
    change 1 / 2 ≤ (n : ℝ) * weight p d at hweight
    linarith only [h, h₁, h₂, hweight]
  have hf : 2 * a ≤ error n * weight p d := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    have h := mul_le_mul_of_nonneg_left hweight (show 0 ≤ error n from (exp_pos _).le)
    linarith only [h, h₁]
  have hm : 51 * n < 100 * d := by
    obtain ⟨g, _, hg⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    by_cases he : g.supportFinset.card = d
    · have hb : p.w g ≠ 0 := by simpa [cut, he] using hg
      have hne : g ≠ 1 := by
        intro h
        rw [h] at he
        exact hd.ne ((Perm.card_supportFinset_eq_zero.mpr (rfl : (1 : Perm V) = 1)).symm.trans he)
      by_contra! hle
      exact hns ⟨g, ball_mono (by omega : 4 * R ≤ 12 * R) (hp' g hb).2, hne, by rw [he]; exact hle⟩
    simp [cut, he] at hg
  refine ⟨⟨conditioned p d hpos, conditioned q d hq, d, hm,?_,?_,?_,?_,?_⟩⟩
  · exact fun g hg => (hp' g (conditioned_mem hg).1).2
  · exact fun g hg => ⟨(hp' g (conditioned_mem hg).1).1, (conditioned_mem hg).2⟩
  · exact fun g hg => ⟨hq' g (conditioned_mem hg).1, (conditioned_mem hg).2⟩
  · intro t ht g
    simp only [conditioned, cut, conjugate_size, hsym t ht g]
  · intro U hu f hf' hb
    exact condition_compare hpos hq hc hf f hb
      (test_compare hs (sq_nonneg _) (he d hdn) U hu f hf' hb)

end
end Hexagon.Anchor

end

-- HexLastPath.lean
section

/-! # Alternating two palettes

A vertex of a simple path touches at most one colour in each palette.
At a shared vertex of two paths, at most one colour is unavailable.
The colours are drawn independently only once, for the entire construction.
-/
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
/-- A finite index for the independently sampled routing choices. -/
abbrev Shade := Fin 50000
/-- A routing choice together with its alternating phase. -/
abbrev Colour := Bool × Shade
/-- A permutation assignment to each routing colour. -/
abbrev Board (V : Type) := Colour → Perm V

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The state of a routing path with its used vertices and its trace for each colour. -/
structure Path (V : Type) [Fintype V] [DecidableEq V] where
  /-- The vertices already used by the path. -/
  used : Finset V
  /-- The current endpoint of the path. -/
  x : V
  /-- The phase used to select the colour of the next routing step. -/
  phase : Bool
  /-- The trace already prescribed for each routing colour. -/
  seen : Colour → Trace V

namespace Path

/-- A one-vertex path with empty traces and initial phase. -/
def start (x : V) : Path V := ⟨{x}, x, false, fun _ => Trace.nil V⟩

/-- Extend the path, adding its new vertex and updating the selected colour trace. -/
def next (B : Path V) (j : Shade) (y : V) : Path V :=
  let c := (B.phase, j)
  ⟨insert y B.used, y,!B.phase,
    fun k => if k = c then (B.seen c).push B.x y else B.seen k⟩

/-- The bounded-use and trace invariants for an admissible routing path. -/
structure Ok (B : Path V) (X : Finset V) (L : ℝ) : Prop where
  mem : B.x ∈ B.used
  sub : B.used ⊆ X
  len : (B.used.card : ℝ) ≤ L
  small : ∀ c, (B.seen c).seen ⊆ B.used
  fresh : ∀ j, B.x ∉ (B.seen (B.phase, j)).seen
  uniq : ∀ a x, ∃ j₀ : Shade, ∀ j, x ∈ (B.seen (a, j)).seen → j = j₀

variable {X : Finset V} {L : ℝ} {B : Path V}

theorem initial {x : V} (hx : x ∈ X) {l : ℝ} (hl : 1 ≤ l) : (start x).Ok X l := by
  refine ⟨by simp [start], by simpa [start] using hx, by simpa [start] using hl,?_,?_,?_⟩
  · simp [start, Trace.nil]
  · simp [start, Trace.nil]
  · intro _ _
    exact ⟨0, by simp [start, Trace.nil]⟩

theorem Ok.next (h : B.Ok X L) (j : Shade) {y : V} (hy : y ∈ X \ B.used) :
    (B.next j y).Ok X (L + 1) := by
  obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
  let c := (B.phase, j)
  refine ⟨mem_insert_self _ _, insert_subset hy h.sub,?_,?_,?_,?_⟩
  · change ((insert y B.used).card : ℝ) ≤ _
    rw [card_insert_of_notMem hny, Nat.cast_add, Nat.cast_one]
    exact add_le_add h.len le_rfl
  · intro k z hz
    by_cases hk : k = c
    · subst k
      change z ∈ (if c = c then (B.seen c).push B.x y else B.seen c).seen at hz
      rw [ite_eq_left rfl] at hz
      obtain rfl|hz := mem_insert.mp hz
      · exact mem_insert_of_mem h.mem
      obtain rfl|hz := mem_insert.mp hz
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (h.small c hz)
    · change k ≠ (B.phase, j) at hk
      exact mem_insert_of_mem (h.small k (by simpa only [Path.next, ite_eq_right hk] using hz))
  · intro k
    have he : (!B.phase, k) ≠ c := by simp [c]
    change (!B.phase, k) ≠ (B.phase, j) at he
    simpa only [Path.next, ite_eq_right he] using
      (show y ∉ (B.seen (!B.phase, k)).seen from fun hh => hny (h.small _ hh))
  intro a z
  obtain ⟨t, ht⟩ := h.uniq a z
  by_cases he : z = B.x ∨ z = y
  · by_cases ha : a = B.phase
    · subst a
      refine ⟨j, fun k hk => ?_⟩
      by_contra hne
      have hc : (B.phase, k) ≠ c := by simp [c, hne]
      change (B.phase, k) ≠ (B.phase, j) at hc
      have hz : z ∈ (B.seen (B.phase, k)).seen := by
        simpa only [Path.next, ite_eq_right hc] using hk
      rcases he with rfl|rfl
      · exact h.fresh k hz
      · exact hny (h.small _ hz)
    · refine ⟨t, fun k hk => ht k ?_⟩
      have hc : (a, k) ≠ c := by simp [c, ha]
      change (a, k) ≠ (B.phase, j) at hc
      simpa only [Path.next, ite_eq_right hc] using hk
  · refine ⟨t, fun k hk => ht k ?_⟩
    simp only [Path.next] at hk
    split at hk
    · rename_i hc
      rw [hc]
      simpa [Trace.push, (not_or.mp he).1, (not_or.mp he).2] using hk
    · exact hk

/-- The combined restrictions placed on one colour by two routing paths. -/
def cell (A B : Path V) (c : Colour) := (A.seen c).both (B.seen c)
/-- The product weight of a board subject to the traces of two paths. -/
def dens (p : Prob V) (A B : Path V) (b : Board V) :=
  ∏ c, p.w (b c) * (A.cell B c).test (b c)
/-- The total board weight satisfying the two routing traces. -/
def mass (p : Prob V) (A B : Path V) := ∑ b, dens p A B b

theorem dens_nn (p : Prob V) (A B : Path V) (b : Board V) :
    0 ≤ dens p A B b :=
  prod_nonneg fun c _ => mul_nonneg (p.nonneg _) ((A.cell B c).nn _)

theorem mass_nn (p : Prob V) (A B : Path V) : 0 ≤ mass p A B :=
  sum_nonneg fun b _ => dens_nn p A B b

theorem mass_eq (p : Prob V) (A B : Path V) :
    mass p A B = ∏ c, (A.cell B c).val p :=
  (Fintype.prod_sum (κ := fun _ : Colour => Perm V)
    (fun c g => p.w g * (A.cell B c).test g)).symm

theorem mass_start (p : Prob V) (x : V) : mass p (start x) (start x) = 1 := by
  rw [mass_eq]
  simp [cell, start, Trace.val, Trace.nil, Trace.both, Prob.E_const]

theorem dens_next (p : Prob V) (A B : Path V) (j : Shade) (y : V) (b : Board V) :
    dens p A (B.next j y) b = if b (B.phase, j) B.x = y then dens p A B b else 0 := by
  let c := (B.phase, j)
  split
  · rename_i he
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k = c
    · subst k
      simp [cell, next, Trace.both, Trace.push, c, he]
    change k ≠ (B.phase, j) at hk
    simp only [cell, next, ite_eq_right hk, Trace.both]
  · rename_i he
    apply prod_eq_zero (mem_univ c)
    simp [cell, next, c, Trace.both, Trace.push, he]

theorem dens_swap (p : Prob V) (A B : Path V) (b : Board V) :
    dens p A B b = dens p B A b := by
  refine prod_congr rfl fun k _ => ?_
  change _ * ((A.seen k).test _ * (B.seen k).test _) =
    _ * ((B.seen k).test _ * (A.seen k).test _)
  rw [mul_comm ((A.seen k).test _)]

theorem mass_next (p : Prob V) (A B : Path V) (j : Shade) :
    let c := (B.phase, j)
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ mass p A B = a * (A.cell B c).val p ∧
      ∀ y, mass p A (B.next j y) = a * ((A.cell B c).push B.x y).val p := by
  intro c
  let a := ∏ k ∈ univ.erase c, (A.cell B k).val p
  refine ⟨a, prod_nonneg (fun k _ => (A.cell B k).pos _),?_,?_,?_⟩
  · exact prod_le_one₀ (fun k _ => (A.cell B k).pos _) (fun k _ => (A.cell B k).bound _)
  · rw [mass_eq]
    exact (prod_erase_mul _ _ (mem_univ c)).symm
  intro y
  rw [mass_eq,← prod_erase_mul _ _ (mem_univ c)]
  refine congrArg₂ (fun a b : ℝ => a * b) ?_ ?_
  · refine prod_congr rfl fun k hk => ?_
    have h : k ≠ c := (mem_erase.mp hk).1
    change k ≠ (B.phase, j) at h
    simp only [cell, next, ite_eq_right h]
  · unfold Trace.val Prob.E
    refine sum_congr rfl fun g _ => ?_
    simp [cell, next, c, Trace.push, Trace.both, mul_ite]

end Path
end
end Hexagon.Route

/-! # Integrating a continuation over the exposed arrows

The same expectation can score a terminal vertex, the total
surviving mass, and two paths with a common terminal vertex.
-/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The travel data in the path construction. -/
def travel (X : Finset V) (a : ℝ) (b : Board V) (f : V → ℝ) : ℕ → Path V → ℝ
  | 0, B => f B.x
  | r + 1, B => a * ∑ j : Shade, ∑ y ∈ X \ B.used,
      if b (B.phase, j) B.x = y then travel X a b f r (B.next j y) else 0

/-- The sum over `b` of `dens p A B b * travel X a b (f b) r B`. -/
def run (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V)
    (r : ℕ) (f : Board V → V → ℝ) :=
  ∑ b, dens p A B b * travel X a b (f b) r B

/-- The total given by `travel X a b (fun _ => 1) r B`. -/
def total (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V) :=
  travel X a b (fun _ => 1) r B

/-- The row given by `travel X a b (fun z => if z = v then 1 else 0) r B`. -/
def row (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V) (v : V) :=
  travel X a b (fun z => if z = v then 1 else 0) r B

theorem run_succ (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V)
    (r : ℕ) (f : Board V → V → ℝ) :
    run p X a A B (r + 1) f = a * ∑ j : Shade, ∑ y ∈ X \ B.used,
      run p X a A (B.next j y) r f := by
  unfold run
  simp only [travel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  rw [dens_next]
  split <;> ring

theorem run_zero (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V) (f : V → ℝ) :
    run p X a A B 0 (fun _ => f) = mass p A B * f B.x := by
  simp only [run, travel, mass, sum_mul]

theorem travel_apply (X : Finset V) (a : ℝ) (b : Board V) (B : Path V)
    (r : ℕ) (f : V → ℝ) :
    travel X a b f r B = ∑ z, row X a b r B z * f z := by
  induction r generalizing B with
  | zero => simp [row, travel]
  | succ r ih =>
    simp only [row, travel, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : b (B.phase, j) B.x = y
    · simp only [he,↓reduceIte,← mul_sum]
      exact congrArg (a * ·) (ih _)
    · simp [he]

theorem row_sum (X : Finset V) (a : ℝ) (b : Board V) (B : Path V) (r : ℕ) :
    ∑ z, row X a b r B z = total X a b r B := by
  simpa only [total, mul_one] using
    (travel_apply X a b B r (fun _ => 1)).symm

theorem both (p : Prob V) (X : Finset V) (a l : ℝ) (A B : Path V) (r : ℕ) :
    run p X a A B 0 (fun b y => travel X a b (fun z => 1 + if z = y then l else 0) r A) =
      run p X a B A r (fun _ z => 1 + if z = B.x then l else 0) := by
  unfold run
  refine sum_congr rfl fun b _ => ?_
  simp only [travel, dens_swap p A B]

theorem paired (p : Prob V) (X : Finset V) (a l : ℝ) (B : Path V) (r : ℕ) :
    run p X a B B r (fun b y => travel X a b (fun z => 1 + if z = y then l else 0) r B) =
      ∑ b, dens p B B b *
        ((total X a b r B) ^ 2 + l * ∑ z, (row X a b r B z) ^ 2) := by
  unfold run
  refine sum_congr rfl fun b _ => congrArg (fun z => dens p B B b * z) ?_
  let t := total X a b r B
  let f := row X a b r B
  have he (y) : travel X a b (fun z => 1 + if z = y then l else 0) r B = t + f y * l := by
    rw [travel_apply]
    simp only [mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
      mem_univ,↓reduceIte, row_sum]
    rfl
  rw [travel_apply]
  simp only [he, mul_add, sum_add_distrib,← sum_mul, row_sum]
  change t * t + (∑ z, f z * (f z * l)) = t ^ 2 + l * ∑ z, (f z) ^ 2
  rw [pow_two, mul_sum]
  exact congrArg (t * t + ·) (sum_congr rfl fun z _ => by ring)

end
end Hexagon.Route.Path

end

-- HexLastPrice.lean
section

/-! # Costs for a walk with two alternating palettes -/
namespace Hexagon.Route
open Real Anchor
noncomputable section

/-- The costs data used by `Route`, carrying `L`, `r`, `u`, `bonus`, `toll`. -/
structure Costs (n : ℕ) (N : ℝ) where
  /-- The `L` component of `Costs`, of type `ℝ`. -/
  L : ℝ
  /-- The `r` component of `Costs`, of type `ℕ`. -/
  r : ℕ
  /-- The `u` component of `Costs`, of type `ℝ`. -/
  u : ℝ
  /-- The bonus component of `Costs`, of type `ℝ`. -/
  bonus : ℝ
  /-- The toll component of `Costs`, of type `ℕ → ℝ`. -/
  toll : ℕ → ℝ
  log_eq : L = log n
  large : 10 ^ 16 ≤ L
  len : (r : ℝ) + 1 ≤ 2 * L
  size : 100 * L ≤ N
  u_pos : 0 < u
  u_small : u ≤ 1 / 10 ^ 6
  charge : (r : ℝ) * u ≤ 1 / 10 ^ 6
  scaled : u * N = 100 * L
  fine : ∀ j, 20 * N * error n + 2 * N * toll j ≤ u * toll (j + 1)
  toll_nn : ∀ j, 0 ≤ toll j
  small : toll (2 * r) ≤ 1 / 10 ^ 6
  start : 0 < bonus
  payment : u * bonus ≤ 1 / 10 ^ 6
  decay : bonus * (1 / 10) ^ r ≤ 1 / 10 ^ 6
  count : 4 * N ≤ (log n) ^ 2 * bonus

variable {n : ℕ} {N : ℝ}

theorem costs (hn : 0 < (n : ℝ)) (hbig : 10 ^ 16 ≤ log n)
    (hN : (n : ℝ) ≤ 2 * N) (hu : N ≤ n) : Nonempty (Costs n N) := by
  let L := log n
  change 10 ^ 16 ≤ L at hbig
  have hl : 0 < L := by linarith only [hbig]
  have hp : 0 < N := by linarith only [hn, hN]
  have hn' : 100 ≤ (n : ℝ) := by
    have h : L ≤ (n : ℝ)-1 := log_le_sub_one_of_pos hn
    linarith only [h, hbig]
  have hh : 10 ^ 14 * L ^ 2 ≤ N := by
    have hx : (L / 4) ^ 4 ≤ (n : ℝ) := calc
      _ ≤ exp (L / 4) ^ 4 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (L / 4)]) _
      _ = _ := by
        have hscale : (↑(4 : ℕ) : ℝ) * (L / 4) = log n := by
          unfold L
          push_cast
          ring
        rw [← exp_natCast_mul, hscale, exp_log hn]
    linarith only [hx, hN, mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hbig 2) (sq_nonneg L), sq_nonneg L]
  have hsq : L ≤ L ^ 2 := by nlinarith only [hbig]
  let r := ⌈L⌉₊
  let u := 100 * L / N
  let v := N / (10 ^ 8 * L)
  let t (j : ℕ) := ((n : ℝ) ^ 3) ^ j * error n
  have hr : L ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) + 1 ≤ 2 * L := by
    have h : (r : ℝ) < L + 1 := Nat.ceil_lt_add_one hl.le
    linarith only [h, hbig]
  have he : u * N = 100 * L := div_mul_cancel₀ _ hp.ne'
  have h0 : 0 < u := by unfold u; positivity
  have h1 : u ≤ 1 / 10 ^ 6 := (mul_le_mul_iff_left₀ hp).mp (by linarith only [hh, he, hsq, hl])
  have ht (j : ℕ) : error n ≤ t j := le_mul_of_one_le_left (exp_pos _).le
    (one_le_pow₀ (one_le_pow₀ (by linarith only [hn'] : 1 ≤ (n : ℝ))))
  have ht0 (j : ℕ) : 0 ≤ t j := (exp_pos _).le.trans (ht j)
  refine ⟨⟨L, r, u, v, t, rfl, hbig, hr', by linarith only [hh, hsq, hl], h0, h1,?_, he,?_, ht0,?_,
    by unfold v; positivity,?_,?_,?_⟩⟩
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_assoc, he]
    linarith only [hh, mul_le_mul_of_nonneg_right hr' hl.le, hl, sq_nonneg L]
  · intro j
    have hnu : 1 ≤ u * n := by linarith only [he, mul_le_mul_of_nonneg_left hu h0.le, hbig]
    have h2 : 22 * N ≤ u * (n : ℝ) ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right hnu (by positivity : 0 ≤ (n : ℝ) ^ 2),
        mul_le_mul_of_nonneg_right hn' hn.le, hu, hn]
    rw [show t (j + 1) = (n : ℝ) ^ 3 * t j by unfold t; rw [pow_succ]; ring]
    linarith only [mul_le_mul_of_nonneg_right h2 (ht0 j), mul_le_mul_of_nonneg_left (ht j) hp.le]
  · have hx : t (2 * r) = exp (L * 3 * (2 * r)-1000 * L ^ 2) := by
      unfold t error
      rw [exp_sub, show L * 3 * (2 * r) = ((↑(2 * r : ℕ) : ℝ)) * ((↑(3 : ℕ) : ℝ) * log n) by
        unfold L; push_cast; ring,
        exp_natCast_mul, exp_natCast_mul, exp_log hn, neg_mul, exp_neg, div_eq_mul_inv]
    rw [hx]
    let z := L * 3 * (2 * r)-1000 * L ^ 2
    have hz : z ≤ -10 ^ 6 := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_right hr' hl.le, hsq, hbig]
    rw [show L * 3 * (2 * r)-1000 * L ^ 2 = -(-z) by unfold z; ring, exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hz, add_one_le_exp (-z)])
  · unfold v
    rw [← mul_div_assoc, he, div_le_iff₀ (by positivity)]
    linarith only [hl]
  · have hx : (1 / 10 : ℝ) ^ r ≤ 1 / (n : ℝ) := by
      calc
        _ ≤ exp (-1) ^ r := pow_le_pow_left₀ (by norm_num) (by
          rw [exp_neg,← one_div]
          exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_three])) _
        _ ≤ exp (-L) := by rw [← exp_natCast_mul, exp_le_exp]; linarith only [hr]
        _ = _ := by rw [exp_neg, exp_log hn, one_div]
    have hv : v ≤ (n : ℝ) / 10 ^ 6 :=
      (div_le_div_of_nonneg_left hp.le (by norm_num)
        (by linarith only [hbig] : (10 : ℝ) ^ 6 ≤ 10 ^ 8 * L)).trans
        (div_le_div_of_nonneg_right hu (by norm_num))
    exact (mul_le_mul hv hx (by positivity) (by positivity)).trans_eq (by field_simp)
  · change 4 * N ≤ L ^ 2 * (N / (10 ^ 8 * L))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbig (mul_pos hp hl).le, mul_pos hp hl]

namespace Costs
variable (c : Costs n N)

/-- The a given by `1 + 3 * j * c.u + 3 / 10 ^ 6 * (1 - (1 / 10) ^ j)`. -/
def a (j : ℕ) : ℝ := 1 + 3 * j * c.u + 3 / 10 ^ 6 * (1 - (1 / 10) ^ j)
/-- The b given by `1 / 10000 + c.bonus * (1 / 10) ^ j`. -/
def b (j : ℕ) : ℝ := 1 / 10000 + c.bonus * (1 / 10) ^ j
/-- The up given by `1 + 2 * j * c.u`. -/
def up (j : ℕ) : ℝ := 1 + 2 * j * c.u
/-- The down given by `1 - j * c.u`. -/
def down (j : ℕ) : ℝ := 1 - j * c.u

theorem power (j : ℕ) : 0 ≤ (1 / 10 : ℝ) ^ j ∧ (1 / 10 : ℝ) ^ j ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem pos (j : ℕ) : 1 ≤ c.a j ∧ 0 ≤ c.b j ∧ 0 ≤ c.up j := by
  have hu := c.u_pos
  have hv := c.start
  unfold a b up
  exact ⟨by linarith only [(power j).2, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hu.le],
    by positivity, by positivity⟩

theorem limits (j : ℕ) (hj : j ≤ c.r) :
    c.a j ≤ 1 + 1 / 100000 ∧ c.up j ≤ 1 + 1 / 100000 ∧ 1-1 / 100000 ≤ c.down j := by
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) c.u_pos.le).trans c.charge
  unfold a up down
  constructor
  · linarith only [h, (power j).1]
  constructor <;> linarith only [h]

theorem recurrence (j : ℕ) (hj : j ≤ c.r) :
    c.a j * (1 + c.u) + c.b j * c.u ≤ c.a (j + 1) ∧
    (c.a j + c.b j) * (2 / 50000) ≤ c.b (j + 1) ∧
    (1 + c.u) * c.up j ≤ c.up (j + 1) ∧
    c.down (j + 1) ≤ (1-c.u) * c.down j := by
  have hu := c.u_pos
  obtain ⟨ha, hb, _⟩ := c.limits j hj
  have hv := c.start
  have ht := (power j).1
  refine ⟨?_,?_,?_,?_⟩
  · have hx := mul_le_mul_of_nonneg_right ha hu.le
    have hy := mul_le_mul_of_nonneg_right c.payment ht
    have hz : c.a (j + 1) = c.a j + 3 * c.u + 27 / 10 ^ 7 * (1 / 10) ^ j := by
      unfold a
      rw [Nat.cast_succ, pow_succ]
      ring
    rw [hz]
    unfold b
    linarith only [hx, hy, ht, hu]
  · unfold b
    rw [pow_succ]
    linarith only [ha, mul_nonneg hv.le ht]
  · have he : c.up (j + 1) = c.up j + 2 * c.u := by unfold up; rw [Nat.cast_succ]; ring
    linarith only [he, mul_le_mul_of_nonneg_left hb hu.le, hu]
  · unfold down
    rw [Nat.cast_succ]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg c.u)]

theorem combined : (c.a c.r + c.b c.r) * c.up c.r * (1 + c.toll (2 * c.r)) ≤ 1 + 1 / 1000 ∧
    1-1 / 1000 ≤ c.down c.r * (1-c.toll (2 * c.r)) := by
  obtain ⟨ha, hb, hc⟩ := c.limits c.r le_rfl
  have hx : c.a c.r + c.b c.r ≤ 1 + 1 / 1000 / 2 := by unfold b; linarith only [ha, c.decay]
  have hy : 1 + c.toll (2 * c.r) ≤ 1 + 1 / 10 ^ 6 := by linarith only [c.small]
  have hz : 1-1 / 10 ^ 6 ≤ 1-c.toll (2 * c.r) := by linarith only [c.small]
  have hp := (c.pos c.r).2.2
  have ht := c.toll_nn (2 * c.r)
  constructor
  · exact (mul_le_mul (mul_le_mul hx hb hp (by norm_num)) hy (by positivity) (by norm_num)).trans
      (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hc hz (by norm_num) (by linarith only [hc]))

end Costs
end
end Hexagon.Route

end

-- HexLastSeven.lean
section

/-! # Random short words fixing a prefix

The retained law matches all local tests on almost every prefix.
Conditioning on one movement count costs at most a factor 4n in
accuracy and gives the model and the actual word the same speed. -/
namespace Hexagon.Anchor
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Induct Sixteen
noncomputable section

theorem seven : LemmaSeven := by
  intro V _ _ S n h R _ ht hr hns i hi
  let L := log n
  let T := exponent S R
  let D := mark n
  let s := width n
  let m := ⌊T-1⌋₊
  have hn : 1 < n := lt_of_lt_of_le (by decide) h.nine_le
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hbig := long_log hl h.logs
  have hs : (s : ℝ) ≤ 11 * L :=
    (Nat.ceil_lt_add_one (show 0 ≤ 10 * L by positivity)).le.trans (by linarith only [hL])
  obtain ⟨hlog, hpow⟩ := Last.threshold hL ht
  have h3 : L ^ 3 ≤ T := (pow_le_pow_right₀
      (by linarith only [hL] : 1 ≤ L) (by decide : 3 ≤ 4)).trans hpow
  obtain ⟨him, hmp, hgap⟩ := gap hbig h3 hlog (rfl : m = ⌊T-1⌋₊) hi
  have hmt : (m : ℝ) ≤ T-1 := Nat.floor_le (by
    linarith only [h3, pow_le_pow_left₀ (by norm_num) hL 3])
  have hmn : m ≤ n := Nat.cast_le.mp
    ((hmt.trans (sub_le_self _ zero_le_one)).trans (exp_upper S R h.nine_le))
  have hdn : D ≤ n := (mark_bounds h).2.2.1
  obtain ⟨hsd, hdec⟩ := decay hbig hs (show L ^ 4 ≤ (D : ℝ) from Nat.le_ceil _) hmp hgap
  obtain ⟨hcost, hcost'⟩ := costs hp hbig hs (by positivity) hdec
  obtain ⟨σ, hσ, hinv, hmix⟩ := hr
  let μ := (kernel S R : Layer V m → Prob V)
  let A := matrix μ s
  have ha (d : ℕ) (e : Entry V m s) : |A d e| ≤ 1 := entry_le (μ e.1) d e.2.1 e.2.2
  obtain ⟨G, hG, he⟩ := concentration him hmn hsd hdn σ hinv hmix A ha (error n)
    (error n ^ 2) (pow_pos (exp_pos _) _) hcost
  refine ⟨G, hG, fun P hP => ?_⟩
  let p := moved him hmn μ σ P
  let q := moved him hmn μ (Prob.unif V) P
  have hp1 : p.w 1 ≤ 1 / 2 := by
    refine (moved_one (S:=S) (R:=R) him hmn σ P hn).trans ?_
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 ≤ (n : ℝ) := by linarith only [hn']
    have hx := rpow_le_rpow_of_exponent_le h₁ (show (m : ℝ)-T ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hx
    exact hx.trans (one_div_le_one_div_of_le (by norm_num) hn')
  refine pair P p q hp1 hn (by change s ≤ n; omega) ?_ ?_
    (moved_symm him hmn μ P) hns hcost' ?_
  · intro g hg
    have hx := moved_mem (R:=R) him hmn h.symm σ P g hg
    exact ⟨hx.1, hx.2 hσ⟩
  · exact fun g hg => (moved_mem (R:=R) him hmn h.symm (Prob.unif V) P g hg).1
  · intro d hd z t
    unfold p q
    rw [entry_moved, entry_moved]
    exact he P hP d hd z t

end
end Hexagon.Anchor

end

-- HexLastTall.lean
section

/-! # Growth from a large fixed set

The gain is quadratic in log log n. The lower bound on the degree
of a possible recursive call need only be linear in log log n. -/
namespace Hexagon.Early
open Induct Real Equiv Finset WordBall Sixteen LowDegree BoundaryDecay
noncomputable section

/-- The cap given by `exp ((log L) ^ 2)`. -/
def cap (L : ℝ) := exp ((log L) ^ 2)

theorem logs_small {L : ℝ} (hl : 0 < L) (ha : 100000 ≤ log L) :
    10 ^ 8 * (log L) ^ 2 ≤ L := by
  let a := log L
  change 100000 ≤ a at ha
  have hp : 0 < a := by linarith only [ha]
  calc
    _ ≤ (a / 6) ^ 6 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 4) (sq_nonneg a)
      change 10 ^ 8 * a ^ 2 ≤ _
      linarith only [h, sq_nonneg a]
    _ ≤ exp (a / 6) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (a /
      6)]) _
    _ = L := by
      have hscale : (↑(6 : ℕ) : ℝ) * (a / 6) = log L := by
        unfold a
        push_cast
        ring
      rw [← exp_natCast_mul, hscale, exp_log hl]

theorem logs_le {L : ℝ} (hl : 0 < L) (ha : 100000 ≤ log L) :
    (log L) ^ 2 ≤ L := by
  linarith only [logs_small hl ha, sq_nonneg (log L)]

theorem cap_bounds (n : ℕ) (hn : 0 < (n : ℝ)) (hl : 0 < log n) (ha : 100000 ≤ log (log n)) :
    log n ^ 20 ≤ cap (log n) ∧ cap (log n) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) := by
  unfold cap
  constructor
  · rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_ofNat]
    nlinarith only [ha]
  rw [rpow_def_of_pos hn, exp_le_exp]
  linarith only [logs_small hl ha, hl]

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W D : ℕ} {H : ℝ}

/-- The few data in the early construction. -/
def Few (S : Finset (Perm V)) (W : ℕ) :=
  let L := log (Fintype.card V)
  ∀ g ∈ ball S (rad W L 32), g ≠ 1 → ((fixed g).card : ℝ) ≤ cap L

theorem max_fixed (h : ¬ Few S W) (hc : Capped S (rad W (log (Fintype.card V)) 32)) :
    let n := Fintype.card V
    let L := log n
    ∃ w ∈ ball S (rad W L 32), cap L ≤ ((fixed w).card : ℝ) ∧
      ((fixed w).card : ℝ) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) ∧
      ∀ g ∈ ball S (rad W L 32), g ≠ 1 → ((fixed g).card : ℝ) ≤ (fixed w).card := by
  classical
  intro n L
  change ¬ (∀ g ∈ ball S (rad W L 32), g ≠ 1 → ((fixed g).card : ℝ) ≤ cap L) at h
  push Not at h
  obtain ⟨g, hg, he, hg'⟩ := h
  let E := (ball S (rad W L 32)).erase 1
  have hm : g ∈ E := mem_erase.mpr ⟨he, hg⟩
  obtain ⟨w, hw, hmax⟩ := E.exists_max_image (fun y => ((fixed y).card : ℝ)) ⟨g, hm⟩
  obtain ⟨hne, hb⟩ := mem_erase.mp hw
  exact ⟨w, hb, hg'.le.trans (hmax g hm), hc _ hb hne,
    fun y hy hne' => hmax y (mem_erase.mpr ⟨hne', hy⟩)⟩

theorem two_rad (W : ℕ) {L : ℝ} (hl : 100000000 ≤ L) {a : ℕ} (ha : 0 < a) :
    2 * W ≤ rad W L a := by
  simpa only [rad, pow_zero, mul_one] using rad_factor W hl (by decide : 2 ≤ 100000000) ha

theorem tall (h : Frame S) (hH : 10 ^ 30 ≤ H) (hT : H * log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ 5 * log (Fintype.card V) ^ 4)
    (hno : NoSmall S (rad W (log (Fintype.card V)) 100))
    (hr : Sixteen.Ready S (rad W (log (Fintype.card V)) 10) ⌊(1 - eta) * exponent S W⌋₊)
    (hc : ¬ Few S W) :
    let n := Fintype.card V
    let L := log n
    (1 / 10 ^ 22) * (log L * log L) ≤ (log (exponent S (rad W L 100))-log (exponent S W)) * L ∨
      Child S (rad W L 40) H (19 * log L) := by
  intro n L
  let T := exponent S W
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hl : 0 < L := h.pos
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 9).trans_le h.nine_le)
  have hb : 10 ^ 30 * L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  have hp : 0 < T := by linarith only [hb, hl]
  have hsm : log L * log L ≤ L := by rw [← sq]; exact logs_le hl ha
  have hnn : 0 ≤ log L * log L := by rw [← sq]; exact sq_nonneg _
  have child {x : ℝ} (hx : 19 * log L ≤ x) (hd : Child S (rad W L 40) H x) :
      Child S (rad W L 40) H (19 * log L) := by
    obtain ⟨Y, P, hy, hy', hlo, hh⟩ := hd
    exact ⟨Y, P, hy, hy', hx.trans hlo, hh⟩
  by_cases hcap : Capped S (rad W L 32)
  swap
  · rcases high_growth h.symm hL hH hT (ht.trans (threshold n hL).2.1) hno hr hcap with hu|hd
    · left
      apply log_gap hl hp hnn hsm
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hl.le)
      linarith only [mul_le_mul_of_nonneg_left hsm hp.le]
    · exact Or.inr (child (threshold n hL).2.2 hd)
  obtain ⟨w, hw, hlo, hup, hf⟩ := max_fixed hc hcap
  let F : ℝ := (fixed w).card
  have hF : L ^ 20 ≤ F := (cap_bounds n hn hl ha).1.trans hlo
  have hb' : 100000 * L ≤ T := by linarith only [hb, hl]
  obtain ⟨_, hk, hu, hloss, _⟩ := first_sizes n T F hL hb ht hF hup
  obtain ⟨σ, hσ, hi, hmix⟩ := hr
  obtain ⟨R, u, hR, hus, hmin⟩ := lemma_ten_one h.symm (narrow hno (rad_base W _ hL)) hL hb' ht
    rfl hF hup (fun g hg => hf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hg)) hσ hi hmix
  have hu' := first_radius hL (by norm_num : (1010 : ℝ) ≤ 10 ^ 7) (by decide : 5 ≤ 6) hR
  have hlog : (log L) ^ 2 ≤ log F := (le_log_iff_exp_le ((exp_pos _).trans_le hlo)).mpr hlo
  have hlow : 19 * log L ≤ (log L) ^ 2 / 2 := by nlinarith only [ha]
  have hlow' : (log L) ^ 2 / 2 ≤ (9999 / 10000 : ℝ) * log F := by
    linarith only [hlog, sq_nonneg (log L)]
  rcases many_fixed h.symm w (ball_mono (rad_mono W hL (by decide : 32 ≤ 40)) hw)
      hL hH hT (by linarith only [hlow, ha] : 10 ≤ (log L) ^ 2 / 2) hlow' hup hk hu hloss
      (by
        intro p q
        obtain ⟨g, hg, hpq⟩ := reach_mass hus hmin p q
        exact ⟨g, ball_mono (hu'.trans (rad_mono W hL (by decide))) hg, hpq⟩) with hg|hd
  · left
    apply log_gap hl hp hnn hsm
    change T * L + _ ≤ log (ball S (rad W L 100)).card / L * L
    rw [div_mul_cancel₀ _ hl.ne']
    refine le_trans ?_ (hg.trans (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
    linarith only [mul_nonneg hp.le hnn]
  · exact Or.inr (child hlow hd)

end
end Hexagon.Early

end

-- HexObserveRelation.lean
section

/-! # Lemma 2 from the label scheme and matrix estimates

No additional separation, sampling, moment or reconstruction hypotheses
are needed. The constants have slack compared with the label budget.
-/
namespace Hexagon.Observe
open Finset Equiv Four LowDegree Law Real
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {ξ ν : Prob V}
    {t θ a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

theorem relation_atom (S : Scheme V) (D : MatrixInput ν θ a b G K H)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hr : r ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hz : 1 / 10 ^ 12 ≤ t * θ)
    (ht' : t ≤ (Fintype.card V : ℝ) / 10 ^ 9)
    (hu : ∀ i, ((S.U i).card : ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card : ℝ)) ≤ t / 10 ^ 6)
    (hmξ : S.transport ξ ≤ t / 10 ^ 1500) (hmν : S.transport ν ≤ t / 10 ^ 1500)
    (hK : (Fintype.card S.K : ℝ) ≤ 10 ^ 25 * log (Fintype.card V))
    (hR : (r : ℝ) ≤ 10 ^ 25 * log (Fintype.card V)) :
    ∃ g, exp (-(10 : ℝ) ^ 66 * (log (Fintype.card V)) ^ 2) ≤ ν.w g := by
  have hn' : 0 < Fintype.card V := by omega
  have hm : t / 10 ^ 1500 ≤ t / 10 ^ 26 := div_le_div_of_nonneg_left (zero_le_one.trans ht)
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide))
  have hsum : S.transport ξ + S.transport ν ≤ t / 10 ^ 25 := by
    linarith only [hmξ.trans hm, hmν.trans hm, ht]
  have hsize : (∑ i, S.w i * ((S.U i).card : ℝ)) ≤ 2 * t := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (S.nn i)).trans ?_
    rw [← sum_mul, S.total, one_mul]
    linarith only [ht]
  have hlen : (Fintype.card S.K : ℝ) + Fintype.card (Fin r) ≤
      10 ^ 30 * log (Fintype.card V) := by
    rw [Fintype.card_fin]
    linarith only [hK, hR, hl]
  refine kernel_atom (J := Tuple V r) (R := Fin r) S prefixWeight (fun X => X)
    (fun X => center (G X)) K hn hl hξ hν
    (fun _ => by unfold prefixWeight; positivity) (prefix_total hr)
    ht hθ.le hz hlen (fun X => sum_center (G X))
    (fun X => center_bound (D.entries X)) ?_ D.centered
    (fun Y => (D.bounded Y).control hn') hsize hsum
    (D.mean_discrepancy hn' hθ.le) (D.spread S hn hr hξ ht hθ ht' hu hmean)
  intro X x p
  exact (center_squares (G X) x p).trans (D.squares X x p)

end Hexagon.Observe

end

-- HexOrderChoosePower.lean
section

/-! # A power with enough fixed points and controlled short conjugates

The exclusion of small supports is needed only for the chosen power
itself. Its conjugates fit in a single enlarged word ball.
-/
namespace HexOrder
open Hexagon Finset Equiv Real WordBall Seventeen
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W R Q : ℕ} {a : Perm X} {A C : ℝ}

lemma short_turns (s : Ready S) (hw : 1 ≤ W) (ha : a ∈ ball S W)
    (hq : Q ≤ (Fintype.card X) ^ (R + 1)) :
    ShortTurns S (W * (Fintype.card X) ^ (R + 41)) (a ^ Q) := by
  let n := Fintype.card X
  have hn : 3 ≤ n := le_trans (by decide) s.degree
  have hn' : 0 < n := by omega
  have h₁ : n ^ 40 ≤ W * n ^ (R + 40) :=
    (Nat.pow_le_pow_right hn' (by omega : 40 ≤ R + 40)).trans
      (le_mul_of_one_le_left (Nat.zero_le _) hw)
  have h₂ : W * Q ≤ W * n ^ (R + 40) :=
    Nat.mul_le_mul_left _ (hq.trans (Nat.pow_le_pow_right hn' (by omega)))
  intro g hg
  refine ball_mono ?_ (WordBall.mul_mem (WordBall.mul_mem hg (word_power ha Q))
    (WordBall.inv_mem s.symm hg))
  calc
    n ^ 40 + W * Q + n ^ 40 ≤ 3 * (W * n ^ (R + 40)) := by omega
    _ ≤ n * (W * n ^ (R + 40)) := Nat.mul_le_mul_right _ hn
    _ = W * n ^ (R + 41) := by rw [pow_succ n (R + 40)]; ac_rfl

theorem choose_power (s : Ready S) (hc : 0 < C) (he : A = 10000 * (C + 1))
    (hr : 2 ≤ R) (hs : 1000000 * A * log (4 * R) ≤ R)
    (h₁ : 16 * A ≤ log (Fintype.card X)) (h₂ : 64 * (R : ℝ) ^ 2 ≤ log (Fintype.card X))
    (hw : 1 ≤ W) (ha : a ∈ ball S W)
    (ho : (Fintype.card X) ^ (R + 41 + 100) < orderOf a)
    (hnos : ¬ Small S (W * (Fintype.card X) ^ (R + 41))) :
    ∃ Q k : ℕ, ∃ T : ℝ, 1 ≤ Q ∧ Q ≤ (Fintype.card X) ^ (R + 41) ∧
      Frame (a ^ Q) ⌈C * log (Fintype.card X)⌉₊ k T ∧
      ShortTurns S (W * (Fintype.card X) ^ (R + 41)) (a ^ Q) := by
  let n := Fintype.card X
  have hn : 100000000 ≤ n := le_trans (by decide) s.degree
  have hn' : 0 < n := by omega
  have hl : 100000000 ≤ log n := s.large
  have hl' : 100 ≤ log n := by linarith only [hl]
  obtain ⟨T, ht, ht', hu, hup⟩ := threshold hn' (by linarith only [he, hc] : 1 ≤ A) hl' h₁ h₂
  have hT : 10000 ≤ T := by linarith only [ht, hl, add_one_le_exp (log n / 2)]
  have hT' : 0 < T := by linarith only [hT]
  obtain ⟨Q, hp, hq, hfix, hm⟩ := optimal a hT'
    (large_fixed a hr hs (le_trans (by decide) hn) hl' ht ht' hu)
  obtain ⟨k, hk, hk', hmax⟩ := window (Nat.cast_pos.mp (hT'.trans_le hfix)) (card_le_univ _)
  have hq' : Q ≤ n ^ (R + 41) := hq.trans (Nat.pow_le_pow_right hn' (by omega))
  have hword := ball_mono (Nat.mul_le_mul_left W hq') (word_power ha Q)
  have hne : a ^ Q ≠ 1 := by
    intro h
    have hb := Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr h)
    exact ho.not_ge (hb.trans (hq'.trans (Nat.pow_le_pow_right hn' (by omega))))
  have hhalf : 2 * ((a ^ Q).supportFinsetᶜ).card ≤ n := by
    have hh : ¬ 100 * (a ^ Q).supportFinset.card ≤ 51 * n := fun h => hnos ⟨a ^ Q, hword, hne, h⟩
    rw [card_compl]
    omega
  have hpos : 0 < C * log n := mul_pos hc (by linarith only [hl])
  refine ⟨Q, k, T, hp, hq', ⟨hn, Nat.ceil_pos.mpr hpos, hT,?_, hup, hfix, hhalf, hm, hk, hk', hmax⟩,
    short_turns s hw ha hq⟩
  have hceil : (⌈C * log n⌉₊:ℝ) ≤ (C + 1) * log n := by
    linarith only [Nat.ceil_lt_add_one hpos.le, hl]
  rw [ht', he]
  linarith only [mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n)]

end HexOrder

end

-- HexOrderComplete.lean
section

/-! # Powers with many fixed points and the polynomial large-order alternative

Constants may depend on the desired tuple length divided by log n.
All witnesses are uniform in the degree, generating set and word radius.
-/
namespace HexOrder
open Hexagon Finset Equiv Real

theorem sufficiently_large {A : ℝ} (ha : 1 ≤ A) :
    ∃ R d : ℕ, 2 ≤ R ∧ 1000000 * A * log (4 * R) ≤ R ∧
      ∀ n : ℕ, d ≤ n → 2 ≤ n ∧ 100 ≤ log n ∧ 16 * A ≤ log n ∧ 64 * (R : ℝ) ^ 2 ≤ log n := by
  obtain ⟨R, hr, hs⟩ := sieve_scale A ha
  let L := max 100 (max (16 * A) (64 * (R : ℝ) ^ 2))
  refine ⟨R, max 2 ⌈exp L⌉₊, hr, hs,?_⟩
  intro n hn
  obtain ⟨hn, hexp⟩ := max_le_iff.mp hn
  have h : L ≤ log n := (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
    (Nat.ceil_le.mp hexp)
  exact ⟨hn, (max_le_iff.mp h).1, max_le_iff.mp (max_le_iff.mp h).2⟩

/-- The intermediate cycle law. The auxiliary upper bound on the order
in the definition of CycleInput is unnecessary. -/
theorem cycle_input {C : ℝ} (hc : 0 < C) : ∃ E d : ℕ, CycleInput C E 2080 d := by
  let A := 10000 * (C + 1)
  obtain ⟨R, d, hr, hs, h⟩ := sufficiently_large (by unfold A; linarith only [hc] : 1 ≤ A)
  refine ⟨R + 41, max d (210 ^ 2080),?_⟩
  intro X _ _ S n hn s _ W hw a ha ho _ hnos
  obtain ⟨hd, hl⟩ := max_le_iff.mp hn
  obtain ⟨_, _, h₁, h₂⟩ := h n hd
  obtain ⟨Q, k, T, hp, hq, H, hturn⟩ := choose_power s hc rfl hr hs h₁ h₂ hw ha ho hnos
  exact ⟨Q, hp, hq, H.averaged s hturn hl⟩

/-- Proposition 7 in the form used by the diameter theorem. -/
theorem large_order {C : ℝ} (hc : 0 < C) : ∃ j d : ℕ, LargeOrder C j d := by
  obtain ⟨E, d, h⟩ := cycle_input hc
  exact ⟨_, _, large_order_of_cycles hc h⟩

end HexOrder

end

-- HexPrefixChain.lean
section

/-! # Counting tuple images by predicted probabilities

The probability of the final tuple is the product of the predicted
probabilities of successive images. Taking logarithms gives the
telescoping identity below.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section

lemma telescope (F : ℕ → ℝ) (k : ℕ) :
    (∑ j : Fin k, (F (j.val + 1) - F j.val)) = F k - F 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The uniform condition `∀ j : Fin k, j.val < i → g (X j) = h (X j)`. -/
def agree (X : Tuple V k) (i : ℕ) (g h : Perm V) : Prop :=
  ∀ j : Fin k, j.val < i → g (X j) = h (X j)

instance (X : Tuple V k) (i : ℕ) (g h : Perm V) : Decidable (agree X i g h) := by
  unfold agree
  infer_instance

/-- The filtered set `univ.filter (agree X i g)` used by `HexPrefix`. -/
def fiber (X : Tuple V k) (i : ℕ) (g : Perm V) :=
  univ.filter (agree X i g)

/-- The sum over `h ∈ fiber X i g` of `p.w h`. -/
def mass (p : Prob V) (X : Tuple V k) (i : ℕ) (g : Perm V) :=
  ∑ h ∈ fiber X i g, p.w h

/--
The guess given by `(∑ h ∈ fiber X j.val g, if h (X j) = y then p.w h else 0) / mass p X
j.val g`.
-/
def guess (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V) (y : V) :=
  (∑ h ∈ fiber X j.val g, if h (X j) = y then p.w h else 0) / mass p X j.val g

/-- The score given by `log ((Fintype.card V : ℝ) * guess p X j g (g (X j)))`. -/
def score (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V) :=
  log ((Fintype.card V : ℝ) * guess p X j g (g (X j)))

variable (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V)

lemma mass_nn (i : ℕ) : 0 ≤ mass p X i g := sum_nonneg fun h _ => p.nonneg h

lemma mass_pos (hg : 0 < p.w g) (i : ℕ) : 0 < mass p X i g := by
  refine hg.trans_le (single_le_sum (fun h _ => p.nonneg h) ?_)
  exact mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩

lemma guess_nn (y : V) : 0 ≤ guess p X j g y := by
  apply div_nonneg _ (mass_nn _ _ _ _)
  exact sum_nonneg fun h _ => by
    split
    · exact p.nonneg h
    · exact le_rfl

lemma guess_total : (∑ y, guess p X j g y) ≤ 1 := by
  unfold guess
  rw [← sum_div, sum_comm]
  simp only [sum_ite_eq, mem_univ,↓reduceIte]
  exact div_self_le_one _

lemma guess_agree {h : Perm V} (hh : agree X j.val g h) :
    guess p X j g = guess p X j h := by
  have he : fiber X j.val g = fiber X j.val h := by
    ext a
    simp only [fiber, mem_filter, mem_univ, true_and]
    exact ⟨fun u i hi => (hh i hi).symm.trans (u i hi),
      fun u i hi => (hh i hi).trans (u i hi)⟩
  funext y
  unfold guess mass
  rw [he]

theorem guess_self :
    guess p X j g (g (X j)) = mass p X (j.val + 1) g / mass p X j.val g := by
  have he : (fiber X j.val g).filter (fun h => h (X j) = g (X j)) = fiber X (j.val + 1) g := by
    ext a
    simp only [fiber, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, hj⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|ht
      · exact h i ht
      · rw [Fin.ext ht]; exact hj.symm
    · exact fun h => ⟨fun i hi => h i (by omega), (h j (by omega)).symm⟩
  rw [guess,← sum_filter, he]
  rfl

theorem sum_score (hn : 0 < (Fintype.card V : ℝ)) (hg : 0 < p.w g) :
    (∑ j : Fin k, score p X j g) =
      (k : ℝ) * log (Fintype.card V) + log (mass p X k g) := by
  have h0 : mass p X 0 g = 1 := by
    have ha : fiber X 0 g = univ := by ext h; simp [fiber, agree]
    rw [mass, ha, p.total]
  have he (i : Fin k) : score p X i g = log (Fintype.card V) +
      (log (mass p X (i.val + 1) g) - log (mass p X i.val g)) := by
    have hp := mass_pos p X g hg
    rw [score, guess_self, log_mul hn.ne' (div_pos (hp _) (hp _)).ne',
      log_div (hp _).ne' (hp _).ne']
  simp_rw [he]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    telescope (fun i => log (mass p X i g))]
  rw [h0, log_one, sub_zero]

end
end HexPrefix

end

-- HexPrefixCount.lean
section

/-! # A score lower bound from the support of the tuple image -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree Eleven WordBall BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {k R : ℕ} {S : Finset (Perm V)} {p : Prob V}

theorem mass_full (p : Prob V) (X : Tuple V k) (g : Perm V) :
    mass p X k g = p.imageMass X (onTuple k g X) := by
  rw [mass, fiber, sum_filter, Prob.imageMass]
  refine sum_congr rfl fun h _ => ?_
  have he : agree X k g h ↔ onTuple k h X = onTuple k g X :=
    ⟨fun a => Function.Embedding.ext fun i => (a i i.isLt).symm,
      fun a i _ => (congrArg (fun f : Tuple V k => f i) a).symm⟩
  simp only [he]

lemma reciprocal_bound (hs : p.Supported S R) (X : Tuple V k) :
    (∑ g, p.w g / mass p X k g) ≤ ((imagesOf S R X).card : ℝ) := by
  have he := p.E_image X (fun y => 1 / p.imageMass X y)
  unfold Prob.E at he
  simp only [← mul_div_assoc, mul_one] at he
  simp_rw [mass_full]
  rw [he]
  let M := imagesOf S R X
  have hu (y : Tuple V k) : p.imageMass X y / p.imageMass X y ≤
      if y ∈ M then (1 : ℝ) else 0 := by
    by_cases hy : p.imageMass X y = 0
    · rw [hy, zero_div]
      split <;> norm_num
    have hm : y ∈ M := by
      by_contra hw
      apply hy
      refine sum_eq_zero fun g _ => ?_
      split
      · rename_i h
        by_contra hg
        exact hw (mem_image.mpr ⟨g, hs g hg, h⟩)
      · rfl
    simp [hm, hy]
  refine (sum_le_sum (s := univ) fun y _ => hu y).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]

lemma image_pos (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) :
    0 < ((imagesOf S R X).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_image.mpr ⟨1, WordBall.one_mem S R, rfl⟩⟩)

lemma scalar_score (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    w - w / b / a ≤ w * (log a + log b) := by
  have h := one_sub_inv_le_log_of_pos (mul_pos ha hb)
  rw [log_mul ha.ne' hb.ne'] at h
  exact le_trans (by simp only [div_eq_mul_inv, mul_inv_rev]; exact le_of_eq (by ring) :
    w - w / b / a ≤ w * (1-(a * b)⁻¹)) (mul_le_mul_of_nonneg_left h hw)

theorem image_entropy (hs : p.Supported S R) (X : Tuple V k) :
    0 ≤ ∑ g, p.w g * (log (imagesOf S R X).card + log (mass p X k g)) := by
  let a := ((imagesOf S R X).card : ℝ)
  have ha : 0 < a := image_pos _ _ _
  have hh (g : Perm V) : p.w g - p.w g / mass p X k g / a ≤
      p.w g * (log a + log (mass p X k g)) := by
    rcases (p.nonneg g).eq_or_lt with h|h
    · simp [← h]
    exact scalar_score _ _ _ ha (mass_pos p X g h k) h.le
  refine le_trans ?_ (sum_le_sum (s := univ) fun g _ => hh g)
  rw [sum_sub_distrib, p.total,← sum_div]
  exact sub_nonneg.mpr ((div_le_one ha).mpr (reciprocal_bound hs X))

/-- The deficit given by `(k : ℝ) * log (Fintype.card V) - log (imagesOf S R X).card`. -/
def deficit (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) :=
  (k : ℝ) * log (Fintype.card V) - log (imagesOf S R X).card

theorem deficit_nn (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) : 0 ≤ deficit S R X := by
  have h : (imagesOf S R X).card ≤ (Fintype.card V) ^ k := by
    apply (card_le_univ _).trans
    rw [label_card]
    exact Nat.descFactorial_le_pow _ _
  have h' := log_le_log (image_pos S R X) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow, log_pow] at h'
  exact sub_nonneg.mpr h'

theorem deficit_score (hn : 0 < (Fintype.card V : ℝ)) (hs : p.Supported S R)
    (X : Tuple V k) :
    deficit S R X ≤ ∑ j : Fin k, p.E (score p X j) := by
  let a := log (imagesOf S R X).card
  have ht (g : Perm V) : (∑ j : Fin k, p.w g * score p X j g) =
      p.w g * deficit S R X + p.w g * (a + log (mass p X k g)) := by
    rcases (p.nonneg g).eq_or_lt with h|h
    · simp [← h]
    rw [← mul_sum, sum_score p X g hn h]
    unfold a deficit
    ring
  unfold Prob.E
  rw [sum_comm]
  simp_rw [ht]
  rw [sum_add_distrib,← sum_mul, p.total, one_mul]
  exact le_add_of_nonneg_right (image_entropy hs X)

end
end HexPrefix

end

-- HexPrefixDecoder.lean
section

/-! # Counting by decoding with a small mean penalty

No high probability statement about the whole table is needed.
Two messages with the same encoding must pay a penalty of at
least one at every point where their proposed images differ.
-/
namespace HexPrefix
open Real Finset Equiv Law
noncomputable section
variable {I M J : Type} [Fintype I] [Fintype M] {w : I → ℝ}
    {budget : ℝ} {cost : I → M → ℝ}

theorem decode_count (carrier : Finset J) (code : I → M → J)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ∀ i, 0 < w i → ∀ m, code i m ∈ carrier)
    (hb : 0 < budget) (hn : ∀ i m, 0 ≤ cost i m)
    (ha : ∀ m, ∑ i, w i * cost i m ≤ budget / 2)
    (hd : ∀ i m r, m ≠ r → code i m = code i r → 2 * budget < cost i m + cost i r) :
    Fintype.card M ≤ 2 * carrier.card := by
  have h (i : I) : w i * ((Fintype.card M : ℝ) * budget) ≤
      w i * ((carrier.card : ℝ) * budget) + ∑ m, w i * cost i m := by
    rcases (hw i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hi.le
    let G := univ.filter (fun m => cost i m ≤ budget)
    have hc : G.card ≤ carrier.card := by
      refine card_le_card_of_injOn (code i) (fun m _ => hm i hi m) ?_
      intro m h₁ r h₂ he
      by_contra hne
      exact (hd i m r hne he).not_ge (by
        rw [two_mul]
        exact add_le_add (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
    have hk (m : M) : budget ≤ (if cost i m ≤ budget then budget else 0) + cost i m := by
      split
      · exact le_add_of_nonneg_right (hn i m)
      · rename_i he
        rw [zero_add]
        exact le_of_not_ge he
    have hu := sum_le_sum (s := univ) fun m _ => hk m
    rw [sum_add_distrib,← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
      nsmul_eq_mul] at hu
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb.le) le_rfl)
  have hj := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← sum_mul,← sum_mul, ht, one_mul, one_mul, sum_comm] at hj
  have hz := sum_le_sum (s := univ) fun m _ => ha m
  rw [sum_const, card_univ, nsmul_eq_mul] at hz
  have hf : (Fintype.card M : ℝ) * budget ≤ (2 * carrier.card : ℝ) * budget := by
    linarith only [hj, hz]
  exact_mod_cast le_of_mul_le_mul_right hf hb

variable {V : Type} [Fintype V] [DecidableEq V] {b : ℕ} {p : Prob V}

theorem exp_draw (f : Fin b → Perm V → ℝ) (c t : ℝ)
    (h : ∀ i, p.E (fun g => exp (f i g)) ≤ exp t) :
    (∑ H, Fifteen.draw p H * exp (c + ∑ i, f i (H i))) ≤ exp (c + b * t) := by
  have he (H : Fin b → Perm V) : Fifteen.draw p H * exp (c+∑ i, f i (H i)) =
      exp c * ∏ i, (p.w (H i) * exp (f i (H i))) := by
    rw [exp_add, Real.exp_sum, prod_mul_distrib, Fifteen.draw]
    ring
  simp_rw [he]
  rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : Fin b => Perm V)
    (fun i g => p.w g * exp (f i g)), exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun g _ =>
    mul_nonneg (p.nonneg g) (exp_pos _).le) (fun i _ => h i)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, Real.exp_natCast_mul]

lemma true_score {S : Perm V → ℝ} {a : ℝ}
    (hn : ∀ g, 0 ≤ S g) (hu : ∀ g, S g ≤ 1) (ha : a / 3 ≤ p.E S) :
    p.E (fun g => exp (-S g)) ≤ exp (-a / 10) := by
  have hs (g : Perm V) : exp (-S g) ≤ 1 - (1 / 2) * S g := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (S g))
      (by linarith only [hu g] : 0 ≤ 1-(1 / 2) * S g)
    nlinarith only [hn g, hu g, h]
  have he : p.E (fun g => exp (-S g)) ≤ p.E (fun g => 1 - (1 / 2) * S g) :=
    sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hs g) (p.nonneg g)
  rw [Prob.E_sub, Prob.E_const, Prob.E_mul] at he
  have hz : 0 ≤ p.E S := sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (hn g)
  linarith only [ha, he, hz, Real.add_one_le_exp (-a / 10)]

lemma true_total {S : Fin b → Perm V → ℝ} {a : ℝ}
    (hs : 1000 ≤ b * a)
    (h : ∀ i, p.E (fun g => exp (-S i g)) ≤ exp (-a / 10)) :
    (∑ H, Fifteen.draw p H * exp (5 - ∑ i, S i (H i))) ≤ 1 / 50 := by
  have he := exp_draw (fun i g => -S i g) 5 _ h
  simp only [sum_neg_distrib,← sub_eq_add_neg] at he
  refine he.trans ?_
  have ht : (50 : ℝ) ≤ exp (-(5 + b * (-a / 10))) := by
    linarith only [hs, Real.add_one_le_exp (-(5 + b * (-a / 10)))]
  rw [exp_neg] at ht
  simpa only [one_div, inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 50) ht)

lemma false_total {S : Fin b → Perm V → ℝ} {L n : ℝ}
    (hn : 0 < n) (hl : L = log n) (hL : 100 ≤ L) (hb : 100 * (b : ℝ) ≤ L)
    (h : ∀ i, p.E (fun g => exp (L * S i g)) ≤ exp 100) :
    (∑ H, Fifteen.draw p H * exp (L * ((∑ i, S i (H i))-5))) ≤ (1 / 50) / n := by
  have he := exp_draw (fun i g => L * S i g) (-(L * 5)) _ h
  simp only [← mul_sum] at he
  have hh (H : Fin b → Perm V) : L * ((∑ i, S i (H i))-5) =
      -(L * 5) + L*∑ i, S i (H i) := by ring
  simp_rw [hh]
  refine he.trans ((le_div_iff₀ hn).mpr ?_)
  rw [show n = exp L by rw [hl, exp_log hn],← exp_add]
  have ht : (50 : ℝ) ≤ exp (-(-(L * 5) + b * 100 + L)) := by
    linarith only [hL, hb, Real.add_one_le_exp (-(-(L * 5) + b * 100 + L))]
  rw [exp_neg] at ht
  simpa only [one_div, inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 50) ht)

end
end HexPrefix

/-! # From one- and two-point estimates to counting in a stabilizer -/
namespace HexPrefix
open Real Finset Equiv Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {C : Finset (Perm V)}
    {X : Finset V} {p : Prob V} {b : ℕ} {α : ℝ} {u : V → V → ℝ}

/-- The stat given by `if g x = x then (0 : ℝ) else u r (g x)`. -/
def stat (u : V → V → ℝ) (r x : V) (g : Perm V) :=
  if g x = x then (0 : ℝ) else u r (g x)

/-- The sample given by `stat u (c⁻¹ (g a)) x g`. -/
def sample (u : V → V → ℝ) (a x : V) (c g : Perm V) :=
  stat u (c⁻¹ (g a)) x g

/-- The tests data used by `HexPrefix`, carrying `outside`, `true_bound`, `false_bound`. -/
structure Tests (X : Finset V) (p : Prob V) (C : Finset (Perm V)) (u : V → V →
  ℝ) (α : ℝ) : Prop where
  outside : ∀ c ∈ C, ∀ y ∈ X, c y ∈ X
  true_bound : ∀ a ∈ X, ∀ c ∈ C, p.E (fun g => exp (-sample u a a c g)) ≤ exp (-α / 10)
  false_bound : ∀ a ∈ X, ∀ x ∈ X, x ≠ a → ∀ c ∈ C,
    p.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ exp 100

/-- The msg functions of type `↥C × (Fin b → ↥C)`. -/
abbrev Msg (C : Finset (Perm V)) (b : ℕ) := ↥C × (Fin b → ↥C)

/-- The enc given by `(m.2 i).val⁻¹ * (H i * m.1.val)`. -/
def enc (H : Fin b → Perm V) (m : Msg C b) (i : Fin b) : Perm V :=
  (m.2 i).val⁻¹ * (H i * m.1.val)

/-- The sum over `i` of `stat u (z i y) x (H i)`. -/
def test (u : V → V → ℝ) (H z : Fin b → Perm V) (y x : V) :=
  ∑ i, stat u (z i y) x (H i)

/-- The debit given by `exp (5-s a) + ∑ x ∈ X.erase a, exp (log (Fintype.card V) * (s x-5))`. -/
def debit (X : Finset V) (s : V → ℝ) (a : V) :=
  exp (5-s a) + ∑ x ∈ X.erase a, exp (log (Fintype.card V) * (s x-5))

/-- The sum over `y ∈ X` of `debit X (test u H (enc H m) y) (m.1.val y)`. -/
def chargeTable (X : Finset V) (u : V → V → ℝ) (H : Fin b → Perm V) (m : Msg C b) :=
  ∑ y ∈ X, debit X (test u H (enc H m) y) (m.1.val y)

lemma debit_nn (s : V → ℝ) (a : V) :
    0 ≤ debit X s a :=
  add_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)

lemma debit_pair (hL : 0 ≤ log (Fintype.card V)) (s : V → ℝ) (a d : V) (hd : d ∈ X)
    (hne : d ≠ a) : 1 ≤ debit X s a + debit X s d := by
  rcases le_total (s d) 5 with h|h
  · refine le_add_of_nonneg_of_le (debit_nn _ _) ?_
    exact (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => (exp_pos _).le))
  have H := Real.one_le_exp_iff.mpr (mul_nonneg hL (sub_nonneg.mpr h))
  refine le_add_of_le_of_nonneg ?_ (debit_nn _ _)
  exact H.trans ((single_le_sum (fun x _ => (exp_pos (log (Fintype.card V) * (s x-5))).le)
    (mem_erase.mpr ⟨hne, hd⟩)).trans (le_add_of_nonneg_left (exp_pos _).le))

lemma debit_mean (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V : ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100 * (b : ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b * α)
    (m : Msg C b) (y : V) (hy : y ∈ X) :
    (∑ H, Fifteen.draw p H * debit X (test u H (enc H m) y) (m.1.val y)) ≤ 1 / 25 := by
  let a := m.1.val y
  let S (x : V) (i : Fin b) (g : Perm V) := sample u a x (m.2 i).val g
  have hx := h.outside _ m.1.property y hy
  have h₁ := true_total (p := p) (S := S a) ha fun i =>
    h.true_bound a hx _ (m.2 i).property
  have h₂ (x : V) (hxe : x ∈ X.erase a) := false_total (p := p) (S := S x) hn rfl hL hb
    (fun i => h.false_bound a hx x (mem_erase.mp hxe).2 (mem_erase.mp hxe).1 _ (m.2 i).property)
  unfold debit
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := univ) (t := X.erase (m.1.val y))]
  refine (add_le_add h₁ (sum_le_sum h₂)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (X.erase a))
  have hu := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 / 50) / (Fintype.card V : ℝ))
  rw [mul_div_cancel₀ _ hn.ne'] at hu
  linarith only [hu]

lemma total_mean (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V : ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100 * (b : ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b * α) (m : Msg C b) :
    (∑ H, Fifteen.draw p H * chargeTable X u H m) ≤ (Fintype.card V : ℝ) / 5 / 2 := by
  simp only [chargeTable, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun y hy => debit_mean h hn hL hb ha m y hy).trans ?_
  rw [sum_const, nsmul_eq_mul]
  linarith only [hn, Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X)]

omit [Fintype V] [DecidableEq V] in
lemma enc_equal (H : Fin b → Perm V) (m r : Msg C b)
    (he : enc H m = enc H r) (h : m.1.val = r.1.val) : m = r := by
  apply Prod.ext (Subtype.ext h)
  funext i
  apply Subtype.ext
  have hi := congrFun he i
  unfold enc at hi
  rw [h] at hi
  exact inv_injective (mul_right_cancel hi)

/--
The uniform condition `∀ a ∈ C, ∀ c ∈ C, a ≠ c → 2 * ((Fintype.card V : ℝ) / 5) < ((X.filter
(fun y => c y ≠ a y)).card : ℝ)`.
-/
def apart (X : Finset V) (C : Finset (Perm V)) : Prop :=
  ∀ a ∈ C, ∀ c ∈ C, a ≠ c →
    2 * ((Fintype.card V : ℝ) / 5) < ((X.filter (fun y => c y ≠ a y)).card : ℝ)

lemma total_gap (h : Tests X p C u α) (hL : 0 ≤ log (Fintype.card V))
    (hsep : apart X C) (H : Fin b → Perm V) (m r : Msg C b)
    (hne : m ≠ r) (he : enc H m = enc H r) :
    2 * ((Fintype.card V : ℝ) / 5) < chargeTable X u H m + chargeTable X u H r := by
  refine (hsep _ m.1.property _ r.1.property (fun e => hne (enc_equal H m r he e))).trans_le ?_
  let A := X.filter (fun y => r.1.val y ≠ m.1.val y)
  rw [chargeTable, chargeTable, he,← sum_add_distrib]
  change (A.card : ℝ) ≤ _
  rw [← mul_one (A.card : ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A ⊆ X from filter_subset _ X)
    (fun _ _ _ => add_nonneg (debit_nn _ _) (debit_nn _ _)))
  refine sum_le_sum fun y hy => ?_
  exact debit_pair hL _ _ _ (h.outside _ r.1.property y (mem_filter.mp hy).1)
    (mem_filter.mp hy).2

theorem code_bound (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V : ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100 * (b : ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b * α)
    (hsep : apart X C) (B : Finset (Perm V))
    (hm : ∀ c ∈ C, ∀ d ∈ C, ∀ g : Perm V, p.w g ≠ 0 → c⁻¹ * (g * d) ∈ B) :
    C.card ^ (b + 1) ≤ 2 * B.card ^ b := by
  let Y := univ.image (fun z : Fin b → ↥B => fun i => (z i).val)
  have hc : Y.card ≤ B.card ^ b := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hm' (H : Fin b → Perm V) (hH : 0 < Fifteen.draw p H) (m : Msg C b) :
      enc H m ∈ Y := by
    have he (i : Fin b) : p.w (H i) ≠ 0 := by
      intro e
      exact hH.ne' (prod_eq_zero (mem_univ i) e)
    exact mem_image.mpr ⟨fun i => ⟨enc H m i, hm _ (m.2 i).property _ m.1.property _ (he i)⟩,
      mem_univ _, rfl⟩
  have ht := decode_count Y (enc (C:=C) (b:=b)) (Fifteen.draw_nn p)
    (Fifteen.draw_total p b) hm' (by positivity : 0 < (Fintype.card V : ℝ) / 5)
    (fun H m => sum_nonneg fun y _ => debit_nn (X:=X) (test u H (enc H m) y) (m.1.val y))
    (total_mean h hn hL hb ha) (total_gap h (by linarith only [hL]) hsep)
  change Fintype.card (↥C × (Fin b → ↥C)) ≤ 2 * Y.card at ht
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    mul_comm C.card,← pow_succ] at ht
  exact ht.trans (Nat.mul_le_mul_left _ hc)

end
end HexPrefix

end

-- HexPrefixMatrix.lean
section

/-! # Off-diagonal coincidences and the product of two losses -/
namespace HexPrefix
open Real Finset
noncomputable section
variable {X Y I : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Fintype I]
    {n : ℝ} {p : X → ℝ} {R : X → Y → ℝ}

/-- The sum over `x` of `p x * R x y`. -/
def mix (p : X → ℝ) (R : X → Y → ℝ) (y : Y) := ∑ x, p x * R x y

/-- The collision given by `n * ∑ y, f y * g y`. -/
def collision (n : ℝ) (f g : Y → ℝ) := n * ∑ y, f y * g y

lemma column_charge (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (hr : ∀ x y, 0 ≤ R x y) (hr' : ∀ x y, R x y ≤ 1) (x : X) :
    (∑ y, p x * R x y * excess n (mix p R y)) ≤
      phi n (p x) * loss n (R x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (R x) (R z) := by
  let f := fun y => ∑ z ∈ univ.erase x, p z * R z y
  have h (y : Y) : mix p R y = p x * R x y + f y :=
    (add_sum_erase _ (fun z => p z * R z y) (mem_univ x)).symm
  have hf (y : Y) : 0 ≤ f y := sum_nonneg fun z _ => mul_nonneg (hp z) (hr z y)
  calc
    _ ≤ ∑ y, (phi n (p x) * phi n (R x y) / log n + n * (p x * R x y) * f y) := by
      refine sum_le_sum fun y _ => ?_
      rw [h]
      exact charge hn (hp x) (hp' x) (hr x y) (hr' x y) (hf y)
    _ = _ := by
      rw [sum_add_distrib,← sum_div,← mul_sum, loss]
      congr 1
      unfold f collision
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring

theorem product_loss (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (hr : ∀ x y, 0 ≤ R x y) (hr' : ∀ x y, R x y ≤ 1) :
    loss n (mix p R) ≤ ∑ x, (phi n (p x) * loss n (R x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (R x) (R z)) := by
  have h (y : Y) : phi n (mix p R y) = ∑ x, p x * R x y * excess n (mix p R y) := by
    rw [← sum_mul]; rfl
  rw [loss]
  simp_rw [h]
  rw [sum_comm]
  exact sum_le_sum fun x _ => column_charge hn hp hp' hr hr' x

variable {w : I → ℝ} {B : I → X → Y → ℝ} {a C : ℝ}

lemma column_mean (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hc : 0 ≤ C) (x : X)
    (ha : 0 < p x → (∑ i, w i * loss n (B i x)) ≤ a * log n)
    (hb : ∀ z, x ≠ z → 0 < p x → 0 < p z →
      (∑ i, w i * collision n (B i x) (B i z)) ≤ C) :
    (∑ i, w i * (phi n (p x) * loss n (B i x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (B i x) (B i z))) ≤
      phi n (p x) * a + p x * C := by
  rcases (hp x).eq_or_lt with hx|hx
  · simp [← hx, phi]
  have hL := log_pos hn
  simp only [mul_add, sum_add_distrib, mul_sum]
  refine add_le_add ?_ ?_
  · have h : (∑ i, w i * (phi n (p x) * loss n (B i x) / log n)) =
        phi n (p x) * (∑ i, w i * loss n (B i x)) / log n := by
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [h, div_le_iff₀ hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha hx) (mul_nonneg hx.le (excess_nonneg _ _))
  · rw [sum_comm]
    calc
      _ ≤ ∑ z ∈ univ.erase x, p x * p z * C := by
        refine sum_le_sum fun z hz => ?_
        rcases (hp z).eq_or_lt with h|h
        · simp [← h]
        simp_rw [mul_left_comm (w _) (p x * p z)]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hb z (mem_erase.mp hz).1.symm hx h)
          (mul_nonneg hx.le h.le)
      _ ≤ ∑ z, p x * p z * C := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun z _ _ => mul_nonneg (mul_nonneg hx.le (hp z)) hc)
      _ = _ := by rw [← sum_mul,← mul_sum, ht, mul_one]

omit [DecidableEq X] in
theorem mean_product (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hB : ∀ i x y, 0 ≤ B i x y) (hB' : ∀ i x y, B i x y ≤ 1)
    (hc : 0 ≤ C)
    (ha : ∀ x, 0 < p x → (∑ i, w i * loss n (B i x)) ≤ a * log n)
    (hb : ∀ x z, x ≠ z → 0 < p x → 0 < p z →
      (∑ i, w i * collision n (B i x) (B i z)) ≤ C) :
    (∑ i, w i * loss n (mix p (B i))) ≤ loss n p * a + C := by
  classical
  have hu (x : X) : p x ≤ 1 := (single_le_sum (fun z _ => hp z) (mem_univ x)).trans_eq ht
  refine le_trans (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (product_loss hn hp hu (hB i) (hB' i)) (hw i))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun x _ => column_mean hn hp ht hc x (ha x) (hb x))).trans_eq
    (by rw [sum_add_distrib,← sum_mul,← sum_mul, ht, one_mul]; rfl)

end
end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

-- HexPrefixModel.lean
section

/-! # The one- and two-point orbits of the model law -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

lemma maps_out {g : Perm V} (h : fixes P g) {x : V} (hx : x ∈ outside P) :
    g x ∈ outside P := by
  refine mem_outside.mpr fun j he => mem_outside.mp hx j ?_
  exact g.injective (he.trans (h j).symm)

/-- The point given by `p.E (fun g => if g x = y then 1 else 0)`. -/
def point (p : Prob V) (x y : V) := p.E (fun g => if g x = y then 1 else 0)

/-- The joint given by `p.E (fun g => if g a = t ∧ g x = v then 1 else 0)`. -/
def joint (p : Prob V) (a x t v : V) :=
  p.E (fun g => if g a = t ∧ g x = v then 1 else 0)

/-- The moved given by `p.E (fun g => if g a ≠ a then 1 else 0)`. -/
def moved (p : Prob V) (a : V) := p.E (fun g => if g a ≠ a then 1 else 0)

variable (p : Prob V)

lemma point_nn (x y : V) : 0 ≤ point p x y := by
  refine sum_nonneg fun g _ => mul_nonneg (p.nonneg g) ?_
  change (0 : ℝ) ≤ if g x = y then 1 else 0
  split <;> norm_num

lemma joint_nn (a x t v : V) : 0 ≤ joint p a x t v := by
  refine sum_nonneg fun g _ => mul_nonneg (p.nonneg g) ?_
  change (0 : ℝ) ≤ if g a = t ∧ g x = v then 1 else 0
  split <;> norm_num

lemma point_sum (x : V) (f : V → ℝ) :
    (∑ t, point p x t * f t) = p.E (fun g => f (g x)) := by
  simp only [point, Prob.E, sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ,↓reduceIte]

lemma point_one (x : V) : ∑ t, point p x t = 1 := by
  simpa only [mul_one, Prob.E_const] using point_sum p x (fun _ => 1)

lemma joint_sum (a x t : V) (U : Finset V) (f : V → ℝ) :
    (∑ v ∈ U, joint p a x t v * f v) =
    p.E (fun g => if g a = t then (if g x ∈ U then f (g x) else 0) else 0) := by
  simp only [joint, Prob.E, sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : g a = t
  · simp [h]
  · simp [h]

lemma joint_mass (a x t : V) (U : Finset V) :
    ∑ v ∈ U, joint p a x t v ≤ point p a t := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun v _ _ => joint_nn p a x t v)).trans_eq ?_
  simpa only [point, mem_univ,↓reduceIte, mul_one] using joint_sum p a x t univ (fun _ => 1)

variable (W : Witness S R P)

lemma conjugate_point (b : Perm V) (hb : fixes P b) (f : Perm V → ℝ) :
    W.ρ.E f = W.ρ.E (fun g => f (b * g * b⁻¹)) := by
  unfold Prob.E
  let e := (Equiv.mulLeft b).trans (Equiv.mulRight b⁻¹)
  refine (Equiv.sum_comp e (fun g => W.ρ.w g * f g)).symm.trans ?_
  exact sum_congr rfl fun g _ => congrArg (· * f (e g)) (W.symm b hb g)

lemma fix_swap {a b : V} (ha : a ∈ outside P) (hb : b ∈ outside P) :
    fixes P (swap a b) :=
  fun j => swap_apply_of_ne_of_ne (mem_outside.mp ha j).symm (mem_outside.mp hb j).symm

omit [Fintype V] [DecidableEq V] in
lemma swap_event {b : Perm V} {a x y z : V} (ha : b a = x) (hy : b y = z) (g : Perm V) :
    (b * g * b⁻¹) x = z ↔ g a = y := by
  rw [← ha,← hy, Perm.mul_apply, show b⁻¹ (b a) = a from b.symm_apply_apply a, Perm.mul_apply]
  exact b.injective.eq_iff

lemma moved_same {a b : V} (ha : a ∈ outside P) (hb : b ∈ outside P) :
    moved W.ρ a = moved W.ρ b := by
  rw [moved, moved, conjugate_point W (swap a b) (fix_swap ha hb)]
  have he : swap a b b = a := swap_apply_right _ _
  simp only [ne_eq, swap_event he he]

lemma point_same {a v r : V} (hv : v ∈ (outside P).erase a) (hr : r ∈ (outside P).erase a) :
    point W.ρ a v = point W.ρ a r := by
  obtain ⟨hv', hv⟩ := mem_erase.mp hv
  obtain ⟨hr', hr⟩ := mem_erase.mp hr
  rw [point, point, conjugate_point W (swap v r) (fix_swap hv hr)]
  have he : swap v r r = v := swap_apply_right _ _
  have ha : swap v r a = a := swap_apply_of_ne_of_ne hv'.symm hr'.symm
  simp only [swap_event ha he]

/-- The away given by `((X.erase a).erase x).erase t`. -/
def away (X : Finset V) (a x t : V) := ((X.erase a).erase x).erase t

lemma joint_same {a x t v r : V} (hv : v ∈ away (outside P) a x t)
    (hr : r ∈ away (outside P) a x t) :
    joint W.ρ a x t v = joint W.ρ a x t r := by
  simp only [away, mem_erase] at hv hr
  rw [joint, joint, conjugate_point W (swap v r) (fix_swap hv.2.2.2 hr.2.2.2)]
  have he : swap v r r = v := swap_apply_right _ _
  have ha : swap v r a = a := swap_apply_of_ne_of_ne hv.2.2.1.symm hr.2.2.1.symm
  have hx : swap v r x = x := swap_apply_of_ne_of_ne hv.2.1.symm hr.2.1.symm
  have ht : swap v r t = t := swap_apply_of_ne_of_ne hv.1.symm hr.1.symm
  simp only [swap_event ha ht, swap_event hx he]

lemma rho_congr (f h : Perm V → ℝ) (he : ∀ g, fixes P g → g.supportFinset.card = W.d → f g = h g) :
    W.ρ.E f = W.ρ.E h := by
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : W.ρ.w g = 0
  · simp only [hg, zero_mul]
  rw [he g (W.model g hg).1 (W.model g hg).2]

theorem movement {a : V} (ha : a ∈ outside P) :
    ((outside P).card : ℝ) * moved W.ρ a = W.d := by
  calc
    _ = ∑ b ∈ outside P, moved W.ρ b := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun b hb => moved_same W ha hb
    _ = W.ρ.E (fun g => ∑ b ∈ outside P, if g b ≠ b then (1 : ℝ) else 0) := by
      simp only [moved, Prob.E, mul_sum]
      rw [sum_comm]
    _ = W.ρ.E (fun _ => W.d) := by
      refine rho_congr W _ _ fun g hg hd => ?_
      have hs : (outside P).filter (fun b => g b ≠ b) = g.supportFinset := by
        ext b
        rw [mem_filter, Perm.mem_supportFinset_iff]
        refine ⟨And.right, fun h => ⟨mem_outside.mpr ?_, h⟩⟩
        rintro j rfl
        exact h (hg j)
      rw [← sum_filter, hs, sum_const, hd, nsmul_eq_mul, mul_one]
    _ = _ := Prob.E_const _ _

lemma moved_sum {a : V} (ha : a ∈ outside P) :
    (∑ v ∈ (outside P).erase a, point W.ρ a v) = moved W.ρ a := by
  refine Eq.trans (b := W.ρ.E (fun g =>
    if g a ∈ (outside P).erase a then 1 else 0)) ?_ ?_
  · simp only [point, Prob.E, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => by rw [sum_ite_eq]
  · exact rho_congr W _ _ fun g hg _ => by simp only [mem_erase, maps_out hg ha, and_true]

lemma moved_rate {a v : V} (ha : a ∈ outside P) (hv : v ∈ (outside P).erase a) :
    (((outside P).erase a).card : ℝ) * point W.ρ a v = moved W.ρ a := by
  rw [← moved_sum W ha,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hr => point_same W hv hr

lemma point_upper {a v : V} (hv : v ∈ (outside P).erase a) :
    (((outside P).erase a).card : ℝ) * point W.ρ a v ≤ 1 := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_congr rfl (fun _ hr => point_same W hv hr)).le.trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => point_nn _ _ _)).trans_eq (point_one _ _)

lemma joint_upper {a x t v : V} (hv : v ∈ away (outside P) a x t) :
    ((away (outside P) a x t).card : ℝ) * joint W.ρ a x t v ≤ point W.ρ a t := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl (fun _ hr => joint_same W hv hr)).le.trans (joint_mass _ _ _ _ _)

lemma model_true {a : V} (ha : a ∈ outside P) (f : V → ℝ) :
    W.ρ.E (fun g => if g a = a then 0 else f (g a)) =
      ∑ v ∈ (outside P).erase a, point W.ρ a v * f v := by
  calc
    _ = W.ρ.E (fun g => if g a ∈ (outside P).erase a then f (g a) else 0) := by
      refine rho_congr W _ _ fun g hg _ => ?_
      simp only [mem_erase, maps_out hg ha, and_true, ite_not]
    _ = _ := by
      rw [← point_sum W.ρ a (fun v => if v ∈ (outside P).erase a then f v else 0)]
      simp only [mul_ite, mul_zero,← sum_filter, filter_mem_eq_inter, univ_inter]

lemma model_false {a x : V} (f : V → V → ℝ) :
    W.ρ.E (fun g => if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0) =
      ∑ t, ∑ v ∈ away (outside P) a x t, joint W.ρ a x t v * f t v := by
  simp_rw [joint_sum]
  unfold Prob.E
  rw [sum_comm (s := univ) (t := univ) (f := fun t g =>
    W.ρ.w g * (if g a = t then (if g x ∈ away (outside P) a x t then f t (g x) else 0) else 0))]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ,↓reduceIte]

lemma model_upper {a x : V} {f : V → V → ℝ} (hn : 0 < (Fintype.card V : ℝ))
    (hX : Fintype.card V + 12 ≤ 3 * (outside P).card)
    (hf : ∀ t v, 0 ≤ f t v)
    (hs : ∀ t, ∑ v ∈ outside P, f t v ≤ 2 * Fintype.card V) :
    W.ρ.E (fun g => if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0) ≤ 6 := by
  rw [model_false]
  have hh (t : V) : (∑ v ∈ away (outside P) a x t, joint W.ρ a x t v * f t v) ≤
      point W.ρ a t * 6 := by
    let U := away (outside P) a x t
    have hu : Fintype.card V ≤ 3 * U.card := by
      have he (Y : Finset V) (z : V) : Y.card ≤ (Y.erase z).card + 1 := by
        by_cases h : z ∈ Y
        · rw [card_erase_of_mem h]; omega
        rw [erase_eq_of_notMem h]; omega
      have h₁ := he (outside P) a
      have h₂ := he ((outside P).erase a) x
      have h₃ := he (((outside P).erase a).erase x) t
      unfold U away
      omega
    have hp := point_nn W.ρ a t
    have he (v : V) (hv : v ∈ U) :
        (Fintype.card V : ℝ) * (joint W.ρ a x t v * f t v) ≤ (3 * point W.ρ a t) * f t v := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hf t v)
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (Fintype.card V : ℝ) ≤ 3 * U.card)
        (joint_nn _ _ _ _ _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (joint_upper W hv) (by norm_num)
    have hb : (∑ v ∈ U, f t v) ≤ 2 * Fintype.card V :=
      (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans
        ((erase_subset _ _).trans (erase_subset _ _))) (fun _ _ _ => hf _ _)).trans (hs t)
    have hg := sum_le_sum he
    rw [← mul_sum,← mul_sum] at hg
    apply le_of_mul_le_mul_left _ hn
    exact hg.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  exact (sum_le_sum (s := univ) (fun t _ => hh t)).trans_eq
    (by rw [← sum_mul, point_one, one_mul])

end
end HexPrefix

/-! # Transferring the decoding test from the invariant law -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S C : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {α : ℝ} {u : V → V → ℝ}

/-- The weights data used by `HexPrefix`, carrying `nn`, `le`, `exp`, `mean`. -/
structure Weights (P : Tuple V i) (C : Finset (Perm V)) (u : V → V → ℝ) (α : ℝ) : Prop where
  nn : ∀ r y, 0 ≤ u r y
  le : ∀ r y, u r y ≤ 1
  exp : ∀ r, ∑ y ∈ outside P, Real.exp (log (Fintype.card V) * u r y) ≤ 2 * Fintype.card V
  mean : ∀ c ∈ C, α * (outside P).card ≤ ∑ v ∈ outside P, u (c⁻¹ v) v

variable (W : Witness S R P) (w : Weights P C u α)
    (hn : 0 < (Fintype.card V : ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (hX : Fintype.card V + 12 ≤ 3 * (outside P).card)
    (hα : 20 ≤ α * (outside P).card)

omit [DecidableEq V] in
include hn hL in
lemma small_error : (Fintype.card V : ℝ) * error (Fintype.card V) ≤ 1 := by
  rw [error,← exp_log hn, log_exp,← exp_add, exp_le_one_iff]
  nlinarith only [hL]

omit [DecidableEq V] in
include hL in
lemma width_two : 2 ≤ width (Fintype.card V) := by
  exact_mod_cast (show (2 : ℝ) ≤ (width (Fintype.card V) : ℝ) from
    le_trans (by linarith only [hL]) (Nat.le_ceil _))

include w in
lemma sample_range (a x : V) (c g : Perm V) :
    0 ≤ sample u a x c g ∧ sample u a x c g ≤ 1 := by
  unfold sample stat
  split
  · norm_num
  exact ⟨w.nn _ _, w.le _ _⟩

include w in
lemma true_lower {a : V} (ha : a ∈ outside P) {c : Perm V} (hc : c ∈ C) :
    α * (outside P).card - 1 ≤ 2 * (outside P).card * W.ρ.E (sample u a a c) := by
  let f (v : V) := u (c⁻¹ v) v
  let X := outside P
  have hXn : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, ha⟩)
  have hmv : 1 / 2 ≤ moved W.ρ a := by
    apply le_of_mul_le_mul_left _ hXn
    rw [movement W ha]
    have hm : 51 * (Fintype.card V : ℝ) < 100 * W.d := by exact_mod_cast W.many
    linarith only [hm, Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X), hXn]
  have hs : α * X.card - 1 ≤ ∑ v ∈ X.erase a, f v := by
    have he := add_sum_erase X f ha
    have hu : f a ≤ 1 := w.le _ _
    have hv : α * X.card ≤ ∑ v ∈ X, f v := w.mean c hc
    linarith only [he, hu, hv]
  change α * X.card - 1 ≤ 2 * X.card * W.ρ.E (fun g => if g a = a then 0 else f (g a))
  rw [model_true W ha]
  have hb (v : V) (hv : v ∈ X.erase a) :
      f v ≤ 2 * X.card * (point W.ρ a v * f v) := by
    have hu := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (erase_subset a X))) (point_nn W.ρ a v)
    have he := moved_rate W ha hv
    have h : 1 ≤ 2 * X.card * point W.ρ a v := by
      unfold X at *
      linarith only [hmv, hu, he]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (w.nn _ _) h
  rw [mul_sum]
  exact hs.trans (sum_le_sum hb)

include w hn hL hα in
lemma true_expect {a : V} (ha : a ∈ outside P) {c : Perm V} (hc : c ∈ C) :
    W.κ.E (fun g => exp (-sample u a a c g)) ≤ exp (-α / 10) := by
  have h := W.approx {a} (by rw [card_singleton]; exact le_trans (by decide) (width_two hL))
    (sample u a a c) (fun g h e => by unfold sample stat; rw [e a (mem_singleton_self _)])
    (fun g => by
      obtain ⟨hn, hu⟩ := sample_range w a a c g
      rw [abs_of_nonneg hn]
      exact hu)
  have ht := true_lower W w ha hc
  have hu := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h)
    (Nat.cast_nonneg (α:=ℝ) (outside P).card)
  have he := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (outside P)))
    (show 0 ≤ error (Fintype.card V) from (exp_pos _).le)).trans (small_error hn hL)
  apply true_score (fun g => (sample_range w a a c g).1) (fun g => (sample_range w a a c g).2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ⟨a, ha⟩))
  linarith only [hu, he, ht, hα]

include w hn hL hX in
lemma false_model {a x : V} (ha : a ∈ outside P) (hx : x ∈ outside P) (hne : x ≠ a)
    (c : Perm V) :
    W.ρ.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ 10 := by
  let n := (Fintype.card V : ℝ)
  let f (t v : V) := exp (log n * u (c⁻¹ t) v)
  let F (g : Perm V) := exp (log n * sample u a x c g)
  let H (g : Perm V) := if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0
  have hH (g : Perm V) : 0 ≤ H g := by
    unfold H
    split
    · exact (exp_pos _).le
    · exact le_rfl
  have hF (g : Perm V) : F g ≤ n := by
    refine (exp_le_exp.mpr (mul_le_of_le_one_right
      (by unfold n; linarith only [hL] : 0 ≤ log n) (sample_range w a x c g).2)).trans_eq ?_
    exact exp_log hn
  have he (g : Perm V) (hg : fixes P g) :
      F g ≤ 1 + n * (if g x = a then 1 else 0) + H g := by
    by_cases ht : g x = a
    · simp only [ht,↓reduceIte, mul_one]
      linarith only [hF g, hH g]
    simp only [ht,↓reduceIte, mul_zero, add_zero]
    by_cases hv : g x = x
    · have : F g = 1 := by simp [F, sample, stat, hv]
      rw [this]
      exact le_add_of_nonneg_right (hH g)
    have hu : g x ∈ away (outside P) a x (g a) :=
      mem_erase.mpr ⟨g.injective.ne hne,
        mem_erase.mpr ⟨hv, mem_erase.mpr ⟨ht, maps_out hg hx⟩⟩⟩
    have : H g = F g := by simp [H, hu, F, sample, stat, hv, f]
    rw [this]
    exact le_add_of_nonneg_left zero_le_one
  have hr := model_upper W (a:=a) (x:=x) (f:=f) hn hX
    (fun _ _ => (exp_pos _).le) (fun t => w.exp (c⁻¹ t))
  have hp := point_upper W (a:=x) (v:=a) (mem_erase.mpr ⟨hne.symm, ha⟩)
  have hs : n ≤ 3 * (((outside P).erase x).card : ℝ) := by
    unfold n
    exact_mod_cast (show Fintype.card V ≤ 3 * ((outside P).erase x).card by
      rw [card_erase_of_mem hx]; omega)
  have hg := mul_le_mul_of_nonneg_right hs (point_nn W.ρ x a)
  change W.ρ.E F ≤ 10
  calc
    _ ≤ W.ρ.E (fun g => 1 + n * (if g x = a then 1 else 0) + H g) := by
      refine sum_le_sum fun g _ => ?_
      by_cases hb : W.ρ.w g = 0
      · simp [hb]
      exact mul_le_mul_of_nonneg_left (he g (W.model g hb).1) (W.ρ.nonneg g)
    _ = 1 + n * point W.ρ x a + W.ρ.E H := by
      rw [point,← Prob.E_mul]
      simp only [Prob.E, mul_add, sum_add_distrib, mul_one, W.ρ.total]
    _ ≤ 10 := by
      change W.ρ.E H ≤ 6 at hr
      linarith only [hr, hp, hg]

include w hn hL hX in
lemma false_expect {a x : V} (ha : a ∈ outside P) (hx : x ∈ outside P) (hne : x ≠ a)
    (c : Perm V) :
    W.κ.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ exp 100 := by
  let n := (Fintype.card V : ℝ)
  let F (g : Perm V) := exp (log n * sample u a x c g)
  have he (g : Perm V) : F g ≤ n :=
    (exp_le_exp.mpr (mul_le_of_le_one_right
      (by unfold n; linarith only [hL] : 0 ≤ log n) (sample_range w a x c g).2)).trans_eq
      (exp_log hn)
  have hj : ({a, x} : Finset V).card ≤ width (Fintype.card V) := by
    apply le_trans _ (width_two hL)
    rw [card_insert_of_notMem (by simp [hne.symm]), card_singleton]
  have hh := W.approx {a, x} hj (fun g => n⁻¹ * F g) (by
    intro g h e
    simp only [F, sample, stat, e a (by simp), e x (by simp)]) (by
      intro g
      have hpos : 0 < n := hn
      have hfg : 0 ≤ F g := (exp_pos _).le
      rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ hpos, mul_one]
      exact he g)
  rw [Prob.E_mul, Prob.E_mul,← mul_sub] at hh
  have hu := (inv_mul_le_iff₀ hn).mp (le_of_abs_le hh)
  change W.κ.E F ≤ exp 100
  have hl : W.ρ.E F ≤ 10 := false_model W w hn hL hX ha hx hne c
  linarith only [hl, hu, small_error hn hL, Real.add_one_le_exp 100]

open WordBall Hexagon BoundaryDecay

/-- The filtered set `(ball S R).filter (fun g => onTuple i g P = P)` used by `HexPrefix`. -/
def fixball (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :=
  (ball S R).filter (fun g => onTuple i g P = P)

lemma mem_fixball {c : Perm V} :
    c ∈ fixball S R P ↔ c ∈ ball S R ∧ fixes P c := by
  rw [fixball, mem_filter]
  exact and_congr_right fun _ => ⟨fun h j => congrArg (fun X : Tuple V i => X j) h,
    fun h => Function.Embedding.ext h⟩

lemma apart_word (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12 * R))
    (hc : C ⊆ fixball S (2 * R) P) : apart (outside P) C := by
  intro a ha c hcc hac
  obtain ⟨ha, haf⟩ := mem_fixball.mp (hc ha)
  obtain ⟨hcc, hcf⟩ := mem_fixball.mp (hc hcc)
  have hq : a⁻¹ * c ∈ ball S (12 * R) :=
    ball_mono (by omega : 2 * (2 * R) ≤ 12 * R) (quotient_mem hs hcc ha)
  have hn : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
  have hd : 51 * Fintype.card V < 100 * (a⁻¹ * c).supportFinset.card :=
    lt_of_not_ge fun h => hsmall ⟨_, hq, hn, h⟩
  have he : (a⁻¹ * c).supportFinset = (outside P).filter (fun y => c y ≠ a y) := by
    ext y
    have ht : (a⁻¹ * c) y = y ↔ c y = a y := a.symm_apply_eq
    rw [Perm.mem_supportFinset_iff, mem_filter, ne_eq, ht]
    refine ⟨fun h => ⟨mem_outside.mpr ?_, h⟩, And.right⟩
    rintro j rfl
    exact h ((hcf j).trans (haf j).symm)
  rw [← he]
  have h : 51 * (Fintype.card V : ℝ) < 100 * (a⁻¹ * c).supportFinset.card := by exact_mod_cast hd
  linarith only [h, Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

include W w hn hL hX hα in
theorem lemma_eight (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12 * R))
    (hc : C ⊆ fixball S (2 * R) P) {b : ℕ} (hb : 100 * (b : ℝ) ≤ log (Fintype.card V))
    (ha : 1000 ≤ b * α) :
    C.card ^ (b + 1) ≤ 2 * (fixball S (8 * R) P).card ^ b := by
  have ht : Tests (outside P) W.κ C u α :=
    ⟨fun c h _ => maps_out (mem_fixball.mp (hc h)).2,
      fun _ h _ h' => true_expect W w hn hL hα h h',
      fun _ h _ h' hne c _ => false_expect W w hn hL hX h h' hne c⟩
  refine code_bound ht hn (by linarith only [hL]) hb ha (apart_word hs hsmall hc) _ ?_
  intro c h d hd g hg
  obtain ⟨h, hcf⟩ := mem_fixball.mp (hc h)
  obtain ⟨hd, hdf⟩ := mem_fixball.mp (hc hd)
  refine mem_fixball.mpr ⟨ball_mono (by omega : 2 * R + (4 * R + 2 * R) ≤ 8 * R)
    (WordBall.mul_mem (WordBall.inv_mem hs h) (WordBall.mul_mem (W.supported g hg) hd)),?_⟩
  intro j
  change c.symm (g (d (P j))) = P j
  rw [hdf, (W.fixed g hg).1, c.symm_apply_eq]
  exact (hcf j).symm

end
end HexPrefix

end

-- HexPrefixResample.lean
section

/-! # Resampling a word after revealing its restriction to a set -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (p : Prob V) (q : Finset V) (g : Perm V)

/-- The uniform condition `∀ x ∈ q, a x = b x`. -/
def same (q : Finset V) (a b : Perm V) := ∀ x ∈ q, a x = b x

instance (q : Finset V) (a b : Perm V) : Decidable (same q a b) := by
  unfold same
  infer_instance

/-- The sum over `b` of `if same q g b then p.w b else 0`. -/
def part := ∑ b, if same q g b then p.w b else 0

lemma part_pos (hg : 0 < p.w g) : 0 < part p q g := by
  have H (b : Perm V) (_ : b ∈ (univ : Finset (Perm V))) :
      (0 : ℝ) ≤ if same q g b then p.w b else 0 := by
        split
        · exact p.nonneg b
        · exact le_rfl
  have he : same q g g := fun _ _ => rfl
  exact lt_of_lt_of_le (by simpa only [he,↓reduceIte] using hg)
    (single_le_sum H (mem_univ g))

/-- The numerical fresh used in the hex prefix estimate. -/
def fresh : Prob V where
  w b := if 0 < part p q g then
      (if same q g b then p.w b else 0) / part p q g
    else if b = g then 1 else 0
  nonneg b := by
    split
    · rename_i hp
      apply div_nonneg _ hp.le
      split
      · exact p.nonneg b
      · exact le_rfl
    · split <;> norm_num
  total := by
    by_cases h : 0 < part p q g
    · simp only [h,↓reduceIte,← sum_div]
      exact div_self h.ne'
    · simp [h]

lemma fresh_same (b : Perm V) (hb : (fresh p q g).w b ≠ 0) : same q g b := by
  by_contra h
  have hn : b ≠ g := fun e => h (by subst b; exact fun _ _ => rfl)
  simp [fresh, h, hn] at hb

theorem fresh_balance (b : Perm V) :
    p.w g * (fresh p q g).w b = p.w b * (fresh p q b).w g := by
  have hr : same q b g ↔ same q g b :=
    ⟨fun a x hx => (a x hx).symm, fun a x hx => (a x hx).symm⟩
  by_cases h : same q g b
  · have he : part p q g = part p q b := by
      have hi (u : Perm V) : same q g u ↔ same q b u :=
        ⟨fun a x hx => (h x hx).symm.trans (a x hx), fun a x hx => (h x hx).trans (a x hx)⟩
      simp only [part, hi]
    by_cases ht : 0 < part p q b
    · simp only [fresh, he, ht, h, hr,↓reduceIte]
      ring
    have hg := (p.nonneg g).eq_or_lt.resolve_right (fun e => ht (he ▸ part_pos p q g e))
    have hb := (p.nonneg b).eq_or_lt.resolve_right (fun e => ht (part_pos p q b e))
    simp [← hg,← hb]
  have h₁ : (fresh p q g).w b = 0 := by
    by_contra e; exact h (fresh_same p q g b e)
  have h₂ : (fresh p q b).w g = 0 := by
    by_contra e; exact h (hr.mp (fresh_same p q b g e))
  rw [h₁, h₂, mul_zero, mul_zero]

theorem resample (f : Perm V → ℝ) :
    p.E f = p.E (fun a => (fresh p q a).E f) := by
  unfold Prob.E
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm (f := fun a b => p.w a * (fresh p q a).w b * f b)]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ a, p.w b * (fresh p q b).w a * f b := by
      rw [← sum_mul,← mul_sum, Prob.total, mul_one]
    _ = _ := sum_congr rfl fun a _ => by rw [fresh_balance p q b a]

/-- The sum over `b` of `if b x = y then (fresh p q g).w b else 0`. -/
def row (x y : V) := ∑ b, if b x = y then (fresh p q g).w b else 0

lemma row_nn (x y : V) : 0 ≤ row p q g x y :=
  sum_nonneg fun b _ => by
    split
    · exact (fresh p q g).nonneg b
    · exact le_rfl

lemma row_one (x : V) : ∑ y, row p q g x y = 1 := by
  unfold row
  rw [sum_comm]
  simpa only [sum_ite_eq, mem_univ,↓reduceIte] using (fresh p q g).total

lemma row_le (x y : V) : row p q g x y ≤ 1 :=
  (single_le_sum (fun z _ => row_nn p q g x z) (mem_univ y)).trans_eq (row_one p q g x)

theorem row_sum (x : V) (f : V → ℝ) :
    (∑ y, row p q g x y * f y) = (fresh p q g).E (fun b => f (b x)) := by
  simp only [row, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ,↓reduceIte]
  rfl

theorem row_outside {x y : V} (hx : x ∉ q) (hy : 0 < row p q g x y) :
    y ∉ q.image g := by
  rintro he
  obtain ⟨u, hu, rfl⟩ := mem_image.mp he
  have h : row p q g x (g u) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    split
    · rename_i hb
      by_contra hne
      exact hx ((b.injective (hb.trans (fresh_same p q g b hne u hu))) ▸ hu)
    · rfl
  exact hy.ne' h

end
end HexPrefix

end

-- HexPrefixSplit.lean
section

/-! # Factor the law of ahb at a revealed prefix

Only the image set under hb needs to be contained in the set on
which the restriction of a is sampled. There is no uniformity
assumption on the choice of this larger set.
-/
namespace HexPrefix
open Finset Equiv Law LowDegree
noncomputable section

/-- The extend data used by `HexPrefix`, carrying `d`, `nn`, `one`, `sub`. -/
structure Extend (V : Type) [Fintype V] [DecidableEq V] where
  /-- The `d` component of `Extend`, of type `Finset V → Finset V → ℝ`. -/
  d : Finset V → Finset V → ℝ
  nn : ∀ y q, 0 ≤ d y q
  one : ∀ y, ∑ q, d y q = 1
  sub : ∀ y q, d y q ≠ 0 → y ⊆ q

/-- The trial given by `Perm V × Finset V × Perm V`. -/
abbrev Trial (V : Type) := Perm V × Finset V × Perm V
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (μ σ : Prob V) (D : Extend V)

lemma swap_E (f : Perm V → Perm V → ℝ) :
    μ.E (fun a => σ.E (f a)) = σ.E (fun b => μ.E (fun a => f a b)) := by
  simp only [Prob.E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma congr_E (f g : Perm V → ℝ) (he : ∀ u, μ.w u ≠ 0 → f u = g u) :
    μ.E f = μ.E g := by
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : μ.w u = 0
  · simp only [hu, zero_mul]
  rw [he u hu]

/-- The filtered set `(univ.filter fun i : Fin k => i.val < j.val).image X` used by `HexPrefix`. -/
def pre (X : Tuple V k) (j : Fin k) :=
  (univ.filter fun i : Fin k => i.val < j.val).image X

omit [Fintype V] in
lemma pre_mem (X : Tuple V k) (j i : Fin k) (h : i.val < j.val) : X i ∈ pre X j :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

omit [Fintype V] in
lemma pre_next (X : Tuple V k) (j : Fin k) : X j ∉ pre X j := by
  intro h
  obtain ⟨i, hi, he⟩ := mem_image.mp h
  obtain rfl := X.injective he
  exact lt_irrefl _ (mem_filter.mp hi).2

/-- The draw given by `σ.w t.1 * (D.d (Y.image t.1) t.2.1 * μ.w t.2.2)`. -/
def draw (Y : Finset V) (t : Trial V) :=
  σ.w t.1 * (D.d (Y.image t.1) t.2.1 * μ.w t.2.2)

/-- The trans given by `row μ t.2.1 t.2.2 (t.1 x) y`. -/
def trans (t : Trial V) (x y : V) := row μ t.2.1 t.2.2 (t.1 x) y

/-- The output given by `t.2.2 * (t.1 * b)`. -/
def output (b : Perm V) (t : Trial V) := t.2.2 * (t.1 * b)

lemma draw_sum (Y : Finset V) (f : Trial V → ℝ) :
    (∑ t, draw μ σ D Y t * f t) =
      σ.E (fun h => ∑ q, D.d (Y.image h) q * μ.E (fun a => f (h, q, a))) := by
  simp only [draw, Prob.E, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma draw_one (Y : Finset V) : ∑ t, draw μ σ D Y t = 1 := by
  simpa only [mul_one, Prob.E_const, D.one] using draw_sum μ σ D Y (fun _ => 1)

lemma mix_E (q s : Finset V) (a h b : Perm V) (x : V) (f : V → ℝ) :
    (∑ y, mix (row μ s b x) (trans μ (h, q, a)) y * f y) =
      (fresh μ s b).E (fun v => (fresh μ q a).E (fun u => f (u (h (v x))))) := by
  simp only [mix, trans, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum, row_sum]

variable (X : Tuple V k) (j : Fin k) (F : Perm V → V → ℝ)
    (hf : ∀ a b, agree X j.val a b → F a = F b)

/-- The sum over `y` of `mix (row μ (pre X j) b (X j)) (trans μ t) y * F (output b t) y`. -/
def term (X : Tuple V k) (j : Fin k) (F : Perm V → V → ℝ)
    (b : Perm V) (t : Trial V) :=
  ∑ y, mix (row μ (pre X j) b (X j)) (trans μ t) y * F (output b t) y

include hf in
lemma fixed_draw (b h : Perm V) (q : Finset V)
    (hq : ((pre X j).image b).image h ⊆ q) :
    μ.E (fun a => term μ X j F b (h, q, a)) =
    (fresh μ (pre X j) b).E
      (fun v => μ.E (fun u => F (u * (h * v)) ((u * (h * v)) (X j)))) := by
  let M := fresh μ (pre X j) b
  let A (v u : Perm V) := F (u * (h * v)) ((u * (h * v)) (X j))
  have he (a : Perm V) : term μ X j F b (h, q, a) =
      M.E (fun v => (fresh μ q a).E (A v)) := by
    unfold term
    rw [mix_E]
    apply congr_E
    intro v hv
    apply congr_E
    intro u hu
    have hg : agree X j.val (output b (h, q, a)) (u * (h * v)) := by
      intro i hi
      have hs := pre_mem X j i hi
      change a (h (b (X i))) = u (h (v (X i)))
      rw [← fresh_same μ (pre X j) b v hv (X i) hs]
      exact fresh_same μ q a u hu _ (hq (mem_image_of_mem h (mem_image_of_mem b hs)))
    rw [hf _ _ hg]
    rfl
  simp_rw [he]
  rw [swap_E μ M]
  exact congr_E M _ _ fun v _ => (resample μ q (A v)).symm

include hf in
theorem factor (b : Perm V) :
    (∑ t, draw μ σ D ((pre X j).image b) t * term μ X j F b t) =
    (fresh μ (pre X j) b).E
      (fun v => σ.E (fun h => μ.E (fun u => F (u * (h * v)) ((u * (h * v)) (X j))))) := by
  rw [draw_sum, swap_E (fresh μ (pre X j) b) σ]
  apply congr_E
  intro h _
  let Y := ((pre X j).image b).image h
  let r := (fresh μ (pre X j) b).E
    (fun v => μ.E (fun u => F (u * (h * v)) ((u * (h * v)) (X j))))
  refine Eq.trans (b := ∑ q, D.d Y q * r) (sum_congr rfl fun q _ => ?_) ?_
  · by_cases e : D.d Y q = 0
    · change D.d Y q * _ = _
      rw [e, zero_mul, zero_mul]
    exact congrArg (D.d Y q * ·) (fixed_draw μ X j F hf b h q (D.sub Y q e))
  · rw [← sum_mul, D.one, one_mul]

include hf in
theorem split_product :
    ((μ.thenP σ).thenP μ).E (fun u => F u (u (X j))) =
      μ.E (fun b => ∑ t, draw μ σ D ((pre X j).image b) t * term μ X j F b t) := by
  rw [Prob.E_thenP, Prob.E_thenP, resample μ (pre X j)]
  exact congr_E μ _ _ fun b _ => (factor μ σ D X j F hf b).symm

end
end HexPrefix

end

-- HexPrefixSum.lean
section

/-! # Summing the squared loss across the prefix

Use the difference of two consecutive reciprocals. The price is linear
in η even when the final prefix reaches (1−η)T.
-/
namespace HexPrefix
open Real Finset
noncomputable section
variable {η T L : ℝ} {k : ℕ}

/-- The rate given by `η * T / (100 * (T-i))`. -/
def rate (η T : ℝ) (i : ℕ) := η * T / (100 * (T-i))

lemma gap_length (hp : 0 < η) (ht : 0 < T) (hk : (k : ℝ) ≤ (1 - η) * T) :
    0 < η * T ∧ η * T ≤ T-k :=
  ⟨mul_pos hp ht, by linarith only [hk]⟩

lemma rate_nn (hp : 0 < η) (ht : 0 < T) (hk : (k : ℝ) ≤ (1 - η) * T) (i : Fin k) :
    0 ≤ rate η T i.val := by
  have hg := gap_length hp ht hk
  have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
  have hh : 0 < T-i.val := by linarith only [hg.1, hg.2, hi]
  unfold rate
  positivity

lemma reciprocal (x : ℝ) (hx : 1 < x) :
    1 / x ^ 2 ≤ 1 / (x-1) - 1 / x := by
  have hp : 0 < x := zero_lt_one.trans hx
  have hm : 0 < x-1 := by linarith only [hx]
  field_simp
  linarith only [hx]

theorem sum_rate (hp : 0 < η) (ht : 0 < T) (hk : (k : ℝ) ≤ (1 - η) * T) :
    (∑ i : Fin k, rate η T i.val ^ 2) ≤ η * T / 10000 := by
  let F (i : ℕ) := 1 / (T-i)
  have hg := gap_length hp ht hk
  have hs (i : Fin k) :
      rate η T i.val ^ 2 ≤ ((η * T) ^ 2 / 10000) * (F (i.val + 1) - F i.val) := by
    have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast (show i.val + 1 ≤ k from i.isLt)
    have hh : 1 < T-i.val := by linarith only [hg.1, hg.2, hi]
    unfold F
    rw [Nat.cast_succ,← sub_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal _ hh) (by positivity))
    unfold rate
    have hx := zero_lt_one.trans hh
    exact le_of_eq (by field_simp; norm_num)
  refine (sum_le_sum (s := univ) fun i _ => hs i).trans ?_
  rw [← mul_sum, telescope F]
  have h0 : 0 ≤ F 0 := by simp [F, ht.le]
  have hh : F k - F 0 ≤ 1 / (η * T) :=
    (sub_le_self _ h0).trans (one_div_le_one_div_of_le hg.1 hg.2)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (η * T) ^ 2 / 10000)).trans_eq
    (by field_simp)

theorem sum_cost (hp : 0 < η) (ht : 0 < T) (hl : 0 < L) (hL : 100 ≤ η * L)
    (hk : (k : ℝ) ≤ (1 - η) * T) (hk' : T / 2 ≤ k) :
    (∑ i : Fin k, (6 + L * rate η T i.val ^ 2)) ≤ η * k * L / 3 := by
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (sum_rate hp ht hk) hl.le,
    mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk' (mul_pos hp hl).le, Nat.cast_nonneg (α:=ℝ) k]

theorem log_threshold (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L / log L) ≤ T) : 10000000000 ≤ log T := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < log L := by linarith only [ha]
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < L / (10 : ℝ) ^ 12)
  rw [log_div hl.ne' (by norm_num), log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht)
  apply (le_div_iff₀ hp).mpr
  linarith only [ha, h₁, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]

theorem parameters (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L / log L) ≤ T) (hu : T ≤ exp L) (he : η = (log T / L) / 100000000)
    (hk : k = ⌊(1 - η) * T⌋₊) :
    0 < T ∧ 0 < η ∧ 100 ≤ η * L ∧ T / 2 ≤ k ∧ (k : ℝ) ≤ (1-η) * T := by
  have hl : 0 < L := by linarith only [hL]
  have hp := (exp_pos _).trans_le ht
  have hlog := log_threshold hL ha ht
  have hlog' := (log_le_iff_le_exp hp).mpr hu
  have hη : 0 < η := by
    rw [he]
    have h : 0 < log T := by linarith only [hlog]
    positivity
  have hx : log T / L * L = log T := div_mul_cancel₀ _ hl.ne'
  have hx' := (div_le_one hl).mpr hlog'
  have hb := Hexagon.Last.prefix_bounds hL ht hu hx (hk.trans (by rw [he]))
  refine ⟨hp, hη,?_, hb.2.1,?_⟩
  · rw [he]; linarith only [hx, hlog]
  rw [hk]
  exact Nat.floor_le (mul_nonneg (by linarith only [he, hx']) hp.le)

end
end HexPrefix

end

-- HexPrefixView.lean
section

/-! # Conditioning the predictor on the two stages of a word

The observation i determines the law of the first image. A finer
observation t determines the transition and the output prefix.
Exceptional observations may be priced separately through e.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] {k : ℕ}

/-- The number of ordered injective tuples of length `k` in the vertex set. -/
abbrev size (V : Type) [Fintype V] (k : ℕ) :=
  (Fintype.card (Tuple V k) : ℝ)

omit [DecidableEq V] in
lemma loss_le {n : ℝ} {p : V → ℝ} (hn : 1 < n) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) : loss n p ≤ log n := by
  have hu (x : V) : p x ≤ 1 := (single_le_sum (fun z _ => hp z) (mem_univ x)).trans_eq ht
  refine (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (excess_le hn (hp x) (hu x)) (hp x)).trans_eq ?_
  rw [← sum_mul, ht, one_mul]

/-- The view data used by `HexPrefix`, carrying `X`, `w`, `p`, `h`, `B`. -/
structure View (ν : Prob V) (j : Fin k) (a : ℝ)
    (I J : Type) [Fintype I] [Fintype J] where
  /-- The `X` component of `View`, of type `I → Tuple V k`. -/
  X : I → Tuple V k
  /-- The `w` component of `View`, of type `I → ℝ`. -/
  w : I → ℝ
  /-- The `p` component of `View`, of type `I → V → ℝ`. -/
  p : I → V → ℝ
  /-- The `h` component of `View`, of type `I → J → ℝ`. -/
  h : I → J → ℝ
  /-- The `B` component of `View`, of type `I → J → V → V → ℝ`. -/
  B : I → J → V → V → ℝ
  /-- The `g` component of `View`, of type `I → J → Perm V`. -/
  g : I → J → Perm V
  /-- The `e` component of `View`, of type `I → ℝ`. -/
  e : I → ℝ
  wn : ∀ i, 0 ≤ w i
  wt : ∑ i, w i = size V k
  pn : ∀ i x, 0 ≤ p i x
  pt : ∀ i, ∑ x, p i x = 1
  hn : ∀ i t, 0 ≤ h i t
  ht : ∀ i, ∑ t, h i t = 1
  bn : ∀ i t x y, 0 ≤ B i t x y
  bu : ∀ i t x y, B i t x y ≤ 1
  en : ∀ i, 0 ≤ e i
  et : ∑ i, w i * (e i * (log (Fintype.card V) + 1)) ≤ size V k
  input : ∑ i, w i * loss (Fintype.card V) (p i) ≤ size V k * (a * log (Fintype.card V))
  rows : ∀ i x, 0 < p i x →
    ∑ t, h i t * loss (Fintype.card V) (B i t x) ≤ (a + e i) * log (Fintype.card V)
  pair : ∀ i x z, x ≠ z → 0 < p i x → 0 < p i z →
    ∑ t, h i t * collision (Fintype.card V) (B i t x) (B i t z) ≤ 4 + e i
  split : ∀ f : Tuple V k → Perm V → V → ℝ,
    (∀ X u v, agree X j.val u v → f X u = f X v) →
    (∑ Y, ν.E (fun u => f Y u (u (Y j)))) =
      ∑ i, w i * ∑ t, h i t * ∑ y, mix (p i) (B i t) y * f (X i) (g i t) y

variable {ν : Prob V} {j : Fin k} {a : ℝ} (v : View ν j a I J)
    (hn : 1 < (Fintype.card V : ℝ))

include hn in
lemma predict (X : Tuple V k) (g : Perm V) {p : V → ℝ} (hp : ∀ y, 0 ≤ p y) :
    (∑ y, p y * log ((Fintype.card V : ℝ) * guess ν X j g y)) ≤
      loss (Fintype.card V) p + 1 := by
  refine (sum_le_sum (s := univ) fun y _ => score_le (zero_lt_one.trans hn)
    (hp y) (guess_nn ν X j g y)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (guess_total ν X j g)

include hn in
lemma conditional (i : I) :
    (∑ t, v.h i t * ∑ y, mix (v.p i) (v.B i t) y *
      log ((Fintype.card V : ℝ) * guess ν (v.X i) j (v.g i t) y)) ≤
    loss (Fintype.card V) (v.p i) * a + 5 + v.e i * (log (Fintype.card V) + 1) := by
  have h (t : J) (y : V) : 0 ≤ mix (v.p i) (v.B i t) y :=
    sum_nonneg fun x _ => mul_nonneg (v.pn i x) (v.bn i t x y)
  refine (sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left
    (predict (ν:=ν) (j:=j) hn (v.X i) (v.g i t) (h t)) (v.hn i t)).trans ?_
  simp only [mul_add, mul_one, sum_add_distrib, v.ht]
  have hp := mean_product hn (v.pn i) (v.pt i) (v.hn i) (v.bn i) (v.bu i)
    (add_nonneg (by norm_num) (v.en i)) (v.rows i) (v.pair i)
  linarith only [hp, mul_le_mul_of_nonneg_right (loss_le hn (v.pn i) (v.pt i)) (v.en i)]

include hn v in
theorem view_score (ha : 0 ≤ a) :
    (∑ X, ν.E (score ν X j)) ≤ size V k * (6 + log (Fintype.card V) * a ^ 2) := by
  let f (X : Tuple V k) (g : Perm V) (y : V) :=
    log ((Fintype.card V : ℝ) * guess ν X j g y)
  have hf (X : Tuple V k) (u b : Perm V) (h : agree X j.val u b) :
      f X u = f X b := by unfold f; rw [guess_agree ν X j u h]
  unfold score
  rw [v.split f hf]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (conditional v hn i) (v.wn i)).trans ?_
  simp only [mul_add, sum_add_distrib,← mul_assoc,← sum_mul, v.wt]
  have he := v.et
  simp only [← mul_assoc,← sum_mul] at he
  linarith only [he, mul_le_mul_of_nonneg_right v.input ha]

end
end HexPrefix

end

-- HexRotationDrift.lean
section

/-! # The product center is approximately fixed

To estimate the projection of a translation, test against its
projection and use the bilinear estimate for the same average.
This eliminates the separate family of spectral projections.
-/
namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {F : I → End ℝ E} {b : I → E}
    {ε η δ M N : ℝ}

theorem projected_translation (T : End ℝ E) (z : E)
    (he : 0 ≤ ε) (hz : ‖z‖ ≤ M) (hT : Shrinks T)
    (hs : Stable T ε) (ht : ‖T z‖ ≤ η)
    (hf : ∀ x ∈ Q, ‖T x - x‖ ≤ 8 * ε * ‖x‖) :
    ‖Q.starProjection z‖ ≤ η + 9 * ε * M := by
  let y := Q.starProjection z
  have hy : y ∈ Q := Q.starProjection_apply_mem _
  have hM := (norm_nonneg _).trans hz
  have hη := (norm_nonneg _).trans ht
  by_cases hp : 0 < ‖y‖
  · change ‖y‖ ≤ _
    apply le_of_mul_le_mul_right _ hp
    have hid : ‖y‖^2 = ⟪z, y⟫ := by
      have ha := Q.inner_starProjection_left_eq_right z y
      rw [Q.starProjection_eq_self_iff.mpr hy] at ha
      exact (real_inner_self_eq_norm_sq y).symm.trans ha
    have h₁ := (abs_real_inner_le_norm z (T y-y)).trans
      (mul_le_mul hz (hf y hy) (norm_nonneg _) hM)
    rw [inner_sub_right] at h₁
    have h₂ := (abs_real_inner_le_norm (T z) (T y)).trans
      (mul_le_mul ht (hT y) (norm_nonneg _) hη)
    have h₃ := (hs z y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz he) (norm_nonneg _))
    rw [← sq, hid]
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1]
  exact (not_lt.mp hp).trans (by positivity)

theorem fixes_origin (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (hm : 0 ≤ M) (he : 0 ≤ ε) (i : I) (hs : Stable (F i) ε) (ht : ‖F i (b i)‖ ≤ η)
    (hc : ∀ j, Swaps (F i) (F j) ε)
    (ha : ∀ j, ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η)
    (L : List I) (hl : (L.length : ℝ) * M ≤ N)
    (hQ : ∀ x, ‖chain F L x - Q.starProjection x‖ ≤ ε * ‖x‖)
    (hx : ∀ x ∈ Q, ‖F i x - x‖ ≤ 8 * ε * ‖x‖) :
    ‖b i + F i (origin F b L) - origin F b L‖ ≤
      L.length * (η + ε * N) + (η + 10 * ε * M) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (origin F b L + chain F L (b i)) _).trans
    (add_le_add (origin_swap hf hb hm he i hc ha L hl) ?_)
  rw [add_sub_cancel_left]
  have hp := projected_translation _ _ he (hb i) (hf i) hs ht hx
  have h₁ := (hQ (b i)).trans (mul_le_mul_of_nonneg_left (hb i) he)
  exact (norm_le_norm_sub_add _ (Q.starProjection (b i))).trans
    (by linarith only [hp, h₁])

theorem from_fixed_point (T : End ℝ E) (x c : E)
    (h : ‖c + T x - x‖ ≤ η) (hc : ‖T x - Q.starProjection x‖ ≤ δ) :
    ‖(x-c) - Q.starProjection (x-c)‖ ≤ η + δ := by
  calc
    _ ≤ ‖x-c - Q.starProjection x‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le (show BddBelow (Set.range (fun y : Q => ‖x-c-y.val‖)) from
        ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩) (Q.orthogonalProjectionOnto x)
    _ = ‖x - (c + T x) + (T x - Q.starProjection x)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le h) hc)

end HexRotation

end

-- HexRotationSlice.lean
section

/-! # Picking a proper subspace invariant up to small error

Conjugating by one inverse letter increases the depth by at most
one. That is exactly the spare depth built into the selection.
-/
namespace HexRotation
open RotationWord Module Scale
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/--
The selected data used by `HexRotation`, carrying `size`, `rank`, `shallow`, `close`,
`fixed`.
-/
structure Selected (A : Action J E) (w : List J) (m : ℕ) {P : ℕ}
    (L : List (Index J P)) (Q : Submodule ℝ E) : Prop where
  size : L.length ≤ P
  rank : finrank ℝ Q < finrank ℝ E
  shallow : ∀ i ∈ L, i.val.length < L.length
  close : ∀ x, ‖chain (average A w m) L x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖
  fixed : ∀ i : Index J P, i.val.length ≤ L.length →
    ∀ x ∈ Q, ‖average A w m i x - x‖ ≤ 8 * tau P 1600 * ‖x‖

namespace Source
variable {A : Action J E} {w : List J} {n P m : ℕ} (s : Source A w n P m)
include s

lemma rounded (L : List (Index J P)) :
    ∃ Q : Submodule ℝ E, L.length ≤ P + 1 →
      ∀ x, ‖chain (average A w m) L x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖ := by
  have he := (Scale.positive s.large 1650).le
  obtain ⟨Q, hQ⟩ := cycles_projection (rotor A w) (fun _ => m) (fun _ => s.pos) he he
    s.near_power (fun i j _ hi _ hj => s.swap_power i j hi hj) L
  exact ⟨Q, fun hl x => (hQ x).trans (mul_le_mul_of_nonneg_right (rounding s.large hl)
    (norm_nonneg x))⟩

theorem select (hr : finrank ℝ E ≤ P) :
    ∃ (L : List (Index J P)) (Q : Submodule ℝ E), Selected A w m L Q := by
  let z : Index J P := ⟨[], Nat.zero_le _⟩
  have he := (Scale.positive s.large 1600).le
  have hfirst (Q : Submodule ℝ E)
      (h : ∀ x, ‖average A w m z x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖) :
      finrank ℝ Q < finrank ℝ E := by
    have hgap : gap (rotor A w z) 1 = gap (A.rot w) 1 := by
      simpa only [rotor, spun, pow_one] using conjugated_gap A w z.val 1
    exact first_drop (rotor A w z) s.pos (s.near_power z)
      ((separation s.large s.degree s.size).trans_le (s.low.trans_eq hgap.symm)) he Q h
  have hh (L : List (Index J P)) :
      ∃ Q : Submodule ℝ E, L.length ≤ finrank ℝ E + 1 →
        ∀ x, ‖chain (average A w m) L x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖ := by
    obtain ⟨Q, hQ⟩ := s.rounded L
    exact ⟨Q, fun hl => hQ (by omega)⟩
  obtain ⟨L, Q, hl, hQ, hsh, hc, hf⟩ := selected s.contracts he (quarter s.large)
    (fun i : Index J P => i.val.length) z rfl hh hfirst
  exact ⟨L, Q, hl.trans hr, hQ, hsh, hc, hf⟩

variable {L : List (Index J P)} {Q : Submodule ℝ E}
    (q : Selected A w m L Q)
include q

theorem moves_in (a : J) (x : E) (hx : x ∈ Q) :
    ‖A.letter a x - Q.starProjection (A.letter a x)‖ ≤
      (1 + 8 * (L.length : ℝ)) * tau P 1600* ‖x‖ := by
  refine chain_invariant s.contracts (A.letter a) L q.close ?_ hx
  intro i hi y hy
  have hd : (A.rev a :: i.val).length ≤ L.length := q.shallow i hi
  let j : Index J P := ⟨A.rev a :: i.val, hd.trans q.size⟩
  have he : average A w m i (A.letter a y) = A.letter a (average A w m j y) :=
    cycle_transport A _ _ a (conjugated_swap A w i.val a) m y
  rw [he, norm_difference]
  exact q.fixed j hd y hy

theorem almost_commutes (a : J) (x : E) :
    ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
      tau P 1202 * ‖x‖ := by
  have hh := s.moves_in q (A.rev a)
  rw [A.undo] at hh
  have ht := Scale.positive s.large 1600
  have he : 0 ≤ (1 + 8 * (L.length : ℝ)) * tau P 1600 := mul_nonneg (by positivity) ht.le
  exact (projection_commutator _ he (s.moves_in q a) hh x).trans
    (mul_le_mul_of_nonneg_right (final_commutator s.large q.size) (norm_nonneg _))

end Source
end
end HexRotation

end

-- HexStartBase.lean
section

/-! # Only the first and last degrees need pointwise mixing -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}

lemma enlarge_radius {n t : ℕ} (hn : 1 ≤ n) (W : ℕ) :
    ⌊(W : ℝ) * log n ^ t⌋₊ ≤ W * n ^ t := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hu : log n ≤ n := (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.floor_le (by positivity)).trans (by gcongr)

lemma seed (h : Frame S) (hr : 1 ≤ R) :
    let W := R * (Fintype.card V) ^ 40
    ∃ σ ξ : Prob V, σ.Supported S W ∧ ξ.Supported S W ∧ Expands σ 6 ∧ Strong ξ 6 := by
  intro W
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have h₁ : 1 ≤ n := by omega
  have hm : Mix S (n ^ 30) 6 := six_mix h.symm h.nine_le h.nine
  obtain ⟨h6D, _, hd, _⟩ := start_degree n h.large h.logs
  obtain ⟨ξ, hξ, hξ'⟩ := amplify_five h.symm h.large
    ((Nat.cast_le.mpr h6D).trans hd) (le_trans (by decide : 6 ≤ 9) hn) hm
  obtain ⟨σ, hσ, hσ'⟩ := hm
  have hx : n ^ 40 ≤ W := Nat.le_mul_of_pos_left _ hr
  have hu : n ^ 30 ≤ W := (Nat.pow_le_pow_right h₁ (by decide : 30 ≤ 40)).trans hx
  have hv : ⌊((n ^ 30 : ℕ) : ℝ) * log n ^ 10⌋₊ ≤ W := by
    refine (enlarge_radius h₁ (n ^ 30)).trans ?_
    rw [← pow_add]
    exact hx
  exact ⟨σ, ξ, fun g hg => ball_mono hu (hσ g hg), fun g hg => ball_mono hv (hξ g hg),
    seed_expands σ hσ', hξ'⟩

lemma end_mix (h : Frame S) (hp : p.Supported S W) (he : Expands p k)
    (hk : (k : ℝ) ≤ log (Fintype.card V) ^ 3) : Mix S (W * (Fintype.card V) ^ 300) k := by
  let n := Fintype.card V
  let L := log n
  have hL : 4 ≤ L := le_trans (by norm_num) h.large
  have h1 : 1 ≤ L := by linarith
  have hl : 0 < L := by linarith
  have hW : W ≤ ⌊(W : ℝ) * L ^ 10⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg W) (one_le_pow₀ h1))
  have h₁ : (L ^ 120)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact hL.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 120))
  have hb (E : Finset (Tuple V k)) (hd : 2 * E.card ≤ Fintype.card (Tuple V k)) :
      (L ^ 120)⁻¹ * E.card ≤ boundary p E :=
    le_trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) (he E hd)
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  have radius_le : ⌊(W : ℝ) * L ^ 300⌋₊ ≤ W * (Fintype.card V) ^ 300 :=
    enlarge_radius (n := Fintype.card V) (t := 300) hn W
  have radius_mix := walk_mix (W := W) (k := k) p h.large (by linarith only [hk])
    (fun g hg => ball_mono hW (hp g hg)) (Five.gap p _ (by positivity) hb)
  obtain ⟨u, hu, hm⟩ := radius_mix
  refine ⟨u, ?_, hm⟩
  intro g hg
  exact ball_mono radius_le (hu g hg)

lemma end_cost {n D W : ℕ} (hn : 100 ≤ n) (hd : 6 ≤ D) (hd' : D ≤ n) (hw : 1 ≤ W) :
    W ≤ 100 * D * (W * n ^ 300) ∧ log (100 * D * (W * n ^ 300) : ℕ) ≤ log W + 302 * log n := by
  have hn' : 1 ≤ n := by omega
  have h₁ : W ≤ W * n ^ 300 := Nat.le_mul_of_pos_right _ (one_le_pow₀ hn')
  refine ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  have hp : 0 < D := by omega
  have h₀ : log 100 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h₂ : log D ≤ log n := log_le_log (by positivity) (by exact_mod_cast hd')
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  linarith only [h₀, h₂]

end
end Hexagon.Start

end

-- HexStartCut.lean
section

/-! # From separation to expansion

The choice of a large atom is the only information needed from the
separation argument. The third law is uniform on the original ball.
-/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}

/-- Errors are measured against the same relation, with unnormalised
counting measure on ordered tuples. -/
structure Cut (σ ξ ν : Prob V) (E : Finset (Tuple V (k + 1))) (ε : ℝ) : Prop where
  pos : 0 < E.card
  half : 2 * E.card ≤ Fintype.card (Tuple V (k + 1))
  expands : Expands σ k
  close : Strong ξ 6
  separate : Separated ν
  drift : boundary σ E ≤ ε * E.card
  low : boundary ξ E ≤ ε * E.card
  high : boundary ν E ≤ ε * E.card

/-- The uniform condition on separation used in the start argument. -/
def Separation (A C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {j : ℕ},
    let n := Fintype.card X
    let L := log n
    10 ^ 16 ≤ n → 100000000 ≤ L → 100000 ≤ log L → 6 ≤ j → j < base n →
    ∀ (σ ξ ν : Prob X) (E : Finset (Tuple X (j + 1))),
      Cut σ ξ ν E (1 / price C L j) → ∃ g, exp (-A * L ^ 2) ≤ ν.w g

lemma ball_support (S : Finset (Equiv.Perm V)) (R : ℕ) : (ballLaw S R).Supported S R := by
  intro g hg
  by_contra hn
  exact hg (by simp [ballLaw, hn])

lemma ball_separated (h : Frame S) (hns : ¬Small S (2 * R)) :
    Separated (ballLaw S R) := by
  have hn : NoSmall S R := by
    intro a ha he
    by_contra! ht
    exact hns ⟨a, ha, he, by simpa [Equiv.Perm.supportFinset] using ht⟩
  intro a b ha hb he
  have hf := agreements_lt h.symm hn ⟨a, ball_support S R a ha⟩ ⟨b, ball_support S R b hb⟩
    (fun h' => he (congrArg Subtype.val h'))
  change 100 * (univ.filter fun x => a x = b x).card < 49 * Fintype.card V at hf
  omega

theorem atom_lt {A H : ℝ} (h : Frame S) (ha : A < H)
    (hb : H * log (Fintype.card V) ≤ exponent S R) (g : Equiv.Perm V) :
    (ballLaw S R).w g < exp (-A * log (Fintype.card V) ^ 2) := by
  have hl : 0 < log (Fintype.card V) := by linarith only [h.large]
  have hp : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, WordBall.one_mem S R⟩)
  unfold exponent at hb
  have ht := (le_div_iff₀ hl).mp hb
  simp only [ballLaw]
  split
  · rw [← exp_log hp,← exp_neg, exp_lt_exp]
    linarith only [ht, mul_lt_mul_of_pos_right ha (pow_pos hl 2)]
  · exact exp_pos _

theorem combine {A H C : ℝ} (hs : Separation A C) (ha : A < H)
    (h : Frame S) (hb : H * log (Fintype.card V) ≤ exponent S R)
    (hns : ¬Small S (2 * R)) (hk : 6 ≤ k) (hk' : k < base (Fintype.card V))
    {σ ξ : Prob V} (hσ : Expands σ k) (hξ : Strong ξ 6) :
    ∀ E : Finset (Tuple V (k + 1)), 2 * E.card ≤ Fintype.card (Tuple V (k + 1)) →
      1 / (4 * price C (log (Fintype.card V)) k) * E.card ≤
        boundary (blend σ (blend ξ (ballLaw S R))) E := by
  intro E hd
  let ν := ballLaw S R
  by_contra! hf
  have he : 0 < E.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hf
    exact hf.not_ge (boundary_nonneg _ _)
  have h₁ := blend_boundary σ (blend ξ ν) E
  have h₂ := blend_boundary ξ ν E
  have h₃ := boundary_nonneg σ E
  have h₄ := boundary_nonneg ξ E
  have h₅ := boundary_nonneg ν E
  rw [show ∀ q : ℝ, 1 / (4 * q) = (1 / q) / 4 by intro q; ring] at hf
  have hc : Cut σ ξ ν E (1 / price C (log (Fintype.card V)) k) :=
    ⟨he, hd, hσ, hξ, ball_separated h hns, by linarith only [h₁, h₂, h₃, h₄, h₅, hf],
      by linarith only [h₁, h₂, h₃, h₄, h₅, hf], by linarith only [h₁, h₂, h₃, h₄, h₅, hf]⟩
  obtain ⟨g, hg⟩ := hs h.degree h.large h.logs hk hk' σ ξ ν E hc
  exact (atom_lt h ha hb g).not_ge hg

theorem amplify {q : ℝ} (hq : 1 ≤ q) (hp : p.Supported S W)
    (hb : ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
      1 / (4 * q) * E.card ≤ boundary p E) :
    ∃ u : Prob V, u.Supported S (rounds q * W) ∧ Expands u k := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hc, hc'⟩ := rounds_rate hq
  obtain ⟨u, hu, he⟩ := iterate_walk p hp _ hc (gap p _ (by positivity) hb) (rounds q)
  exact ⟨u, hu, expands_of_contract u fun f hf => (he f hf).trans
    (mul_le_mul_of_nonneg_right hc' (sum_nonneg fun _ _ => sq_nonneg _))⟩

end
end Hexagon.Start

end

-- HexStartGrow.lean
section

/-! # The polynomial-radius initial range

The first ball is kept fixed throughout the induction. Each extension
uses its uniform law, the original six-point law and a third law on
the current tuple length. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}

variable {A H C : ℝ}

theorem grow (hs : Separation A C) (ha : A < H) (hc : 1 ≤ C)
    (h : Frame S) (hr : 1 ≤ R) (hb : H * log (Fintype.card V) ≤ exponent S R)
    (hns : ¬Small S (2 * R)) :
    let n := Fintype.card V
    let L := log n
    let D := base n
    ∀ k, 6 ≤ k → k ≤ D →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + 40 * L + tariff C D k ∧
        ∃ p : Prob V, p.Supported S W ∧ Expands p k := by
  intro n L D
  let T := R * n ^ 40
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  have hL : 0 < L := h.pos
  have hD : L ≤ D := by
    have h₀ : (100 / alpha) * L ≤ (D : ℝ) := Nat.le_ceil _
    exact le_trans (le_mul_of_one_le_left hL.le (by norm_num [alpha, eta])) h₀
  obtain ⟨σ, ξ, hσ, hξ, hσ', hξ'⟩ := seed h hr
  have hT : R ≤ T := Nat.le_mul_of_pos_right R (one_le_pow₀ hn)
  have hT' : log T = log R + 40 * L := by
    unfold T L
    push_cast
    rw [log_mul (by positivity) (by positivity), log_pow]
    norm_num
  suffices ∀ k, 6 ≤ k → k ≤ D →
      ∃ W : ℕ, T ≤ W ∧ log W ≤ log R + 40 * L + tariff C D k ∧
        ∃ p : Prob V, p.Supported S W ∧ Expands p k by
    intro k hk hd
    obtain ⟨W, hw, hcost, he⟩ := this k hk hd
    exact ⟨W, hT.trans hw, hcost, he⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    exact ⟨T, le_rfl, hT'.le.trans (le_add_of_nonneg_right (tariff_nonneg hc _ _)), σ, hσ, hσ'⟩
  | succ k hk ih =>
    intro hkd
    obtain ⟨W, hw, hcost, p, hp, he⟩ := ih (by omega)
    let q := price C L k
    have hq : 1 ≤ q := price_ge hc hL.le _
    have hξw : ξ.Supported S W := fun g hg => ball_mono hw (hξ g hg)
    have hνw : (ballLaw S R).Supported S W :=
      fun g hg => ball_mono (hT.trans hw) (ball_support S R g hg)
    obtain ⟨u, hu, heu⟩ := amplify hq (blend_support hp (blend_support hξw hνw))
      (combine hs ha h hb hns hk hkd he hξ')
    have ht := rounds_pos hq
    refine ⟨rounds q * W, hw.trans (Nat.le_mul_of_pos_left W ht),?_, u, hu, heu⟩
    have hpw : 1 ≤ W := hr.trans (hT.trans hw)
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have hstep := tariff_step hc hL.le hD (show 1 ≤ k by omega)
    unfold q
    linarith only [hstep, hcost]

/-- The logarithmic radius cost of obtaining the initial mixing bound. -/
def cost (C : ℝ) : ℝ := 400 + (log (64000 * C ^ 2) + 240) * 10 ^ 21

lemma cost_ge (hc : 1 ≤ C) : 400 ≤ cost C := by
  have hl : 0 ≤ log (64000 * C ^ 2) := log_nonneg (by nlinarith)
  unfold cost
  linarith

theorem initial (hs : Separation A C) (ha : A < H) (hc : 1 ≤ C) :
    Initial H (cost C) := by
  intro V _ _ S n h R hr hb
  let D := base n
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  by_cases hsm : Small S (2 * R)
  · refine ⟨2 * R, by omega,?_, Or.inl hsm⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
    change log 2 + log R ≤ log R + cost C * L
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hL,
      mul_le_mul_of_nonneg_right (cost_ge hc) hl.le]
  obtain ⟨hd, hDn, hD3, hD⟩ := start_degree n h.large h.logs
  change 6 ≤ D at hd
  change D ≤ n at hDn
  change (D : ℝ) ≤ 10 ^ 21 * L at hD
  obtain ⟨W, hw, hw', p, hp, he⟩ := grow hs ha hc h hr hb hsm D hd le_rfl
  obtain ⟨hw₁, hw₂⟩ := end_cost hn hd hDn (hr.trans hw)
  have mixed := end_mix h hp he hD3
  have ready := bootstrap_mix h.symm h.large hd hDn mixed
  let target := 100 * D * (W * n ^ 300)
  have hlower : R ≤ target := hw.trans hw₁
  have hcard : Fintype.card V = n := rfl
  have hready : Sixteen.Ready S target D :=
    Eq.mp (congrArg (fun degree => Sixteen.Ready S (100 * D * (W * degree ^ 300)) D) hcard) ready
  refine ⟨target, hlower, ?_, Or.inr hready⟩
  have hb' : 0 ≤ log (64000 * C ^ 2) + 240 := add_nonneg (log_nonneg (by nlinarith)) (by norm_num)
  change log W ≤ log R + 40 * L + tariff C D D at hw'
  change log _ ≤ log W + 302 * L at hw₂
  change log _ ≤ log R + cost C * L
  unfold cost
  linarith only [hw₂, hw', hl, tariff_end C D, mul_le_mul_of_nonneg_left hD hb']

end
end Hexagon.Start

end

-- HexVarianceAct.lean
section

/-! # Controlling repeated labels by tuple expansion -/
namespace Hexagon.Variance
open Law LowDegree Observe Finset Equiv Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {σ : Prob V}

/-- The index given by `Tuple V r × (V × V) × (V × V)`. -/
abbrev Index (V : Type) (r : ℕ) := Tuple V r × (V × V) × (V × V)
/-- The relabel given by `(onTuple r g).prodCongr ((g.prodCongr g).prodCongr (g.prodCongr g))`. -/
def relabel (g : Perm V) : Perm (Index V r) :=
  (onTuple r g).prodCongr ((g.prodCongr g).prodCongr (g.prodCongr g))

omit [Fintype V] [DecidableEq V] in
lemma relabel_mul (g u : Perm V) (x : Index V r) :
    relabel (g * u) x = relabel g (relabel u x) := rfl

omit [DecidableEq V] in
lemma support (hn : r + 3 + 1 ≤ Fintype.card V) (y : Index V r) :
    ∃ t : Tuple V (r + 3 + 1), ∀ g u, onTuple _ g t = onTuple _ u t → relabel g y = relabel u y :=
      by
  classical
  obtain ⟨X, ⟨i, j⟩, x, z⟩ := y
  let A := insert z (fringe X i j x)
  have ha : A.card ≤ r + 3 + 1 := by
    unfold A fringe
    have h := card_insert_le z (insert x (insert i (insert j (univ.map X))))
    have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
    have h₂ := card_insert_le i (insert j (univ.map X))
    have h₃ := card_insert_le j (univ.map X)
    have h₄ : (univ.map X).card = r := by simp
    omega
  obtain ⟨B, hb, hc⟩ := exists_superset_card_eq ha hn
  let e : ↥B ≃ Fin (r + 3 + 1) := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)
  let t : Tuple V (r + 3 + 1) := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨t, fun g u he => ?_⟩
  have hu (v : V) (hv : v ∈ A) : g v = u v := by
    let w : ↥B := ⟨v, hb hv⟩
    have ht : t (e w) = v := by
      change (e.symm (e w)).val = v
      rw [e.symm_apply_apply]
    have h := congrArg (fun p : Tuple V (r + 3 + 1) => p (e w)) he
    change g (t (e w)) = u (t (e w)) at h
    rwa [ht] at h
  refine Prod.ext (Function.Embedding.ext fun l => hu (X l) ?_)
    (Prod.ext (Prod.ext (hu i ?_) (hu j ?_)) (Prod.ext (hu x ?_) (hu z ?_)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_map.mpr ⟨l, mem_univ l, rfl⟩))))
  all_goals simp [A, fringe]

lemma symm_invariant (H : Tuple V r → PairOp V) : invariant (symm H) := by
  intro g X i j x z
  exact uniform_change g (fun u => H (onTuple r u X) (u i) (u j) (u x) (u z))

/-- The translate given by `fun i j x z => H (g i) (g j) (g x) (g z)`. -/
def translate (H : PairOp V) (g : Perm V) : PairOp V :=
  fun i j x z => H (g i) (g j) (g x) (g z)

theorem orbit_pairs (hn : r + 3 + 1 ≤ Fintype.card V) (h : Expands σ (r + 3 + 1))
    (H : Tuple V r → PairOp V) :
    ∑ X, dist (H X) (symm H X) ≤
      800 * σ.E (fun g => ∑ X, dist (H X) (translate (H (onTuple _ g X)) g)) := by
  have hh := orbit h relabel relabel_mul (support hn)
    (fun t => H t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
  simp only [Fintype.sum_prod_type] at hh
  exact hh

end
end Hexagon.Variance

end

-- HexVarianceBound.lean
section

/-! # Symmetrizing after taking square roots

The uniform average is invariant at every pattern of coincidences.
Only k-tuple expansion for the original law enters its squared error.
-/
namespace Hexagon.Variance
open Finset Equiv Law LowDegree Four.Scale Observe Factor Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {σ : Prob V}

omit [DecidableEq V] in
lemma moved (A B : Kernel V) (g : Perm V) :
    dist (root A) (translate (root B) g) ≤ 2 * frob A (pull B g) := by
  let p : Perm (Test V) := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  have h := after_rename (column A) (column B) (g.prodCongr g) p
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s t =>
    (column A s t - column B ((g.prodCongr g) s) (p t)) ^ 2)] at h
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem variance (hn : r + 3 + 1 ≤ Fintype.card V) (h : Expands σ (r + 3 + 1))
    (G : (Fin r → V) → Kernel V) :
    let H := fun X : Tuple V r => root (G X)
    ∑ X, prefixWeight X * dist (H X) (symm H X) ≤
      1600*∑ X : Tuple V r, prefixWeight X * σ.E (fun g => frob (G X) (pull (G (g ∘ X)) g)) := by
  intro H
  have hu := orbit_pairs hn h H
  have he : σ.E (fun g => ∑ X, dist (H X) (translate (H (onTuple _ g X)) g)) ≤
      σ.E (fun g => 2*∑ X : Tuple V r, frob (G X) (pull (G (g ∘ X)) g)) := by
    refine E_mono σ fun g => ?_
    rw [mul_sum]
    exact sum_le_sum fun X _ => moved _ _ _
  rw [Prob.E_mul] at he
  have hh : (∑ X : Tuple V r, σ.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) =
      σ.E (fun g => ∑ X : Tuple V r, frob (G X) (pull (G (g ∘ X)) g)) := by
    simpa only [one_mul] using mean_E (fun _ : Tuple V r => 1) σ
      (fun X g => frob (G X) (pull (G (g ∘ X)) g))
  simp only [prefixWeight,← mul_sum]
  rw [mul_left_comm (1600 : ℝ), hh]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu, he]) (by positivity)

end
end Hexagon.Variance

end

-- HexVarianceDefect.lean
section

/-! # The Frobenius error of the two coefficients

The exceptional set is needed only on the input side. If a pair is
admissible and neither equal to the output nor its reversal, one of
its coordinates is fresh relative to the output and all other labels.
-/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}

lemma entry_sum (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r) (H : PairOp V) :
    defect H a b ≤ dist H (f X) + fresh X H + fresh X (flip H) +
      2 * invalid X H + 2 * invalid X (model a b) := by
  have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun z _ =>
      entries_le hd X H i j x z
  simp only [sum_add_distrib,← mul_sum] at ht
  rw [fresh_flip]
  exact ht

lemma defect_aux (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hu : 2 * (r + 3) ≤ Fintype.card V) (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    let n := (Fintype.card V : ℝ)
    defect H a b ≤ 61 * dist H (f X) + 30 / n * lines G +
      60 * ((r : ℝ) + 3) / n * kernelMass G + 2 * bad X G + 2 * invalid X (model a b) := by
  intro n
  have hr : sums H = 0 := right_sums h hz
  have hl : sums (flip H) = lines G := left_sums h
  have h₁ := fresh_le X H (f X) (hi.fringe_right X) hu
  have h₂ := fresh_le X (flip H) (flip (f X)) (hi.fringe_left X) hu
  have h₃ := entry_sum hd X H
  dsimp only at h₁ h₂
  rw [hr, mul_zero, add_zero, h.mass] at h₁
  rw [(flip_back H (f X)).1, (flip_back H (f X)).2, hl, h.mass] at h₂
  rw [invalid_root X h] at h₃
  unfold n
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁, h₂, h₃]

end
end Hexagon.Variance

end

-- HexCodeSwap.lean
section

/-! # Exposing one fresh label

All labels are indexed by the product of positions and the alphabet.
Swapping a single label with an extra uniform point resamples this
entry of one list and leaves the other list fixed. -/
namespace Hexagon.Code
open Finset Function
noncomputable section

/-- The labels type represented by `Fin k × Letter → V`. -/
abbrev Labels (V : Type) (k : ℕ) := Fin k × Letter → V

variable {V : Type} {k : ℕ}

/-- The read given by `fun i => P (i, x i)`. -/
def read (P : Labels V k) (x : Word k) : Fin k → V := fun i => P (i, x i)

/-- The exchange data in the code construction. -/
def exchange {I : Type} [DecidableEq I] (i : I) :
    Equiv.Perm ((I → V) × V) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype V]

lemma resample {I : Type} [DecidableEq I] [Fintype I] (j : I) (f : (I → V) → ℝ) :
    (Fintype.card V : ℝ)*∑ P, f P = ∑ P, ∑ v, f (update P j v) := by
  have h := Equiv.sum_comp (exchange (V:=V) j) (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [exchange, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul,← mul_sum] at h
  exact h.symm

omit [Fintype V] in
lemma read_fresh (P : Labels V k) {x y : Word k} {i : Fin k}
    (h : x i ≠ y i) (v : V) :
    read (update P (i, y i) v) x = read P x := by
  funext j
  have hn : (j, x j) ≠ (i, y i) := by
    intro he
    obtain ⟨rfl, h'⟩ := Prod.mk.inj he
    exact h h'
  exact update_of_ne hn _ _

omit [Fintype V] in
lemma read_here (P : Labels V k) (y : Word k) (i : Fin k) (v : V) :
    read (update P (i, y i) v) y = update (read P y) i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [read]
  · have hn : (j, y j) ≠ (i, y i) := fun he => h (Prod.mk.inj he).1
    simp only [read, update_of_ne h, update_of_ne hn]

lemma joint_one (x y : Word k) (i : Fin k) (hi : x i ≠ y i)
    (a b : (Fin k → V) → ℝ) (D : ℝ) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ u, (∑ v, b (update u i v)) ≤ D) :
    (Fintype.card V : ℝ) * (∑ P : Labels V k, a (read P x) * b (read P y)) ≤
      D * ∑ P : Labels V k, a (read P x) := by
  rw [resample (i, y i), mul_sum]
  refine sum_le_sum fun P _ => ?_
  simp only [read_fresh P hi, read_here,← mul_sum]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb _) (ha _)

theorem joint (x y : Word k) (hxy : k < 2 * (diff x y).card)
    (a : (Fin k → V) → ℝ) (b : Fin k → (Fin k → V) → ℝ) (D : ℝ)
    (hd : 0 ≤ D) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ i u, (∑ v, b i (update u i v)) ≤ D)
    (hgood : ∀ u, k * a u ≤ 4 * ∑ i ∈ diff x y, b i u) :
    (Fintype.card V : ℝ) * (∑ P : Labels V k, a (read P x) * a (read P y)) ≤
      4 * D * ∑ P : Labels V k, a (read P x) := by
  have hk : 0 < (k : ℝ) := by
    have hm := card_le_univ (diff x y)
    rw [Fintype.card_fin] at hm
    exact Nat.cast_pos.mpr (by omega)
  let U := diff x y
  let B := ∑ P : Labels V k, a (read P x)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => ha _
  have hu : (U.card : ℝ) ≤ k := by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin k)
  have h₁ := sum_le_sum (s:=U) fun i hi => joint_one x y i (mem_filter.mp hi).2
    a (b i) D ha (hb i)
  rw [← mul_sum, sum_comm, sum_const, nsmul_eq_mul] at h₁
  have h₂ : (k : ℝ) * (∑ P, a (read P x) * a (read P y)) ≤
      4 * (∑ P, ∑ i ∈ U, a (read P x) * b i (read P y)) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun P _ => ?_
    rw [← mul_sum, mul_left_comm (k : ℝ), mul_left_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hgood (read P y)) (ha (read P x))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg hd hB)
  apply (mul_le_mul_iff_right₀ hk).mp
  unfold B at h₄
  linarith only [h₁, h₃, h₄]

end
end Hexagon.Code

end

end BabaiDiameter

namespace BabaiDiameter

-- HexCodeUniform.lean
section

/-! # Each selected list is uniform

Exchange its entries with an independent list. This gives all
single-list averages without computing the sizes of fibres. -/
namespace Hexagon.Code
open Finset
noncomputable section

variable {V : Type} {k : ℕ}

/-- The pool type represented by `Fin k × Letter → V`. -/
abbrev Pool (V : Type) (k : ℕ) := Fin k × Letter → V

/-- The select given by `P (i, x i)`. -/
def select (P : Pool V k) (x : Word k) (i : Fin k) := P (i, x i)

/-- The insert list given by `fun j => if x j.1 = j.2 then u j.1 else P j`. -/
def insertList (P : Pool V k) (x : Word k) (u : Fin k → V) : Pool V k :=
  fun j => if x j.1 = j.2 then u j.1 else P j

lemma insert_self (P : Pool V k) (x : Word k) (u : Fin k → V) :
    insertList (insertList P x u) x (select P x) = P := by
  funext j
  rcases j with ⟨i, a⟩
  by_cases h : x i = a
  · subst a
    simp [insertList, select]
  · simp [insertList, h]

lemma insert_read (P : Pool V k) (x : Word k) (u : Fin k → V) :
    select (insertList P x u) x = u := by
  funext j
  simp [select, insertList]

/-- The swap list data in the code construction. -/
def swapList (x : Word k) : Equiv.Perm (Pool V k × (Fin k → V)) where
  toFun p := (insertList p.1 x p.2, select p.1 x)
  invFun p := (insertList p.1 x p.2, select p.1 x)
  left_inv p := by simp only [insert_self, insert_read]
  right_inv p := by simp only [insert_self, insert_read]

variable [Fintype V]

theorem uniform (x : Word k) (f : (Fin k → V) → ℝ) :
    (Fintype.card V : ℝ) ^ k * (∑ P : Pool V k, f (select P x)) =
      (Fintype.card (Pool V k) : ℝ) * ∑ u, f u := by
  have h := Equiv.sum_comp (swapList (V:=V) x) (fun p => f p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [swapList, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul,← mul_sum] at h
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

lemma cons_sum (f : (Fin (k + 1) → V) → ℝ) :
    ∑ z, f z = ∑ x, ∑ u : Fin k → V, f (Fin.cons x u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => V)) f, Fintype.sum_prod_type]
  rfl

lemma pair_sum (f : (Fin (k + 2) → V) → ℝ) :
    ∑ z, f z = ∑ u : Fin k → V, ∑ z, ∑ x, f (Fin.cons z (Fin.cons x u)) := by
  rw [cons_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [cons_sum, sum_comm]

end
end Hexagon.Code

end

-- HexCutNumbers.lean
section

/-! # Error scale for the initial range

The rounding error from passing from injections to all lists is
absorbed by the same parameter as the degree surplus. -/
namespace Hexagon.Start
open Real Induct LowDegree WordBall
noncomputable section

/-- The fixed numerical constant used in the initial expansion estimate. -/
def startConstant : ℝ := ((10 : ℝ) ^ 200) ^ 10
/-- The error tolerance for the initial expansion argument at the given scale. -/
def tolerance (m : ℝ) : ℝ := 1 / (10 ^ 200 * m ^ 4)

lemma constant_ge : 1 ≤ startConstant := one_le_pow₀ (one_le_pow₀ (by norm_num))

lemma tolerance_eq (L : ℝ) (k : ℕ) :
    1 / price startConstant L k = (tolerance (scale L k)) ^ 10 := by
  unfold tolerance price startConstant
  rw [div_pow, one_pow, mul_pow,← pow_mul (scale L k)]

lemma tolerance_pos {m : ℝ} (hm : 1 ≤ m) : 0 < tolerance m := by
  have hp : 0 < m := by linarith
  unfold tolerance
  positivity

lemma tolerance_upper {m : ℝ} (hm : 1 ≤ m) :
    tolerance m * m ^ 4 = 1 / 10 ^ 200 := by
  have hp : 0 < m := by linarith
  unfold tolerance
  field_simp

lemma tiny {m : ℝ} (hm : 1 ≤ m) : tolerance m ≤ 1 / 10 ^ 200 := by
  rw [← tolerance_upper hm]
  exact le_mul_of_one_le_right (tolerance_pos hm).le (one_le_pow₀ hm)

lemma tuple_mass {n k : ℕ} {a : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (h : (k : ℝ) ^ 2 ≤ a * n) :
    (1-a) * (n : ℝ) ^ k ≤ n.descFactorial k := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₀ : (k : ℝ) / n ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hk)
  have h₁ := one_add_mul_le_pow (by linarith only [h₀] : -2 ≤ -((k : ℝ) / n)) k
  have h₂ : 1-a ≤ (1-(k : ℝ) / n) ^ k := by
    simp only [sub_eq_add_neg]
    have he : (k : ℝ) * ((k : ℝ) / n) ≤ a := by
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith only [h]
    linarith only [h₁, he]
  calc
    _ ≤ (1-(k : ℝ) / n) ^ k * n ^ k := by gcongr
    _ = (((n-k : ℕ) : ℝ)) ^ k := by
      rw [← mul_pow, Nat.cast_sub hk, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul]
    _ ≤ _ := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega : n-k ≤ n + 1-k) k).trans
        (Nat.pow_sub_le_descFactorial n k)

lemma allowance {n k : ℕ} (hn : 10 ^ 16 ≤ n) (hl : 100000000 ≤ log n)
    (hll : 100000 ≤ log (log n)) (hk : 6 ≤ k) (hk' : k < base n) :
    let m := scale (log n) k
    1 ≤ m ∧ k ≤ n ∧ (k : ℝ) ^ 2 ≤ tolerance m * n ∧ (k : ℝ) ≤ 10 ^ 21 * log n := by
  intro m
  let L := log n
  have hL : 100000000 ≤ L := hl
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL' : 0 < L := by linarith
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hb : 1 ≤ m := le_add_of_nonneg_right (div_nonneg hL'.le (Nat.cast_nonneg k))
  have hbig : (10 : ℝ) ^ 200 * 2 ^ 4 ≤ L := calc
    _ ≤ (1000 : ℝ) ^ 100 := by norm_num
    _ ≤ exp 1000 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 1000)) _
    _ = exp 100000 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL').mp hll
  have hu : L ^ 11 ≤ (n : ℝ) := by
    have he := log_le_sub_one_of_pos (show 0 < L / 12 by positivity)
    rw [log_div hL'.ne' (by norm_num)] at he
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow, Nat.cast_ofNat]
    change 11 * log L ≤ L
    linarith only [he, hL, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hm : m ≤ 2 * L := by
    change 1 + L / k ≤ 2 * L
    linarith only [div_le_self hL'.le hk₁, hL]
  obtain ⟨_, h₁, h₂, h₃⟩ := Sixteen.start_degree n hl hll
  have hh : (k : ℝ) ≤ L ^ 3 := (Nat.cast_le.mpr hk'.le).trans h₂
  have h₀ : 0 < m := zero_lt_one.trans_le hb
  refine ⟨hb, hk'.le.trans h₁,?_, (Nat.cast_le.mpr hk'.le).trans h₃⟩
  unfold tolerance
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (L ^ 3) ^ 2 * (10 ^ 200 * (2 * L) ^ 4) := by gcongr
    _ = (10 ^ 200 * 2 ^ 4) * L ^ 10 := by ring
    _ ≤ L * L ^ 10 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = L ^ 11 := by ring
    _ ≤ _ := hu

end
end Hexagon.Start

end

-- HexCutTrim.lean
section

/-! # Removing large fibres at a cost independent of the arity

Two projections have to be good for every surviving tuple. At the
other positions it is enough that nine tenths are good, so averaging
over the positions avoids a factor k. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

variable {I : Type} [Fintype I] [Nonempty I] {r : ℕ}

/-- The filtered set `univ.filter fun i => y ∈ B i` used by `Start`. -/
def exceptional {Y : Type} [DecidableEq Y] (B : I → Finset Y) (y : Y) : Finset I :=
  univ.filter fun i => y ∈ B i

/--
The filtered set `E.filter fun y => Fintype.card I < 10 * (exceptional B y).card` used by
`Start`.
-/
def frequent {Y : Type} [DecidableEq Y] (E : Finset Y) (B : I → Finset Y) : Finset Y :=
  E.filter fun y => Fintype.card I < 10 * (exceptional B y).card

lemma frequent_le {Y : Type} [DecidableEq Y] [Finite Y] (E : Finset Y) (B : I → Finset Y)
    {b : ℝ} (hb : ∀ i, ((B i).card : ℝ) ≤ b) :
    ((frequent E B).card : ℝ) ≤ 10 * b := by
  let := Fintype.ofFinite Y
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ (y : Y) : (exceptional B y).card = ∑ i, if y ∈ B i then 1 else 0 := by
    simp [exceptional]
  have h₂ (y : Y) : ((exceptional B y).card : ℝ) = ∑ i, bit (B i) y := by
    rw [h₁]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, bit]
  apply (mul_le_mul_iff_right₀ hI).mp
  calc
    _ = ∑ _y ∈ frequent E B, (Fintype.card I : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ frequent E B, (10 : ℝ) * (exceptional B y).card := by
      refine sum_le_sum fun y hy => ?_
      exact_mod_cast (mem_filter.mp hy).2.le
    _ ≤ ∑ y, (10 : ℝ) * (exceptional B y).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = 10*∑ i, ((B i).card : ℝ) := by
      simp only [← mul_sum, h₂]
      rw [sum_comm]
      simp only [bit_sum]
    _ ≤ 10*∑ _i : I, b := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by norm_num)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/--
The cleaned given by `E \ (discard E a s ∪ discard E a t ∪ frequent E (fun i => discard E a
(f i)))`.
-/
def cleaned (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) : Finset (Tuple V r) :=
  E \ (discard E a s ∪ discard E a t ∪ frequent E (fun i => discard E a (f i)))

lemma cleaned_loss (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) {b : ℝ}
    (hb : ∀ i : Fin k ↪ Fin r, ((discard E a i).card : ℝ) ≤ b) :
    (E.card : ℝ)-(cleaned E a s t f).card ≤ 12 * b := by
  let T := frequent E (fun i => discard E a (f i))
  let B := discard E a s ∪ discard E a t ∪ T
  have hT : (T.card : ℝ) ≤ 10 * b := frequent_le E _ fun i => hb _
  have h₁ : (E.card : ℝ) ≤ (cleaned E a s t f).card + B.card := by
    exact_mod_cast (card_le_card (show E ⊆ cleaned E a s t f ∪ B by
      intro x hx
      exact (em (x ∈ B)).elim (fun h => mem_union_right _ h)
        fun h => mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))).trans (card_union_le _ _)
  have h₂ : (B.card : ℝ) ≤ (discard E a s).card + ((discard E a t).card : ℝ) + T.card := by
    exact_mod_cast (card_union_le _ T).trans (Nat.add_le_add_right (card_union_le _ _) _)
  linarith only [hb s, hb t, hT, h₁, h₂]

omit [Nonempty I] in
lemma cleaned_structure (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) {z : Tuple V r} (hz : z ∈ cleaned E a s t f) :
    z ∈ E ∧ z ∉ discard E a s ∧ z ∉ discard E a t ∧
      10 * (exceptional (fun i => discard E a (f i)) z).card ≤ Fintype.card I := by
  obtain ⟨h, h'⟩ := mem_sdiff.mp hz
  simp only [mem_union, not_or] at h'
  exact ⟨h, h'.1.1, h'.1.2, le_of_not_gt fun hf => h'.2 (mem_filter.mpr ⟨h, hf⟩)⟩

lemma degree_cap {E F : Finset (Tuple V r)} {a : ℝ} (ha : 0 ≤ a)
    {i : Fin k ↪ Fin r} (hs : F ⊆ E) (h : ∀ z ∈ F, z ∉ discard E a i)
    (x : Tuple V k) : completions F i x ≤ (1 + a) * meanDegree E k := by
  by_cases hx : (F.filter fun z => i.trans z = x).Nonempty
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨hf, rfl⟩ := mem_filter.mp hz
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans ?_
    unfold meanDegree
    rw [← mul_div_assoc]
    exact le_of_not_gt fun he => h z hf (mem_filter.mpr ⟨hs hf, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  · rw [completions, not_nonempty_iff_eq_empty.mp hx, card_empty, Nat.cast_zero]
    unfold meanDegree
    positivity

end
end Hexagon.Start

end

-- HexDescent.lean
section

/-! # One rank drop suffices for the quadratic comparison -/
namespace Hexagon
open RotationWord HexRotation Finset Twenty Module Real
open scoped RealInnerProductSpace

variable {n P d : ℕ} {u h : ℝ}

theorem inner_budget (hn : 100 ≤ n) (he : P = n ^ 100000000000)
    (hu : u = (n : ℝ) ^ 1000000000) : Budget n P u := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  subst u
  refine ⟨hn, le_self_pow₀ h (by decide),?_,?_⟩
  · rw [he, Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ h (by decide)
  · rw [Real.log_pow]
    norm_num

theorem trace_floor (b : Budget n P u) (hl : 0 < log n) (hh : 1 / log n ≤ h)
    (hd : 1 ≤ d) : 1 ≤ (d : ℝ) * (h / 2) * u := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.degree)
  have hh' := (one_div_pos.mpr hl).trans_le hh
  have hs := add_one_le_exp (log n / 2)
  have he : (exp (log n / 2)) ^ 2 = n := by
    rw [sq,← Real.exp_add, add_halves, exp_log hn]
  have h₂ : 2 * log n ≤ u := by
    have ha := pow_le_pow_left₀ (by positivity) hs 2
    rw [he] at ha
    linarith only [ha, sq_nonneg (log n / 2-1), b.lower]
  have h₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [mul_assoc]
  apply one_le_mul_of_one_le_of_one_le h₁
  linarith only [mul_le_mul_of_nonneg_left h₂ hh'.le, (div_le_iff₀ hl).mp hh]

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}

end Hexagon

end

-- HexLastArrows.lean
section

/-! # Conditional bounds for a fresh source -/
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

/-- The n given by `(outside P).card`. -/
def N (P : Tuple V i) : ℝ := (outside P).card
/-- The scale given by `N P / w.d`. -/
def scale (w : Witness S R P) := N P / w.d

theorem speed (w : Witness S R P) :
    0 < (w.d : ℝ) ∧ (w.d : ℝ) ≤ N P ∧ N P ≤ 2 * (w.d : ℝ) ∧ 1 ≤ scale w ∧ scale w ≤ 2 := by
  have hm := w.many
  have hn : (outside P).card ≤ Fintype.card V := card_le_univ _
  have hd : 0 < (w.d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : N P ≤ 2 * (w.d : ℝ) := by
    unfold N
    exact_mod_cast (show (outside P).card ≤ 2 * w.d by omega)
  have hl : (w.d : ℝ) ≤ N P := by
    obtain ⟨g, _, hg⟩ := exists_ne_zero_of_sum_ne_zero (w.ρ.total.trans_ne one_ne_zero)
    obtain ⟨hfix, hsize⟩ := w.model g hg
    rw [← hsize]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    exact mem_outside.mpr (fun j he => Perm.mem_supportFinset_iff.mp hx (by rw [he, hfix j]))
  exact ⟨hd, hl, hu, (one_le_div hd).mpr hl, (div_le_iff₀ hd).mpr hu⟩

namespace Trace

theorem diag_sum (A : Trace V) (w : Witness S R P) :
    ∑ z ∈ outside P, (A.push z z).val w.ρ = (N P - w.d) * A.val w.ρ := by
  unfold val Prob.E
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : w.ρ.w g = 0
  · simp [hg]
  obtain ⟨hfix, hsize⟩ := w.model g hg
  have hsub : g.supportFinset ⊆ outside P := by
    intro x hx
    apply mem_outside.mpr
    intro j he
    subst x
    exact Perm.mem_supportFinset_iff.mp hx (hfix j)
  have hx : ((outside P).filter fun z => g z = z) = outside P \ g.supportFinset := by
    ext z
    simp
  have hle := card_le_card hsub
  simp only [push, mul_ite, mul_zero,← sum_filter, hx, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hsub, N]
  rw [Nat.cast_sub hle, hsize]

theorem diag_cost (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) :
    |N P * (A.push x x).val w.ρ - (N P - w.d) * A.val w.ρ| ≤
      A.seen.card * A.val w.ρ := by
  let f y := (A.push y y).val w.ρ
  have hle (y : V) : f y ≤ A.val w.ρ :=
    (single_le_sum (fun z _ => (A.push y z).pos w.ρ) (mem_univ y)).trans_eq (A.sum_out w.ρ y)
  have h (y) (hy : y ∈ outside P) :
      |f x - f y| ≤ if y ∈ A.seen then A.val w.ρ else 0 := by
    split
    · have hx0 : 0 ≤ f x := (A.push x x).pos _
      have hy0 : 0 ≤ f y := (A.push y y).pos _
      exact abs_le.mpr ⟨by linarith only [hx0, hle y], by linarith only [hy0, hle x]⟩
    · rename_i hne
      rw [show f y = f x from A.diag_eq w hx hy hx' hne, sub_self, abs_zero]
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul,← sum_filter, sum_const, nsmul_eq_mul] at hb
  rw [← A.diag_sum w]
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ hv => (mem_filter.mp hv).2))) (A.pos _))

theorem push_close (A : Trace V) (w : Witness S R P) (hA : A.seen.card + 2 ≤ width (Fintype.card V))
    (x y : V) :
    |(A.push x y).val w.κ - (A.push x y).val w.ρ| ≤ error (Fintype.card V) := by
  apply close
  exact (card_insert_le x _).trans ((Nat.succ_le_succ (card_insert_le y _)).trans hA)

/-- The sum over `y ∈ U` of `(A.push x y).val w.κ`. -/
def off (A : Trace V) (w : Witness S R P) (x : V) (U : Finset V) :=
  ∑ y ∈ U, (A.push x y).val w.κ

theorem small_set (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hA : A.seen.card + 2 ≤ width (Fintype.card V))
    (hn : 2 * ((A.seen.card : ℝ) + 1) ≤ N P) (U : Finset V) (hu : x ∉ U) :
    A.off w x U ≤ U.card * (2 * A.val w.κ / N P + 2 * error (Fintype.card V)) := by
  have hn' : 0 < N P := by linarith only [hn, Nat.cast_nonneg (α:=ℝ) A.seen.card]
  have hh := (abs_le.mp (A.close w (by omega))).1
  refine le_trans ?_ (show (∑ _y ∈ U, (2 * A.val w.κ / N P + 2 * error (Fintype.card V))) =
      U.card * (2 * A.val w.κ / N P + 2 * error (Fintype.card V)) by rw [sum_const,
        nsmul_eq_mul]).le
  refine sum_le_sum fun y hy => ?_
  have hz := A.edge w hx hx' (fun he => hu (he.symm ▸ hy))
  have hpos := (A.push x y).pos w.ρ
  change (N P-(A.seen.card : ℝ)-1) * (A.push x y).val w.ρ ≤ A.val w.ρ at hz
  have hb : (A.push x y).val w.ρ ≤ 2 * A.val w.κ / N P + error (Fintype.card V) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hn']
    have he := mul_le_mul_of_nonneg_right hn (show 0 ≤ error (Fintype.card V) from (Real.exp_pos
      _).le)
    linarith only [hz, mul_le_mul_of_nonneg_right hn hpos, hh, he,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.seen.card)
        (show 0 ≤ error (Fintype.card V) from (Real.exp_pos _).le)]
  linarith only [hb, (abs_le.mp (A.push_close w hA x y)).2]

theorem move (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hA : A.seen.card + 2 ≤ width (Fintype.card V))
    (hn : 2 * ((A.seen.card : ℝ) + 1) ≤ N P) :
    |N P * (A.val w.κ - (A.push x x).val w.κ) - w.d * A.val w.κ| ≤
      A.seen.card * A.val w.κ + 3 * N P * error (Fintype.card V) := by
  obtain ⟨hd, hlo, _⟩ := speed w
  obtain ⟨h₁, h₂⟩ := abs_le.mp (A.close w (by omega))
  obtain ⟨h₃, h₄⟩ := abs_le.mp (A.push_close w hA x x)
  obtain ⟨h₅, h₆⟩ := abs_le.mp (A.diag_cost w hx hx')
  have he : 0 ≤ error (Fintype.card V) := (Real.exp_pos _).le
  have hx1 : 0 ≤ N P - w.d := sub_nonneg.mpr hlo
  have hx2 : 0 ≤ N P := hd.le.trans hlo
  apply abs_le.mpr
  constructor <;> linarith only [h₅, h₆, mul_le_mul_of_nonneg_left h₁ hx1,
    mul_le_mul_of_nonneg_left h₂ hx1, mul_le_mul_of_nonneg_left h₃ hx2,
    mul_le_mul_of_nonneg_left h₄ hx2, mul_le_mul_of_nonneg_left h₁
      (Nat.cast_nonneg (α:=ℝ) A.seen.card), mul_le_mul_of_nonneg_right hn he, mul_nonneg hd.le he,
        he]

theorem pass (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen)
    (U : Finset V) (hu : x ∈ U) (hsub : U ⊆ outside P)
    {L u : ℝ} (hL : 10 ^ 16 ≤ L) (he : L = Real.log (Fintype.card V))
    (hn : 100 * L ≤ N P) (hscale : u * N P = 100 * L)
    (ha : (A.seen.card : ℝ) ≤ 4 * L) (hU : (U.card : ℝ) ≤ 2 * L) :
    let e := error (Fintype.card V)
    let Z := A.val w.κ
    |scale w * A.off w x (outside P \ U) - Z| ≤ u * Z + 20 * N P * e ∧
    ∀ Y : Finset V, x ∉ Y → (Y.card : ℝ) ≤ 2 * L → scale w * A.off w x Y ≤ u * Z + 20 * N P * e :=
      by
  intro e Z
  have hnn : 0 < N P := by linarith only [hL, hn]
  have hl : 0 < L := by linarith only [hL]
  have he' : 0 ≤ e := (Real.exp_pos _).le
  have hz : 0 ≤ Z := A.pos _
  have hne : 0 ≤ N P * e := mul_nonneg hnn.le he'
  obtain ⟨hd, _, _, hs, hs'⟩ := speed w
  have hw : A.seen.card + 2 ≤ width (Fintype.card V) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Nat.cast_add, Nat.cast_ofNat,← he]
    linarith only [ha, hL]
  have hn' : 2 * ((A.seen.card : ℝ) + 1) ≤ N P := by linarith only [hn, ha, hL]
  have hp : 0 ≤ scale w := zero_le_one.trans hs
  have hu' : 0 ≤ u := (pos_of_mul_pos_left (show 0 < u * N P by linarith only [hscale,
    hl]) hnn.le).le
  have hb (Y : Finset V) (hy : x ∉ Y) (hy' : (Y.card : ℝ) ≤ 2 * L) :
      scale w * A.off w x Y ≤ u * Z / 2 + 10 * N P * e := by
    have h0 := A.small_set w hx hx' hw hn' Y hy
    have h : scale w * A.off w x Y ≤ 2 * (2 * L * (2 * Z / N P + 2 * e)) :=
      mul_le_mul hs' (h0.trans (mul_le_mul_of_nonneg_right hy' (by positivity)))
        (sum_nonneg fun _ _ => (A.push x _).pos _) (by norm_num)
    have h1 : 2 * L * (2 * Z / N P) ≤ u * Z / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hnn]
      linarith only [congrArg (fun z => z * Z) hscale, mul_nonneg hl.le hz]
    linarith only [h, h1, mul_le_mul_of_nonneg_right hn he', hne]
  refine ⟨?_, fun Y hy hy' => (hb Y hy hy').trans
    (by linarith only [hne, mul_nonneg hu' hz])⟩
  have hm := A.move w hx hx' hw hn'
  have hscl : scale w = N P / w.d := rfl
  let b := (A.push x x).val w.κ
  have h₁ : |scale w * (Z-b)-Z| ≤ u * Z / 2 + 10 * N P * e := by
    apply (mul_le_mul_iff_left₀ hnn).mp
    have hh : (scale w * (Z-b)-Z) * N P = scale w * (N P * (Z-b)-w.d * Z) := by
      rw [hscl]; field_simp
    rw [← show ∀ t, |t * N P| = |t| * N P from fun t => by rw [abs_mul, abs_of_pos hnn],
      hh, abs_mul, abs_of_nonneg hp]
    have hh' := (mul_le_mul hs' hm (abs_nonneg _) (by norm_num))
    change scale w * |N P * (Z-b)-w.d * Z| ≤ 2 * ((A.seen.card : ℝ) * Z + 3 * N P * e) at hh'
    refine hh'.trans ?_
    have ha' := congrArg (fun t => t * Z) hscale
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hL, hn] : 1 ≤ N P) hne
    linarith only [ha', h2, mul_le_mul_of_nonneg_right ha hz, mul_nonneg hl.le hz, hne]
  have h₂ := hb (U.erase x) (notMem_erase _ _) ((Nat.cast_le.mpr (card_le_card (erase_subset _
    _))).trans hU)
  have hsum : A.off w x (outside P \ U) + (A.off w x (U.erase x) + b) = Z := by
    unfold off
    rw [sum_erase_add _ _ hu, sum_sdiff hsub]
    exact A.outside_sum w.κ (fun g hg => (w.fixed g hg).1) hx
  have h₃ := congrArg (scale w * ·) hsum
  have h₄ : 0 ≤ A.off w x (U.erase x) := sum_nonneg fun y _ => (A.push x y).pos _
  apply abs_le.mpr
  constructor <;> linarith only [h₃, h₂, (abs_le.mp h₁).1, (abs_le.mp h₁).2, mul_nonneg hp h₄,
    mul_nonneg hu' hz, hne]

end Trace
end
end Hexagon.Route

end

-- HexLastBoard.lean
section

/-! # Selecting a single board of short words -/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

/-- The letters given by `(univ : Finset Colour).toList.map b`. -/
def letters (b : Board V) := (univ : Finset Colour).toList.map b

theorem palette_length {α : Type} {n : ℕ} (b : Bool × Fin n → α) :
    ((univ : Finset (Bool × Fin n)).toList.map b).length = 2 * n := by
  rw [List.length_map, length_toList, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]

omit [Fintype V] [DecidableEq V] in
theorem length (b : Board V) : (letters b).length = 100000 := palette_length b

omit [Fintype V] [DecidableEq V] in
theorem mem_letters (b : Board V) (k : Colour) : b k ∈ letters b :=
  List.mem_map.mpr ⟨k, mem_toList.mpr (mem_univ _), rfl⟩

/-- The product over `k` of `p.w (b k)`. -/
def wt (p : Prob V) (b : Board V) := ∏ k, p.w (b k)

theorem wt_start (p : Prob V) (x : V) (b : Board V) :
    dens p (start x) (start x) b = wt p b := by
  simp [dens, start, cell, Trace.both, Trace.nil, wt]

theorem weight_one (p : Prob V) : ∑ b, wt p b = 1 := by
  have he := Fintype.prod_sum (κ:=fun _ : Colour => Perm V) (fun _ => p.w)
  simpa only [wt, p.total, prod_const_one] using he.symm

theorem wt_nn (p : Prob V) (b : Board V) : 0 ≤ wt p b :=
  prod_nonneg (fun _ _ => p.nonneg _)

theorem permitted (w : Witness S R P) (b : Board V) (hb : 0 < wt w.κ b) :
    ∀ g ∈ letters b, g ∈ WordBall.ball S (4 * R) ∧ ∀ j, g (P j) = P j := by
  intro g hg
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
  have h : w.κ.w (b k) ≠ 0 :=
    fun he => hb.ne' (prod_eq_zero (mem_univ k) he)
  exact ⟨w.supported _ h, (w.fixed _ h).1⟩

theorem reached (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V)
    (hx : B.x ∈ X) (y : V) (hy : row X a b r B y ≠ 0) :
    y ∈ X ∧ (orbits (letters b)).r B.x y := by
  induction r generalizing B with
  | zero =>
    have he : B.x = y := by
      by_contra h
      simp [row, travel, h] at hy
    rw [← he]
    exact ⟨hx, (orbits (letters b)).refl B.x⟩
  | succ r ih =>
    rw [row, travel] at hy
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hy).2
    obtain ⟨z, hz, hz'⟩ := exists_ne_zero_of_sum_ne_zero hj
    split at hz'
    · rename_i he
      obtain ⟨h₁, h₂⟩ := ih (B.next j z) (mem_sdiff.mp hz).1 hz'
      have h := gen_rel (mem_letters b (B.phase, j)) B.x
      rw [he] at h
      exact ⟨h₁, (orbits (letters b)).trans h h₂⟩
    exact False.elim (hz' rfl)

theorem pick {ι : Type} [Fintype ι] (p F : ι → ℝ) (M : ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hu : ∑ i, p i * F i ≤ M) :
    ∃ i, 0 < p i ∧ F i ≤ M := by
  by_contra! hf
  have hp : ∑ b, p b * M < ∑ b, p b * F b := by
    obtain ⟨b, hb', hb⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
    have he := (hn b).lt_of_ne hb.symm
    refine sum_lt_sum ?_ ⟨b, hb', mul_lt_mul_of_pos_left (hf b he) he⟩
    intro z _
    rcases (hn z).eq_or_lt with hz|hz
    · rw [← hz, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hf z hz).le hz.le
  rw [← sum_mul, ht, one_mul] at hp
  exact hp.not_ge hu

theorem choose (w : Witness S R P) (a B : ℝ) (r : ℕ) (hb : 0 < B)
    (hsize : 4 * ((outside P).card : ℝ) ≤ Real.log (Fintype.card V) ^ 2 * B)
    (h : ∀ x ∈ outside P,
      ∑ b : Board V, wt w.κ b * score B (row (outside P) a b r (start x)) ≤ 1 / 200) :
    Last.ShortOrbits S R P := by
  let p (b : Board V) x := row (outside P) a b r (start x)
  let F (b : Board V) := ∑ x ∈ outside P, score B (p b x)
  let M := ((outside P).card : ℝ) / 200
  have hu : ∑ b, wt w.κ b * F b ≤ M := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    unfold M
    ring
  obtain ⟨b, hb', hf⟩ := pick (wt w.κ) F M (wt_nn w.κ) (weight_one w.κ) hu
  obtain ⟨k, hk, t, Y, hy, hh⟩ := extract (outside P) (orbits (letters b)) B _ hb hsize (p b)
    (fun x hx => reached (outside P) a b r (start x) hx) hf
  rw [← Fintype.card_coe, Complement.card] at hy
  exact ⟨k, hk, letters b, length b, permitted w b hb', t, Y, hy, hh⟩

end
end Hexagon.Route.Path

end

-- HexLastDegrees.lean
section

/-! # The two possible recursive calls

A large first child pays directly for the last range. If the first
child is small, the middle range can afford another call. -/
namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen Middle
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {H C c : ℝ}

/-- The final cost given by `Last.cost (Last.coefficient c)`. -/
def finalCost (c : ℝ) := Last.cost (Last.coefficient c)

end
end Hexagon.Induct

end

-- HexLastShort.lean
section

/-! # Constant-cost growth from a mean error estimate

The old tuple length with floor parameter L^20 is used only for its
size. A single short-word count handles the larger fixed-point cap.
-/
namespace Hexagon.Early
open Real Induct Equiv Finset WordBall BoundaryDecay LowDegree Sixteen
noncomputable section

lemma lengths {t U : ℕ} {L : ℝ} (h : (4 * (t + 1) : ℝ) ≤ L ^ 12) :
    4 * U ≤ ⌊(U : ℝ) * L ^ 12⌋₊ ∧ 2 * (2 * U * t) ≤ ⌊(U : ℝ) * L ^ 12⌋₊ := by
  have hh : 4 * U * (t + 1) ≤ ⌊(U : ℝ) * L ^ 12⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg U))
  rw [Nat.mul_add, Nat.mul_one] at hh
  rw [show 2 * (2 * U * t) = 4 * U * t by ring]
  omega

theorem room (n : ℕ) (hL : 100000000 ≤ log n) (ha : 100000 ≤ log (log n)) :
    let L := log n
    let t := ⌊L / 2000⌋₊
    cap L < (2 : ℝ) ^ t ∧ ((2 : ℝ) ^ t) ^ 2 * cap L < n := by
  intro L t
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (Sixteen.two_le n hL))
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hsm := logs_small hl ha
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hu2 : log (2 : ℝ) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlo : L / 2000 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hup : (t : ℝ) ≤ L / 2000 := Nat.floor_le (by positivity)
  unfold cap
  constructor
  · rw [← lt_log_iff_exp_lt (by positivity), log_pow]
    linarith only [mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg t), hL, hlo, hsm]
  rw [← log_lt_log_iff (by positivity) hn, log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_exp, Nat.cast_ofNat]
  change 2 * ((t : ℝ) * log 2) + (log L) ^ 2 < L
  linarith only [mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg t), hL, hup, hsm]

/-- The cutoff given by `⌊T-1⌋₊ - ⌈10000 * log (L ^ 20)⌉₊ - 2`. -/
def cutoff (T L : ℝ) := ⌊T-1⌋₊ - ⌈10000 * log (L ^ 20)⌉₊ - 2

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}

theorem growth (h : Frame S) (hb : 10 ^ 30 * log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ 5 * log (Fintype.card V) ^ 4) (hf : Few S W)
    (p : Law.Prob V) (hp : p.Supported S (4 * W))
    (he : Ten.meanTV p (cutoff (exponent S W) (log (Fintype.card V))) ≤ 1 / 16) :
    let L := log (Fintype.card V)
    let T := exponent S W
    T * L + 1 / 10 ^ 8 * T * log L ≤ log (ball S (10 * (4 * W))).card := by
  intro L T
  let n := Fintype.card V
  let j := cutoff T L
  let t := ⌊L / 2000⌋₊
  have hL : 100000000 ≤ L := h.large
  have hn := Sixteen.two_le n hL
  obtain ⟨_, _, _, _, _, hl, hu, hnum⟩ := first_sizes n T (L ^ 20) hL hb ht le_rfl (floor_cap _ hL)
  obtain ⟨htj, ht', hN, _, _, hR, _⟩ := Twelve.sizes _ j hn hL hl hu
  obtain ⟨hlo, hhi⟩ := room n hL h.logs
  have hj : j ≤ n := by
    refine Nat.cast_le (α:=ℝ) |>.mp (le_trans ?_ (exp_upper S W h.nine_le))
    have hj' : j ≤ ⌊T-1⌋₊ := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    change 10 ^ 30 * L ≤ T at hb
    exact (Nat.cast_le.mpr hj').trans
      ((Nat.floor_le (by linarith only [hb, hL] : 0 ≤ T-1)).trans (by linarith only))
  have hy : ∃ x : Tuple V j, Ten.dist p x < 1 / 2 := by
    by_contra! hh
    have hz := Ten.av_mono hh
    have hc : (Fintype.card (Tuple V j) : ℝ) ≠ 0 := by
      rw [label_card]
      exact (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)).ne'
    change Ten.av (fun _ : Tuple V j => 1 / 2) ≤ Ten.meanTV p j at hz
    have hh' := hz.trans he
    rw [Ten.av, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc] at hh'
    norm_num at hh'
  obtain ⟨x, hx⟩ := hy
  have hrad : 2 * (2 * (4 * W) * t) ≤ rad W L 32 := by
    refine (lengths (U:=4 * W) hR).2.trans ?_
    have hw : 4 * W ≤ rad W L 20 := by
      simpa only [rad, pow_zero, mul_one] using
        rad_factor W hL (by decide : 4 ≤ 100000000) (by decide : 0 < 20)
    exact (Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
      (by positivity : 0 ≤ L ^ 12))).trans (rad_floor W 20 hL)
  obtain ⟨C, hC, hc, hB⟩ := Seed.code h.symm x (Eleven.many_images hp x hx) t ht' htj
    (fun g hg => hf g (ball_mono hrad hg)) (exp_pos _).le hlo hhi
  exact (hnum rfl).trans (Twelve.conclusion _ _ C _ hn hL hl hu hC hc hB)

end
end Hexagon.Early

end

-- HexLastSweep.lean
section

/-! # Improving either the retained law or the volume in the first range -/
namespace Hexagon.Early
open Induct Real Equiv WordBall Sixteen LowDegree BoundaryDecay
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W D : ℕ} {H : ℝ}

/-- The uniform condition on fast used in the early argument. -/
def Fast : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W D : ℕ),
    let L := log (Fintype.card V)
    let T := exponent S W
    Frame S → 1 ≤ W → 10 ^ 30 * L ≤ T → T ≤ 5 * L ^ 4 →
    D ≤ Fintype.card V → (T-D) * L ≤ T * (log L) ^ 2 → Sixteen.Ready S W D →
    NoSmall S W → Few S W →
    T * L + 1 / 10 ^ 8 * T * log L ≤ log (ball S (10 * (4 * W))).card

/--
The good given by `let n := Fintype.card V base n ≤ D ∧ (D : ℝ) ≤ 5 * log n ^ 4 ∧
Sixteen.Ready S W D`.
-/
def Good (S : Finset (Perm V)) (W D : ℕ) : Prop :=
  let n := Fintype.card V
  base n ≤ D ∧ (D : ℝ) ≤ 5 * log n ^ 4 ∧ Sixteen.Ready S W D

/-- The numerical done used in the early estimate. -/
def Done (S : Finset (Perm V)) (H : ℝ) (W : ℕ) : Prop :=
  let n := Fintype.card V
  Small S (2 * W) ∨ 4 * (mark n : ℝ) ≤ exponent S W ∨ Child S W H (19 * log (log n))

/-- The numerical action used in the early estimate. -/
def Action (S : Finset (Perm V)) (H : ℝ) (W D : ℕ) : Prop :=
  let L := log (Fintype.card V)
  (∃ U : ℕ, W ≤ U ∧ log U ≤ log W + 200 * log L ∧ Done S H U) ∨
    ∃ (U e : ℕ) (b : ℝ), W < U ∧ b ≤ log L ∧ log U ≤ log W + 200 * b ∧ Good S U e ∧
      (1 / 10 ^ 22) * (b * log L) ≤
        (log (exponent S U) + log e-(log (exponent S W) + log D)) * L

theorem improve (fast : Fast) (h : Frame S) (hw : 1 ≤ W)
    (hH : 10 ^ 30 ≤ H) (hT : H * log (Fintype.card V) ≤ exponent S W)
    (hg : Good S W D) (hn : ¬ Done S H W) : Action S H W D := by
  let n := Fintype.card V
  let L := log n
  let T := exponent S W
  let U := rad W L 100
  let J := ⌊(1-eta) * T⌋₊
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hl : 0 < L := h.pos
  have hnp : 1 ≤ (n : ℝ) := by exact_mod_cast ((by decide : 1 ≤ 9).trans h.nine_le)
  have hb : 10 ^ 30 * L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  have hp : 0 < T := by linarith only [hb, hl]
  obtain ⟨hbd, hdu, hr⟩ := hg
  obtain ⟨hm, htn, _⟩ := threshold n hL
  have ht : T ≤ 5 * L ^ 4 :=
    (le_of_not_ge (fun hh => hn (Or.inr (Or.inl hh)))).trans hm
  have hdn : D ≤ n := Nat.cast_le.mp (((hdu.trans htn).trans
    (rpow_le_rpow_of_exponent_le hnp (by norm_num : (1 : ℝ) / 10000 ≤ 1))).trans_eq (rpow_one _))
  have hd : (100 / alpha) * log (Fintype.card V) ≤ D :=
    (show (100 / alpha) * log n ≤ (base n : ℝ) from Nat.le_ceil _).trans (Nat.cast_le.mpr hbd)
  have hd0 : 0 < (D : ℝ) := hl.trans_le ((mark_bounds h).1.trans (Nat.cast_le.mpr hbd))
  have hWU : W < U := by have := two_rad W hL (by decide : 0 < 100); unfold U; omega
  have hlogU : log U ≤ log W + 200 * log L := rad_cost _ _ _ hw (by decide) hL
  by_cases hsmall : Small S (2 * U)
  · exact Or.inl ⟨U, hWU.le, hlogU, Or.inl hsmall⟩
  have hno : NoSmall S U := by
    intro g hg hne
    by_contra! hle
    apply hsmall
    refine ⟨g, hg, hne,?_⟩
    rwa [show g.supportFinset = Finset.univ.filter (fun x => g x ≠ x) by ext; simp]
  have hns := narrow hno hWU.le
  by_cases hfast : Few S W ∧ (T-D) * L ≤ T * (log L) ^ 2
  · have hv := fast S W D h hw hb ht hdn hfast.2 hr hns hfast.1
    let X := 10 * (4 * W)
    have hx : W < X := by unfold X; omega
    have hcost : log X ≤ log W + 200 * (1 : ℝ) := by
      have hx' := log_le_log (Nat.cast_pos.mpr (hw.trans hx.le) : 0 < (X : ℝ))
        (Nat.cast_le.mpr (show X ≤ 4000000 * W by unfold X; omega))
      linarith only [hx', constant_cost W hw]
    refine Or.inr ⟨X, D, 1, hx, by linarith only [ha], hcost,
      ⟨hbd, hdu, hr.mono hx.le le_rfl hdn⟩,?_⟩
    rw [add_sub_add_right_eq_sub, one_mul]
    refine log_gap hl hp (by linarith only [ha]) (by linarith only [log_le_sub_one_of_pos hl]) ?_
    change T * L + _ ≤ log (ball S X).card / L * L
    rw [div_mul_cancel₀ _ hl.ne']
    change T * L + _ ≤ log (ball S X).card at hv
    refine le_trans ?_ hv
    linarith only [mul_nonneg hp.le (by linarith only [ha] : 0 ≤ log L)]
  have by_degree (e : ℕ) (he : D ≤ e) (het : (e : ℝ) ≤ T) (her : Sixteen.Ready S U e)
      (hin : 1 / 10 ^ 22 * (log L) ^ 2 ≤ (log e-log D) * L) : Action S H W D := by
    refine Or.inr ⟨U, e, log L, hWU, le_rfl, hlogU, ⟨hbd.trans he, het.trans ht, her⟩,?_⟩
    have hm' := mul_le_mul_of_nonneg_right
      (log_le_log hp (exp_mono S hL hWU.le)) hl.le
    change (1 / 10 ^ 22) * (log L * log L) ≤ (log (exponent S U) + log e-(log T + log D)) * L
    linarith only [hm', hin]
  have hJ : (J : ℝ) ≤ (1-eta) * T := Nat.floor_le (mul_nonneg (by norm_num [eta]) hp.le)
  have hJT := hJ.trans (mul_le_of_le_one_left hp.le (by norm_num [eta]))
  have hcap := (hJT.trans (ht.trans htn)).trans
    (rpow_le_rpow_of_exponent_le hnp (by norm_num : (1 : ℝ) / 10000 ≤ 1 / 1000))
  rcases extend_law h.symm hns hL hd hdn hJ hcap hr with ⟨e, he, hej, hgap, her⟩ | ⟨hfull, _⟩
  · have he' := (Nat.cast_le.mpr hej).trans hJT
    have hen := Nat.cast_le.mp (he'.trans (exp_upper S W h.nine_le))
    exact by_degree e he.le he' (her.mono (rad_mono W hL (by decide : 10 ≤ 100)) le_rfl hen)
      (by linarith only [mul_le_mul_of_nonneg_right hgap hl.le, logs_le hl ha])
  by_cases hcf : Few S W
  swap
  · rcases tall h hH hT ht hno hfull hcf with hh|hc
    · exact Or.inr ⟨U, D, log L, hWU, le_rfl, hlogU, ⟨hbd, hdu, hr.mono hWU.le le_rfl hdn⟩, by
        rw [add_sub_add_right_eq_sub]; exact hh⟩
    · exact Or.inl ⟨_, rad_base W _ hL, rad_cost W _ _ hw (by decide) hL, Or.inr (Or.inr hc)⟩
  have hfar : T * (log L) ^ 2 ≤ (T-D) * L := le_of_not_ge (fun he => hfast ⟨hcf, he⟩)
  let k := ⌊T-1⌋₊ - ⌈10000 * log (cap L)⌉₊
  have hkt : (k : ℝ) ≤ T :=
    (Nat.cast_le.mpr (show k ≤ ⌊T-1⌋₊ from Nat.sub_le _ _)).trans
      ((Nat.floor_le (by linarith only [hb, hL] : 0 ≤ T-1)).trans (by linarith only))
  obtain ⟨hF, hf⟩ := cap_bounds n (zero_lt_one.trans_le hnp) hl ha
  obtain ⟨_, _, _, hloss, _⟩ := first_sizes n T _ hL hb ht hF hf
  change (T-(k : ℝ)) * L ≤ 1 / 10 ^ 8 * k * log (exp ((log L) ^ 2)) at hloss
  rw [log_exp] at hloss
  have hdt : (D : ℝ) ≤ T := by
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hfar, mul_nonneg hp.le (sq_nonneg (log L))]
  have hinc : D * L + 1 / 10 ^ 10 * D * ((log L) ^ 2) ≤ k * L := by
    linarith only [hloss, hfar, mul_le_mul_of_nonneg_right hdt (sq_nonneg (log L)),
      mul_le_mul_of_nonneg_right hkt (sq_nonneg (log L)), mul_nonneg hp.le (sq_nonneg (log L))]
  have hdk : D ≤ k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hinc, mul_nonneg hd0.le (sq_nonneg (log L))]
  obtain ⟨σ, hσ, hi, hmix⟩ := hfull
  have hk := approximate h.symm hns hL (by change 100000 * L ≤ T; linarith only [hb, hl]) ht
    rfl hF hf (fun g hg => hcf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hg)) hσ hi hmix
  exact by_degree k hdk hkt hk (log_gap hl hd0 (sq_nonneg _) (logs_le hl ha) hinc)

end
end Hexagon.Early

end

-- HexLastWalk.lean
section

/-! # Branching estimates for every exposed pair of paths -/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

/-- The factor given by `scale w / 50000`. -/
def factor (w : Witness S R P) : ℝ := scale w / 50000

theorem factor_nn (w : Witness S R P) : 0 ≤ factor w :=
  div_nonneg (zero_le_one.trans (speed w).2.2.2.1) (by norm_num)

/-- The active given by `B.Ok (outside P) (2 * c.L)`. -/
def active (c : Costs (Fintype.card V) (N P)) (B : Path V) :=
  B.Ok (outside P) (2 * c.L)

/-- The penalty given by `if x ∈ U then 2 / 50000 else 0`. -/
def penalty (x : V) (U : Finset V) : ℝ := if x ∈ U then 2 / 50000 else 0

theorem cell_bound (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B) (j : Shade)
    (Y : Finset V) (hy : B.x ∉ Y) (hy' : (Y.card : ℝ) ≤ 2 * c.L) :
    let Z := mass w.κ A B
    let E := 20 * N P * error (Fintype.card V)
    let F := fun y => mass w.κ A (B.next j y)
    let tot := scale w * ∑ y ∈ outside P \ B.used, F y
    let hit := scale w * ∑ y ∈ Y, F y
    tot ≤ 2 * Z ∧ hit ≤ 2 * Z ∧ (B.x ∉ (A.seen (B.phase, j)).seen →
      |tot-Z| ≤ c.u * Z + E ∧ hit ≤ c.u * Z + E) := by
  intro Z E F tot hit
  let T := A.cell B (B.phase, j)
  obtain ⟨a, ha0, ha1, hz, hnext⟩ := mass_next w.κ A B j
  have he (D : Finset V) : scale w * ∑ y ∈ D, F y = a * (scale w * T.off w B.x D) := by
    have hh (y) : F y = a * ((T.push B.x y).val w.κ) := hnext y
    simp only [hh, Trace.off,← mul_sum, mul_left_comm (scale w) a]
  have ht (D : Finset V) : scale w * ∑ y ∈ D, F y ≤ 2 * Z := by
    have hle : T.off w B.x D ≤ T.val w.κ :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => (T.push _ _).pos _)).trans_eq
        (T.sum_out _ _)
    rw [he, show Z = a * T.val w.κ from hz, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (speed w).2.2.2.2 hle
      (sum_nonneg (fun _ _ => (T.push _ _).pos _)) (by norm_num)) ha0
  refine ⟨ht _, ht _, fun hfresh => ?_⟩
  have hcard : (T.seen.card : ℝ) ≤ 4 * c.L := by
    have h := (card_union_le (A.seen (B.phase, j)).seen (B.seen (B.phase, j)).seen).trans
      (Nat.add_le_add (card_le_card (ha.small _)) (card_le_card (hb.small _)))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add]
    linarith only [ha.len, hb.len]
  have hx : B.x ∉ T.seen := fun hh => (mem_union.mp hh).elim hfresh (hb.fresh j)
  obtain ⟨h₁, h₂⟩ := T.pass w (hb.sub hb.mem) hx B.used hb.mem hb.sub
    c.large c.log_eq c.size c.scaled hcard hb.len
  have he0 : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num)
    ((speed w).1.le.trans (speed w).2.1)) (Real.exp_pos _).le
  have h₃ := mul_le_of_le_one_left he0 ha1
  unfold tot hit
  rw [he, he, show Z = a * T.val w.κ from hz,← mul_sub, abs_mul, abs_of_nonneg ha0]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ ha0).trans ?_
    change a * (c.u * T.val w.κ + E) ≤ _
    linarith only [h₃]
  · refine (mul_le_mul_of_nonneg_left (h₂ Y hy hy') ha0).trans ?_
    change a * (c.u * T.val w.κ + E) ≤ _
    linarith only [h₃]

theorem with_toll (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (D : Finset V) (hd : D ⊆ outside P) (r : ℕ) :
    let E := 20 * N P * error (Fintype.card V)
    let t := c.toll
    let a := scale w
    E + a * t r * D.card ≤ c.u * t (r + 1) := by
  intro E t a
  have hn : (D.card : ℝ) ≤ N P := Nat.cast_le.mpr (card_le_card hd)
  have hle : a * t r * D.card ≤ 2 * (t r) * N P :=
    mul_le_mul (mul_le_mul_of_nonneg_right (speed w).2.2.2.2 (c.toll_nn r))
      hn (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (c.toll_nn _))
  have h := c.fine r
  change E + 2 * N P * t r ≤ c.u * t (r + 1) at h
  linarith only [h, hle]

theorem aggregate (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B)
    (U : Finset V) (hu : ∀ k, (A.seen k).seen ⊆ U)
    (r : ℕ) (Y : Finset V) (hy : Y ⊆ outside P) (hy' : B.x ∉ Y)
    (b : ℝ) (hc : (b = 0 ∧ (Y.card : ℝ) ≤ 2 * c.L) ∨
      (b = 1 ∧ Y = outside P \ B.used)) :
    let Z := mass w.κ A B
    let t := c.toll
    let F := fun j y => mass w.κ A (B.next j y)
    factor w * (∑ j : Shade, ∑ y ∈ Y, (F j y + t r)) ≤
      (b + c.u + penalty B.x U) * (Z + t (r + 1)) := by
  intro Z t F
  let E := 20 * N P * error (Fintype.card V)
  let M := Z + t (r + 1)
  have hz : 0 ≤ Z := mass_nn _ _ _
  have ht : 0 ≤ t (r + 1) := c.toll_nn _
  have hm : 0 ≤ M := add_nonneg hz ht
  have h0 : 0 ≤ b := by rcases hc with h|h <;> linarith only [h.1]
  have he0 : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num)
    ((speed w).1.le.trans (speed w).2.1)) (Real.exp_pos _).le
  let pay j := scale w * (∑ y ∈ Y, (F j y + t r))
  have he := with_toll w c Y hy r
  change E + scale w * t r * Y.card ≤ c.u * t (r + 1) at he
  obtain ⟨k, hk⟩ := ha.uniq B.phase B.x
  let d (j : Shade) : ℝ := if j = k then if B.x ∈ U then 2 * M else 0 else 0
  have hpay (j : Shade) : pay j ≤ (b + c.u) * M + d j := by
    have h₁ : pay j = scale w * (∑ y ∈ Y, F j y) + scale w * t r * Y.card := by
      unfold pay
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    have hr : scale w * (∑ y ∈ Y, F j y) ≤ (b + c.u) * Z + E + d j := by
      have hh : (b + c.u) * Z ≥ 0 := mul_nonneg (add_nonneg h0 c.u_pos.le) hz
      have hnn : 0 ≤ d j := by unfold d; split_ifs <;> linarith only [hm]
      have hh' : scale w * (∑ y ∈ Y, F j y) ≤ 2 * Z ∧
          (B.x ∉ (A.seen (B.phase, j)).seen →
            scale w * (∑ y ∈ Y, F j y) ≤ (b + c.u) * Z + E) := by
        rcases hc with ⟨rfl, hcost⟩ | ⟨rfl, rfl⟩
        · obtain ⟨_, h₂, h₃⟩ := cell_bound w c A B ha hb j Y hy' hcost
          exact ⟨h₂, fun hf => by rw [zero_add]; exact (h₃ hf).2⟩
        obtain ⟨h₁, _, h₃⟩ := cell_bound w c A B ha hb j ∅ (by simp)
          (by simp; linarith only [c.large])
        refine ⟨h₁, fun hf => ?_⟩
        have h := (abs_le.mp (h₃ hf).1).2
        change scale w * (∑ y ∈ outside P \ B.used, F j y)-Z ≤ c.u * Z + E at h
        linarith only [h]
      by_cases hf : B.x ∈ (A.seen (B.phase, j)).seen
      · have hd : d j = 2 * M := by simp [d, hk _ hf, hu _ hf]
        unfold M at hd
        linarith only [hd, ht, hh, hh'.1, he0]
      exact (hh'.2 hf).trans (le_add_of_nonneg_right hnn)
    unfold M
    linarith only [h₁, hr, he, mul_nonneg h0 ht]
  have hsum := sum_le_sum (s:=univ) (fun j _ => hpay j)
  unfold pay d at hsum
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', ite_eq_left (mem_univ k)] at hsum
  rw [Nat.cast_ofNat] at hsum
  unfold factor
  change _ ≤ (b + c.u + penalty B.x U) * M
  unfold penalty
  split <;> rename_i hc' <;> simp only [hc',↓reduceIte] at hsum <;> linarith only [hsum]

theorem lesser (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) (B : Path V) (hb : active c B) (r : ℕ) :
    let Z := mass w.κ (start x) B
    let t := c.toll
    (1-c.u) * (Z-t (r + 1)) ≤ factor w * ∑ j : Shade, ∑ y ∈ outside P \ B.used,
      (mass w.κ (start x) (B.next j y) - t r) := by
  intro Z t
  let Y := outside P \ B.used
  let F j y := mass w.κ (start x) (B.next j y)
  let E := 20 * N P * error (Fintype.card V)
  have ha : active c (start x) := initial hx (by linarith only [c.large])
  have he := with_toll w c Y sdiff_subset r
  change E + scale w * t r * Y.card ≤ c.u * t (r + 1) at he
  have hlo (j : Shade) :
      (1-c.u) * (Z-t (r + 1)) ≤ scale w * ∑ y ∈ Y, (F j y-t r) := by
    have h := (cell_bound w c (start x) B ha hb j ∅ (by simp)
      (by rw [card_empty, Nat.cast_zero]; linarith only [c.large])).2.2 (by simp [start, Trace.nil])
    have h₁ := (abs_le.mp h.1).1
    change -(c.u * Z + E) ≤ scale w * (∑ y ∈ Y, F j y)-Z at h₁
    have h₂ : 2 * c.u * t (r + 1) ≤ t (r + 1) := by
      linarith only [mul_le_mul_of_nonneg_right c.u_small (c.toll_nn (r + 1)), c.toll_nn (r + 1)]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [h₁, h₂, he]
  have hsum := sum_le_sum (s:=univ) (fun j _ => hlo j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,← mul_sum] at hsum
  unfold factor
  change _ ≤ scale w / 50000 * ∑ j, ∑ y ∈ Y, (F j y-t r)
  linarith only [hsum]

theorem branches (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B)
    (r : ℕ) (hr : r ≤ c.r) :
    let Z := mass w.κ A B
    let t := c.toll
    factor w * (∑ j, ∑ y ∈ outside P \ B.used,
      (c.a r + (if y ∈ A.used then c.b r else 0)) * (mass w.κ A (B.next j y) + t r)) ≤
      (c.a (r + 1) + (if B.x ∈ A.used then c.b (r + 1) else 0)) * (Z + t (r + 1)) := by
  intro Z t
  let U := outside P \ B.used
  let Y := U.filter (fun y => y ∈ A.used)
  let M := Z + t (r + 1)
  let F j y := mass w.κ A (B.next j y) + t r
  let d := penalty B.x A.used
  have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
  have hU : U ⊆ outside P := sdiff_subset
  have hx : B.x ∉ U := fun h => (mem_sdiff.mp h).2 hb.mem
  have h₁ : factor w * (∑ j, ∑ y ∈ U, F j y) ≤ (1 + c.u + d) * M :=
    aggregate w c A B ha hb _ ha.small r U hU hx 1 (Or.inr ⟨rfl, rfl⟩)
  have hy : Y ⊆ U := filter_subset _ _
  have hy' : Y ⊆ A.used := fun _ h => (mem_filter.mp h).2
  have h₂ : factor w * (∑ j, ∑ y ∈ Y, F j y) ≤ (0 + c.u + d) * M :=
    aggregate w c A B ha hb _ ha.small r Y (hy.trans hU) (fun h => hx (hy h)) 0
      (Or.inl ⟨rfl, (Nat.cast_le.mpr (card_le_card hy')).trans ha.len⟩)
  have hsum :
      (∑ j, ∑ y ∈ U, (c.a r + (if y ∈ A.used then c.b r else 0)) * F j y) =
      c.a r * (∑ j, ∑ y ∈ U, F j y) + c.b r * (∑ j, ∑ y ∈ Y, F j y) := by
    unfold Y
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib,← sum_filter,← mul_sum]
  rw [hsum]
  obtain ⟨hp, hq, _⟩ := c.pos r
  have hle : c.a r * (1 + c.u + d) + c.b r * (0 + c.u + d) ≤
      c.a (r + 1) + (if B.x ∈ A.used then c.b (r + 1) else 0) := by
    obtain ⟨h₃, h₄, _⟩ := c.recurrence r hr
    unfold d penalty
    split <;> linarith only [h₃, h₄]
  change _ ≤ _ * M
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp),
    mul_le_mul_of_nonneg_left h₂ hq]) (mul_le_mul_of_nonneg_right hle hm)

end
end Hexagon.Route.Path

end

-- HexPeriods.lean
section

/-! # Two error scales for the same rotation words

The translation bound suffices at time P^4. To obtain the stronger
commutator estimate we forget the translations and use time P^9.
The proof of commutation from the earlier bound then applies directly.
-/
namespace Hexagon
open RotationWord Real Module
noncomputable section

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rotations given by `⟨A.letter, fun _ => 0, A.rev, A.undo⟩`. -/
def rotations (A : Action J E) : Action J E := ⟨A.letter, fun _ => 0, A.rev, A.undo⟩

lemma rotations_zero (A : Action J E) (v : List J) : (rotations A).shift v = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [Action.shift, ih, map_zero, add_zero]; rfl

variable [FiniteDimensional ℝ E] [Fintype J]
    {n P d : ℕ} {A : Action J E} {w : J → ℝ} {u h : ℝ}

end
end Hexagon

end

-- HexPrefixGain.lean
section

/-! # Choosing the same prefix for the image and the orbit argument -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree Eleven WordBall Hexagon Hexagon.Induct Diameter
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k R W : ℕ} {η T c : ℝ}
  {S : Finset (Perm V)} {ν : Prob V}

/--
The uniform condition `∀ j : Fin k, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J), Nonempty
(View ν j (rate η T j.val) I J)`.
-/
def Product (ν : Prob V) (k : ℕ) (η T : ℝ) : Prop :=
  ∀ j : Fin k, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
    Nonempty (View ν j (rate η T j.val) I J)

/--
The existence condition `∃ G : Finset (Tuple V k), size V k ≤ 2 * G.card ∧ ∀ X ∈ G,
Last.ShortOrbits S R X`.
-/
def Many (S : Finset (Perm V)) (R k : ℕ) : Prop :=
  ∃ G : Finset (Tuple V k), size V k ≤ 2 * G.card ∧ ∀ X ∈ G, Last.ShortOrbits S R X

theorem total_deficit (hn : 1 < (Fintype.card V : ℝ)) (hp : 0 < η) (ht : 0 < T)
    (hL : 100 ≤ η * log (Fintype.card V)) (hk : (k : ℝ) ≤ (1 - η) * T) (hk' : T / 2 ≤ k)
    (hs : ν.Supported S R) (hv : Product ν k η T) :
    ∑ X : Tuple V k, deficit S R X ≤ size V k * (η * k * log (Fintype.card V) / 3) := by
  refine (sum_le_sum (s := univ) fun X _ => deficit_score (zero_lt_one.trans hn) hs X).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_cost hp ht (log_pos hn) hL hk hk')
    (show 0 ≤ size V k from Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨I, J, iI, iJ, ⟨v⟩⟩ := hv j
  exact view_score v hn (rate_nn hp ht hk j)

theorem select_prefix (hn : 1 < (Fintype.card V : ℝ)) (hp : 0 < η) (ht : 0 < T)
    (hL : 100 ≤ η * log (Fintype.card V)) (hk : (k : ℝ) ≤ (1 - η) * T) (hk' : T / 2 ≤ k)
    (hkn : k ≤ Fintype.card V)
    (hs : ν.Supported S (3 * R)) (hv : Product ν k η T) (ho : Many S R k) :
    ∃ P : Tuple V k, (Fintype.card V : ℝ) ^ ((1-η) * k) ≤ (imagesOf S (3 * R) P).card ∧
      Last.ShortOrbits S R P := by
  obtain ⟨G, hg, hgo⟩ := ho
  have h : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hkn)
  have hn' := zero_lt_one.trans hn
  have hsize : 0 < size V k := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)
  let d := η * k * log (Fintype.card V)
  have hd : 0 < d := mul_pos (mul_pos hp (by linarith only [hk', ht])) (log_pos hn)
  by_contra! hfail
  have hb (X : Tuple V k) (hx : X ∈ G) : d ≤ deficit S (3 * R) X := by
    have he : ((imagesOf S (3 * R) X).card : ℝ) < (Fintype.card V : ℝ) ^ ((1-η) * k) :=
      lt_of_not_ge fun hw => hfail X hw (hgo X hx)
    rw [rpow_def_of_pos hn'] at he
    have hm := (log_lt_iff_lt_exp (image_pos _ _ _)).mpr he
    unfold d deficit
    linarith only [hm]
  have hj := (sum_le_sum hb).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ G)
    (fun X _ _ => deficit_nn S (3 * R) X)).trans (total_deficit hn hp ht hL hk hk' hs hv))
  rw [sum_const, nsmul_eq_mul] at hj
  change (G.card : ℝ) * d ≤ size V k * (d / 3) at hj
  linarith only [hj, mul_le_mul_of_nonneg_right hg hd.le, mul_pos hsize hd]

/-- The two remaining inputs use only one-point conditional estimates
and the existence of many short orbit covers. -/
def Evidence (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → ∀ R, W ≤ R →
        (n : ℝ) ^ (1 / log (log n)) ≤ exponent S R → ¬ Small S (12 * R) →
        let T := exponent S R
        let η := (log T / log n) / 100000000
        let k := ⌊(1-η) * T⌋₊
        ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + c * η) →
        (∃ ν : Prob V, ν.Supported S (3 * R) ∧ Product ν k η T) ∧ Many S R k

theorem prefix_of_evidence (h : Evidence c) : Induct.Prefix c := by
  intro V _ _ S n H W hw htarget hr R hWR hT hs T η k hv
  obtain ⟨⟨ν, hν, hp⟩, ho⟩ := h S H W hw htarget hr R hWR hT hs hv
  have hdeg : 9 ≤ n := H.nine_le
  have hn : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have hT' : exp (log n / log (log n)) ≤ T := by
    rw [rpow_def_of_pos hne, mul_one_div] at hT
    exact hT
  have hu : T ≤ exp (log n) := by
    rw [exp_log hne]
    exact Sixteen.exp_upper S R (by omega)
  obtain ⟨ht, he, hh, hk', hk⟩ := parameters H.large H.logs hT' hu
    (show η = _ from rfl) (show k = _ from rfl)
  have hkn : k ≤ n := by
    rw [exp_log hne] at hu
    exact Nat.cast_le.mp ((hk.trans (mul_le_of_le_one_left ht.le (by linarith only [he]))).trans hu)
  exact select_prefix hn he ht hh hk hk' hkn hν hp ho

end
end HexPrefix

end

-- HexPrefixScale.lean
section

/-! # Explicit constants in the entropy test -/
namespace HexPrefix
open Real Hexagon
noncomputable section

/-- The growth given by `1 / 1000000000000`. -/
def growth : ℝ := 1 / 1000000000000
/-- The price given by `rate η T i / 100`. -/
def price (η T : ℝ) (i : ℕ) := rate η T i / 100
/-- The rounds given by `⌈1000 / α⌉₊`. -/
def rounds (α : ℝ) := ⌈1000 / α⌉₊

variable {L T η α A B C D M : ℝ} {i b : ℕ}

theorem large_scale (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L / log L) ≤ T) (he : η = (log T / L) / 100000000) :
    1000000000000 ≤ η * L := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < log L := by linarith only [ha]
  have he₁ := log_le_sub_one_of_pos (by positivity : 0 < L / (10 : ℝ) ^ 22)
  rw [log_div hl.ne' (by norm_num), log_pow] at he₁
  norm_num only [Nat.cast_ofNat] at he₁
  have h : 100000000000000000000 ≤ log T := by
    refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht)
    apply (le_div_iff₀ hp).mpr
    linarith only [ha, he₁, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  rw [he]
  linarith only [h, div_mul_cancel₀ (log T) hl.ne']

theorem trials_scale (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L / log L) ≤ T) (he : η = (log T / L) / 100000000)
    (hi : (i : ℝ) ≤ (1 - η / 4) * T)
    (hp : α = price η T i) (hb : b = rounds α) :
    0 < α ∧ α ≤ 1 ∧ 1000000 ≤ α * L ∧
    100 * b ≤ L ∧ 1000 ≤ b * α ∧
    4 * (b : ℝ) + 8 ≤ T-i ∧ 4 * b * growth * η * T ≤ T-i := by
  have hl : 0 < L := by linarith only [hL]
  have ht₀ := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η * L) hl.le
  have hgap : η * T ≤ 4 * (T-i) := by linarith only [hi]
  have hpos : 0 < T-i := by linarith only [hgap, mul_pos hηp ht₀]
  have hα : 0 < α := by rw [hp, price, rate]; positivity
  have hαeq : 10000 * α * (T-i) = η * T := by rw [hp, price, rate]; field_simp; norm_num
  have hlower : η ≤ 10000 * α := by
    apply le_of_mul_le_mul_right _ ht₀
    linarith only [hαeq, mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) i)]
  have hu : α ≤ 1 := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hαeq, hgap, hpos]
  have hbig : 1000000 ≤ α * L := by
    linarith only [mul_le_mul_of_nonneg_right hlower hl.le, hη]
  have h₁ : 1000 ≤ b * α := (div_le_iff₀ hα).mp (by rw [hb]; exact Nat.le_ceil _)
  have h₂ : b * α ≤ 1001 := by
    have he' : (b : ℝ) < 1000 / α + 1 := by rw [hb]; exact Nat.ceil_lt_add_one (by positivity)
    have hu' := mul_lt_mul_of_pos_right he' hα
    rw [add_mul, div_mul_cancel₀ _ hα.ne'] at hu'
    linarith only [hu, hu']
  have h₃ : 100 * (b : ℝ) ≤ L := by
    apply le_of_mul_le_mul_right _ hα
    linarith only [h₂, hbig]
  have h₄ : L * L ≤ T :=
    (by rw [← sq]; exact (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 2 ≤ 4)).trans (Last.threshold hL ht).2)
  refine ⟨hα, hu, hbig, h₃, h₁,?_,?_⟩
  · linarith only [hL, hgap, h₃, mul_le_mul_of_nonneg_right hη hl.le,
      mul_le_mul_of_nonneg_left h₄ hηp.le]
  · unfold growth
    linarith only [mul_le_mul_of_nonneg_right h₂ hpos.le, hpos,
      congrArg (fun z : ℝ => b * z) hαeq]

theorem contradiction (hL : 100000000 ≤ L)
    (ha : 0 < α) (hal : 1000000 ≤ α * L)
    (ht : 4 * (b : ℝ) + 8 ≤ T - i) (hg : 4 * b * growth * η * T ≤ T - i)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hT : log B = T * L) (hI : log M ≤ i * L)
    (hsmall : D < B ^ (1 + growth * η))
    (hclass : α * B ≤ M * C) (hcode : C ^ (b + 1) ≤ 2 * A ^ b) (hcount : M * A ≤ D) :
    False := by
  have hl : 0 < L := by linarith only [hL]
  have h₁ : -L ≤ log α := by
    have hi : 1 / α ≤ L := (div_le_iff₀ ha).mpr (by linarith only [hal])
    have hk := log_le_sub_one_of_pos (by positivity : 0 < 1 / α)
    rw [one_div, log_inv] at hk
    rw [one_div] at hi
    linarith only [hi, hk]
  have h₂ := log_le_log (mul_pos ha hB) hclass
  rw [log_mul ha.ne' hB.ne', log_mul hM.ne' hC.ne', hT] at h₂
  have h₃ := log_le_log (pow_pos hC (b + 1)) hcode
  rw [log_pow, log_mul (by norm_num) (pow_pos hA b).ne', log_pow, Nat.cast_succ] at h₃
  have h₄ := log_le_log (mul_pos hM hA) hcount
  rw [log_mul hM.ne' hA.ne'] at h₄
  rw [rpow_def_of_pos hB, hT] at hsmall
  have h₅ := (log_lt_iff_lt_exp hD).mpr hsmall
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left (h₄.trans h₅.le) hb
  have hc := mul_le_mul_of_nonneg_left (le_trans (add_le_add h₁ le_rfl) h₂)
    (add_nonneg hb zero_le_one)
  linarith only [h₃, hI, hh, hc, hL, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_right ht hl.le, mul_le_mul_of_nonneg_right hg hl.le,
    mul_nonneg hb hl.le]

end
end HexPrefix

end

end BabaiDiameter
