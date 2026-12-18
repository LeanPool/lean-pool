/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.PrimeRows
public import LeanPool.OrdinaryChowla.Erase.CRT
public import LeanPool.OrdinaryChowla.Levels.Cross
public import LeanPool.OrdinaryChowla.Raising.Hull
public import LeanPool.OrdinaryChowla.Raising.Inputs

/-! # Coordinates of the complete cells and placement of aligned words -/

@[expose] public section
noncomputable section

/-! ## The two adjacent block lengths of a raising step -/

section

open Finset

namespace Chowla.Raise
open Levels Levels.Band Levels.Harmonic Entropy.Row

/-- Data for one raising step. The lower center and block length are
`X,h`, and the upper ones are `B*X,B*h`. -/
structure Stage where
  /-- Set of primes used in the raising step. -/
  P : Finset ℕ
  /-- Factor by which the interval length is raised. -/
  B : ℕ
  /-- Length of the initial block. -/
  h : ℕ
  /-- Ambient scale before raising. -/
  X : ℝ
  /-- Slack added to the logarithmic radius. -/
  ξ : ℝ

namespace Stage

variable (S : Stage)

/-- Length of the block after raising. -/
def N := S.B * S.h
/-- Ambient scale after raising. -/
def Y := (S.B : ℝ) * S.X
/-- Common modulus of the prime marks. -/
def Q := Erase.modulus S.P
/-- Span of one cell containing a complete cycle of blocks modulo `Q`. -/
def span := S.Q * S.N
/-- Relative error budget for moving within a cell. -/
def drift := 32 * (S.span : ℝ) / S.Y
/-- Normalized reciprocal weight of the chosen prime. -/
def w (p : S.P) : ℝ := weight S.P p.val

/-- A full residue period of aligned blocks fits into the permitted
enlargement of the harmonic window. -/
structure Valid : Prop where
  prime : ∀ p ∈ S.P, Nat.Prime p
  nonempty : S.P.Nonempty
  base : 0 < S.B
  length : 0 < S.h
  center : 0 < S.X
  width : 0 ≤ S.ξ
  narrow : S.ξ ≤ 1
  lower : ∀ p ∈ S.P, S.B ≤ p
  upper : ∀ p ∈ S.P, (p : ℝ) ≤ S.B * (2 : ℝ) ^ S.ξ
  coprime : ∀ p ∈ S.P, Nat.Coprime p S.N
  small : S.drift ≤ (2 : ℝ) ^ S.ξ - 1

variable {S}

namespace Valid

lemma Ypos (h : S.Valid) : 0 < S.Y := mul_pos (Nat.cast_pos.mpr h.base) h.center

lemma Npos (h : S.Valid) : 0 < S.N := Nat.mul_pos h.base h.length

lemma Qpos (h : S.Valid) : 0 < S.Q := Erase.modulus_pos h.prime

lemma spanpos (h : S.Valid) : 0 < S.span := Nat.mul_pos h.Qpos h.Npos

lemma width_one (h : S.Valid) : 1 ≤ (2 : ℝ) ^ S.ξ := Real.one_le_rpow (by norm_num) h.width

lemma width_two (h : S.Valid) : (2 : ℝ) ^ S.ξ ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h.narrow

lemma drift_pos (h : S.Valid) : 0 < S.drift := by
  have := h.Ypos
  have := h.spanpos
  unfold drift
  positivity

lemma drift_le (h : S.Valid) : S.drift ≤ 1 := by linarith [h.small, h.width_two]

lemma span_le (h : S.Valid) : 32 * (S.span : ℝ) ≤ S.Y := (div_le_one h.Ypos).mp h.drift_le

lemma prime_le (h : S.Valid) {p : ℕ} (hp : p ∈ S.P) : p ≤ 2 * S.B := by
  have ht := (h.upper p hp).trans (mul_le_mul_of_nonneg_left h.width_two (Nat.cast_nonneg _))
  rw [mul_comm] at ht
  exact_mod_cast ht

lemma geo (h : S.Valid) : Geometry S.N S.B (fun p : S.P => p.val) where
  hN := h.Npos
  hPN := Nat.le_mul_of_pos_right _ h.length
  hq := fun p => (h.prime _ p.property).pos
  hqP := fun p => h.prime_le p.property
  hcop := fun i j hij => (Nat.coprime_primes (h.prime _ i.property) (h.prime _ j.property)).mpr
    (fun e => hij (Subtype.ext e))

lemma edge (h : S.Valid) : Edge S.P S.X S.Y S.h S.N S.ξ :=
  Edge.of_band h.prime h.nonempty h.center h.length h.base rfl rfl h.width h.narrow
    (fun p hp => ⟨by exact_mod_cast h.lower p hp, h.upper p hp⟩)

lemma weight_sum (h : S.Valid) : ∑ p : S.P, S.w p = 1 := by
  rw [show (∑ p : S.P, S.w p) = ∑ p ∈ S.P, weight S.P p from
    sum_coe_sort S.P (weight S.P)]
  exact sum_weight h.prime h.nonempty

lemma weight_max (h : S.Valid) (p : S.P) : S.w p ≤ 2 / Fintype.card S.P := by
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr (h.prime _ p.property).pos
  have hm := mass_pos h.prime h.nonempty
  have hc : (0 : ℝ) < Fintype.card S.P := by
    rw [Fintype.card_coe]
    exact_mod_cast card_pos.mpr h.nonempty
  rw [w, weight, div_le_div_iff₀ (mul_pos hp hm) hc, one_mul, Fintype.card_coe]
  calc
    _ = ∑ q ∈ S.P, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ S.P, 2 * (p.val : ℝ) * (1 / (q : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (h.prime q hq).pos)]
      exact_mod_cast (h.prime_le hq).trans (Nat.mul_le_mul_left 2 (h.lower _ p.property))
    _ = _ := by rw [← mul_sum, mul_assoc, mass]

end Valid

lemma w_nonneg (S : Stage) (p : S.P) : 0 ≤ S.w p := weight_nonneg _ _

end Stage
end Chowla.Raise

end

/-! ## Complete periods inside a harmonic window

The sampled cells have length `N` times the product of the primes.
We keep complete cells intersecting the support window. The grid error
fits in the spare width and the reciprocal weight is frozen across each
cell. No partial summation over residue classes is then needed.
-/

section

open Finset

namespace Chowla.Raise.Stage
open Levels Entropy Entropy.Row

variable (S : Stage) (r : ℝ)

/-- Multiplicative radius allowing the slack of the stage. -/
def radius := (2 : ℝ) ^ (r + S.ξ)

/-- Cell indices whose scaled locations fit in the enlarged window. -/
def cells : Finset ℕ :=
  (Iic ⌈S.Y * S.radius r⌉₊).filter fun i =>
    (i : ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i : ℝ) * S.span + S.span) * S.radius r

/-- Harmonic mass of the selected cells. -/
def total : ℝ := ∑ i ∈ S.cells r, 1 / (i : ℝ)

/-- Choice of a cell and a block within that cell. -/
abbrev Sample := (S.cells r) × Fin S.Q

/-- Sample a cell with reciprocal weights, then a block uniformly within it. -/
def prob (x : S.Sample r) : ℝ := (1 / x.1.val : ℝ) / S.total r * uniformLaw (Fin S.Q) x.2

/-- Valid window and stage for one lower test. -/
structure Frame : Prop extends S.Valid where
  lo : 1 ≤ r
  hi : r ≤ 3

variable {S r}

namespace Frame

lemma rad_one (f : S.Frame r) : 1 ≤ S.radius r :=
  Real.one_le_rpow (by norm_num) (by linarith [f.lo, f.width])

lemma rad_max (f : S.Frame r) : S.radius r ≤ 16 := by
  have e : r + S.ξ ≤ 4 := by linarith [f.hi, f.narrow]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e).trans (by norm_num)

lemma mem (f : S.Frame r) (i : ℕ) :
    i ∈ S.cells r ↔
      (i : ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i : ℝ) * S.span + S.span) * S.radius r := by
  rw [cells, mem_filter, mem_Iic]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h₁ : (1 : ℝ) ≤ S.span := by exact_mod_cast f.spanpos
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg i) h₁).trans (h.1.trans (Nat.le_ceil _))
  exact_mod_cast h₂

lemma cells_nonempty (f : S.Frame r) : (S.cells r).Nonempty := by
  have hp : (0 : ℝ) < S.span := Nat.cast_pos.mpr f.spanpos
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg f.Ypos.le hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (S.Y / S.span))
  rw [add_mul, one_mul] at h₂
  exact ⟨_, (f.mem _).mpr ⟨h₁.trans (le_mul_of_one_le_right f.Ypos.le f.rad_one),
    h₂.le.trans (le_mul_of_one_le_right (by positivity) f.rad_one)⟩⟩

lemma cell_bounds (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    S.Y ≤ 32 * ((i : ℝ) * S.span) ∧ (i : ℝ) * S.span ≤ 16 * S.Y := by
  obtain ⟨hl, hu⟩ := (f.mem i).mp hi
  have h₁ := mul_le_mul_of_nonneg_left f.rad_max
    (show 0 ≤ (i : ℝ) * S.span + S.span by positivity)
  have h₂ := mul_le_mul_of_nonneg_left f.rad_max f.Ypos.le
  constructor <;> linarith [f.span_le]

lemma cell_pos (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) : 0 < i := by
  have h := (f.cell_bounds hi).1
  by_contra! h₀
  have hz : i = 0 := by omega
  rw [hz, Nat.cast_zero, zero_mul, mul_zero] at h
  exact f.Ypos.not_ge h

lemma window (f : S.Frame r) : Window (S.cells r) 512 := by
  refine ⟨fun _ hi => f.cell_pos hi, ?_⟩
  intro i hi j hj
  have h : (i : ℝ) ≤ 512 * (j : ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr f.spanpos : (0 : ℝ) < S.span)
    linarith [(f.cell_bounds hi).2, (f.cell_bounds hj).1]
  exact_mod_cast h

lemma total_le (f : S.Frame r) : S.total r ≤ 512 := by
  simpa only [total, Nat.cast_ofNat] using f.window.harmonic

lemma total_pos (f : S.Frame r) : 0 < S.total r :=
  sum_pos (fun _ hi => one_div_pos.mpr (Nat.cast_pos.mpr (f.cell_pos hi))) f.cells_nonempty

lemma prob_nonneg (f : S.Frame r) (x : S.Sample r) : 0 ≤ S.prob r x :=
  mul_nonneg (div_nonneg (by positivity) f.total_pos.le) (uniformLaw_nonneg _)

lemma prob_sum (f : S.Frame r) : (∑ x, S.prob r x) = 1 := by
  let : Nonempty (Fin S.Q) := ⟨⟨0, f.Qpos⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [prob, ← mul_sum, sum_uniformLaw, mul_one]
  rw [← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i : ℝ))]
  exact div_self f.total_pos.ne'

lemma span_relative (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    (S.span : ℝ) ≤ S.drift * ((i : ℝ) * S.span) := by
  rw [drift, div_mul_eq_mul_div, le_div_iff₀ f.Ypos]
  refine (mul_le_mul_of_nonneg_left (f.cell_bounds hi).1 (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma enlarged (f : S.Frame r) {i n : ℕ} (hi : i ∈ S.cells r)
    (hl : i * S.span ≤ n) (hu : n ≤ i * S.span + S.span) :
    S.Y ≤ (n : ℝ) * 2 ^ (r + 2 * S.ξ) ∧ (n : ℝ) ≤ S.Y * 2 ^ (r + 2 * S.ξ) := by
  have h₁ : (i : ℝ) * S.span ≤ n := by exact_mod_cast hl
  have h₂ : (n : ℝ) ≤ (i : ℝ) * S.span + S.span := by exact_mod_cast hu
  have h₃ := (f.span_relative hi).trans
    (mul_le_mul_of_nonneg_right f.small (by positivity))
  have h₄ : (i : ℝ) * S.span + S.span ≤ (i : ℝ) * S.span * 2 ^ S.ξ := by linarith
  have hr : (2 : ℝ) ^ (r + 2 * S.ξ) = S.radius r * 2 ^ S.ξ := by
    rw [show r + 2 * S.ξ = r + S.ξ + S.ξ by ring, Real.rpow_add (by norm_num)]
    rfl
  rw [hr]
  have hrad : 0 ≤ S.radius r := zero_le_one.trans f.rad_one
  obtain ⟨h₅, h₆⟩ := (f.mem i).mp hi
  constructor
  · calc
      _ ≤ ((i : ℝ) * S.span * 2 ^ S.ξ) * S.radius r := h₆.trans (mul_le_mul_of_nonneg_right h₄ hrad)
      _ = (i : ℝ) * S.span * (S.radius r * 2 ^ S.ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · exact (h₂.trans h₄).trans ((mul_le_mul_of_nonneg_right h₅
      (by positivity : (0 : ℝ) ≤ 2 ^ S.ξ)).trans_eq (mul_assoc ..))

end Frame
end Chowla.Raise.Stage

end

open Finset Function

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic

variable (S : Stage) {r : ℝ}

/-- Global block index determined by the cell and residue. -/
def block (x : S.Sample r) : ℕ := x.1.val * S.Q + x.2.val

/-- First positive integer in the sampled block. -/
def start (x : S.Sample r) : ℕ := S.block x * S.N + 1

/-- Integer corresponding to a position within the sampled block. -/
def point (x : S.Sample r) (v : Fin S.N) : ℕ := S.start x + v.val

/-- Map from a sample and an offset to the represented integer. -/
def coord (z : S.Sample r × Fin S.N) : ℕ := S.point z.1 z.2

/-- Every nonzero entry of the word belongs to some sampled block. -/
def Covered (r : ℝ) (a : Word) : Prop :=
  ∀ n, a n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n

/-- Place the sample's local words on their aligned blocks, zero elsewhere. -/
def assemble (u : S.Sample r → Word) : Word :=
  Function.extend S.coord (fun z : S.Sample r × Fin S.N => u z.1 z.2.val) 0

variable {S}

private lemma digits {i j u v d : ℕ} (hu : u < d) (hv : v < d)
    (he : i * d + u = j * d + v) : i = j ∧ u = v := by
  have h : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  subst j
  exact ⟨rfl, Nat.add_left_cancel he⟩

lemma block_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun x : S.Sample r => S.block x) := by
  intro x y he
  obtain ⟨h₁, h₂⟩ := digits (i := x.1.val) (j := y.1.val) x.2.isLt y.2.isLt he
  exact Prod.ext (Subtype.ext h₁) (Fin.ext h₂)

lemma coord_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun z : S.Sample r × Fin S.N => S.coord z) := by
  intro x y he
  change S.block x.1 * S.N + 1 + x.2.val = S.block y.1 * S.N + 1 + y.2.val at he
  obtain ⟨h₁, h₂⟩ := digits (i := S.block x.1) (j := S.block y.1) x.2.isLt y.2.isLt (by omega)
  exact Prod.ext (S.block_injective r h₁) (Fin.ext h₂)

lemma point_bounds (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    S.block x * S.N < S.point x v ∧ S.point x v ≤ S.block x * S.N + S.N := by
  unfold point start
  omega

private lemma cell_interval {i d N u v : ℕ} (hu : u < d) (hv : v < N) :
    i * (d * N) < (i * d + u) * N + 1 + v ∧ (i * d + u) * N + 1 + v ≤ i * (d * N) + d * N := by
  have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  rw [← Nat.mul_assoc, Nat.add_mul]
  omega

lemma cell_interval_point (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    x.1.val * S.span < S.point x v ∧ S.point x v ≤ x.1.val * S.span + S.span :=
  cell_interval x.2.isLt v.isLt

lemma assemble_point (u : S.Sample r → Word) (x : S.Sample r) (v : Fin S.N) :
    S.assemble u (S.point x v) = u x v.val :=
  (S.coord_injective r).extend_apply (fun z => u z.1 z.2.val) 0 (x, v)

lemma assemble_covered (u : S.Sample r → Word) : S.Covered r (S.assemble u) := by
  intro n hn
  by_contra h
  exact hn (Function.extend_apply' (f := S.coord) (fun z : S.Sample r × Fin S.N =>
    u z.1 z.2.val) 0 n h)

namespace Frame

lemma covers (f : S.Frame r) {n : ℕ} (hn : 0 < n)
    (hl : S.Y ≤ (n : ℝ) * S.radius r) (hu : (n : ℝ) ≤ S.Y * S.radius r) :
    ∃ z : S.Sample r × Fin S.N, S.coord z = n := by
  let k := (n - 1) / S.N
  let v : Fin S.N := ⟨(n - 1) % S.N, Nat.mod_lt _ f.Npos⟩
  let i := k / S.Q
  let u : Fin S.Q := ⟨k % S.Q, Nat.mod_lt _ f.Qpos⟩
  have he : (i * S.Q + u.val) * S.N + 1 + v.val = n := by
    have h₁ : i * S.Q + u.val = k := Nat.div_add_mod' _ _
    rw [h₁]
    have h₂ : k * S.N + v.val = n - 1 := Nat.div_add_mod' _ _
    omega
  have hr := cell_interval (i := i) u.isLt v.isLt
  rw [he] at hr
  have h₁ : (i : ℝ) * S.span ≤ n := by exact_mod_cast hr.1.le
  have h₂ : (n : ℝ) ≤ (i : ℝ) * S.span + S.span := by exact_mod_cast hr.2
  have hi : i ∈ S.cells r := (f.mem i).mpr ⟨h₁.trans hu, hl.trans
    (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans f.rad_one))⟩
  exact ⟨((⟨i, hi⟩, u), v), he⟩

lemma covers_window (f : S.Frame r) {a : Word} (ha : InWindow S.Y (r + S.ξ) a) :
    S.Covered r a := by
  intro n hn
  obtain ⟨hl, hu⟩ := ha n hn
  have hn' : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul] at hl
    exact f.Ypos.not_ge hl
  exact f.covers hn' hl hu

lemma assemble_window (f : S.Frame r) (u : S.Sample r → Word) :
    InWindow S.Y (r + 2 * S.ξ) (S.assemble u) := by
  intro n hn
  obtain ⟨z, rfl⟩ := assemble_covered u n hn
  obtain ⟨hl, hu⟩ := S.cell_interval_point z.1 z.2
  exact f.enlarged z.1.1.property hl.le hu

end Frame

lemma assemble_aligned {W : Waves} {K : ℝ} {u : S.Sample r → Word}
    (hW : Relative W) (hK : 0 ≤ K) (hu : ∀ x, W.Scaled K (u x)) :
    W.Aligned S.N K (S.assemble u) := by
  refine ⟨hK, ?_, ?_⟩
  · by_contra hn
    obtain ⟨z, hz⟩ := assemble_covered u 0 hn
    have h := (S.point_bounds z.1 z.2).1
    change S.point z.1 z.2 = 0 at hz
    omega
  intro i
  rw [Nat.add_mul, one_mul]
  by_cases hi : ∃ x : S.Sample r, S.block x = i
  · obtain ⟨x, rfl⟩ := hi
    have he : cut (S.block x * S.N) (S.block x * S.N + S.N) (S.assemble u) =
        plant (S.block x * S.N) S.N (u x) := by
      funext n
      by_cases hn : S.block x * S.N < n ∧ n ≤ S.block x * S.N + S.N
      · let v : Fin S.N := ⟨n - S.block x * S.N - 1, by omega⟩
        have hv : S.point x v = n := by unfold point start; dsimp [v]; omega
        simp only [cut, plant, ite_eq_left hn]
        have he := assemble_point u x v
        rw [hv] at he
        exact he
      simp [cut, plant, hn]
    rw [he]
    exact hW.plant_scaled _ _ (hu x)
  · have he : cut (i * S.N) (i * S.N + S.N) (S.assemble u) = 0 := by
      funext n
      by_cases hn : i * S.N < n ∧ n ≤ i * S.N + S.N
      · simp only [cut, ite_eq_left hn, Pi.zero_apply]
        by_contra h
        obtain ⟨z, hz⟩ := assemble_covered u n h
        change S.block z.1 * S.N + 1 + z.2.val = n at hz
        exact hi ⟨z.1, (digits (i := S.block z.1) (j := i) (v := n - i * S.N - 1)
          z.2.isLt (by omega) (by omega)).1⟩
      simp [cut, hn]
    rw [he]
    exact Waves.Scaled.zero W K

end Chowla.Raise.Stage
