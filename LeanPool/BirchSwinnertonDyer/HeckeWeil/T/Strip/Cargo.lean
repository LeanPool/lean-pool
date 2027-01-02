/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Strip.Teleport

/-!
# Strip carrier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K}
variable {r L J : ℝ} {s : Finset Plane} {k : ℕ}

open scoped Classical in
/-- Cardinality (also written simply as the type name in the overview). -/
def μ (N : Type) := (Nat.card N : ℝ)

open scoped Classical in
lemma μ_nn (N : Type) : 0 ≤ μ N := Nat.cast_nonneg _

open scoped Classical in
lemma μ_pos (N : Type) [Finite N] [Nonempty N] : 0 < μ N :=
  Nat.cast_pos.mpr Nat.card_pos

open scoped Classical in
/-- L-shaped union, as a disjoint sum of rectangles. -/
abbrev Rows (I O B D : Type) := ((I ⊕ O) × B) ⊕ (I × D)

open scoped Classical in
/-- Generator pair and column-set chart on second. -/
structure Cargo (K I O B D N : Type) [Field K] [Fintype N] [DecidableEq N] where
  /-- The generator on the index type `I ⊕ O`. -/
  g : Gen K (I ⊕ O)
  /-- The square generator data on `N`. -/
  h : Square K N
  /-- The identification of `B ⊕ D` with `N`, charting the columns. -/
  chart : B ⊕ D ≃ N

variable {N : Type} [Fintype N] [DecidableEq N]

variable {I O B D : Type}

namespace Cargo

open scoped Classical in
local notation "M" => (I ⊕ O)
open scoped Classical in
local notation "R" => Rows I O B D

variable (t : Cargo K I O B D N)

open scoped Classical in
/-- Required conditions. -/
structure Loaded (s : Finset Plane) (k : ℕ) : Prop where
  full : t.g.Full
  ig : t.g.In s
  ih : t.h.gen.In s
  tile : t.h.gen.Tiled k

open scoped Classical in
/-- B inclusion. -/
def blue : B → N := t.chart ∘ Sum.inl

open scoped Classical in
/-- D inclusion. -/
def dark : D → N := t.chart ∘ Sum.inr

open scoped Classical in
/-- Blue bit. -/
def bit : N → Bool := Sum.isLeft ∘ t.chart.symm

open scoped Classical in
lemma blue_inj : Function.Injective t.blue := t.chart.injective.comp Sum.inl_injective

open scoped Classical in
lemma dark_inj : Function.Injective t.dark := t.chart.injective.comp Sum.inr_injective

open scoped Classical in
@[simp] lemma bit_blue (b) : t.bit (t.blue b) = true := by simp [bit, blue]

open scoped Classical in
@[simp] lemma bit_dark (d) : t.bit (t.dark d) = false := by simp [bit, dark]

open scoped Classical in
lemma dark_bit (x) (hx : t.bit x = false) : ∃ d, t.dark d = x := by
  obtain ⟨b | d, rfl⟩ := t.chart.surjective x
  · simp [bit] at hx
  exact ⟨d, rfl⟩

open scoped Classical in
/-- Joint row selection. -/
def row : R → M × N
  | .inl (i, b) => (i, t.blue b)
  | .inr (j, d) => (.inl j, t.dark d)

open scoped Classical in
lemma row_inj : Function.Injective t.row := by
  rintro (_ | _) (_ | _) <;> simp [row, blue, dark, Prod.ext_iff]

open scoped Classical in
lemma row_bit (j) : t.bit (t.row j).2 = j.isLeft := by
  cases j <;> simp [row]

open scoped Classical in
/-- Strip generator. -/
def cargo := (t.g.prod t.h.gen).rows t.row

open scoped Classical in
/-- First-generator strip. -/
def short : Gen K I := t.g.rows Sum.inl

open scoped Classical in
/-- Dark part of dual. -/
def tail := t.h.dual.gen.rows t.dark

open scoped Classical in
lemma tail_full : t.tail.Full := t.h.dual.full.rows t.dark_inj

variable {t}

open scoped Classical in
lemma Loaded.cargo [Finite I] [Finite O] (w : t.Loaded s k) : t.cargo.Full :=
  (w.full.prod t.h.full).rows t.row_inj

open scoped Classical in
lemma Loaded.short (w : t.Loaded s k) : t.short.Full :=
  w.full.rows Sum.inl_injective

open scoped Classical in
lemma add_m [Finite I] [Finite O] : μ I + μ O = μ M := by simp [μ, Nat.card_sum]

variable (t)
include t

open scoped Classical in
lemma add_n [Finite B] [Finite D] : μ B + μ D = μ N := by
  rw [μ, μ, μ, ← Nat.card_congr t.chart, Nat.card_sum, Nat.cast_add]

open scoped Classical in
lemma add_mass [Finite I] [Finite O] [Finite B] [Finite D] : μ R + μ O * μ D = μ M * μ N := by
  rw [← t.add_n]
  simp [μ, Rows, Nat.card_sum, Nat.card_prod]
  ring

open scoped Classical in
/-- Input parcel. -/
abbrev Z := Parcel R t.g

open scoped Classical in
/-- Total input. -/
abbrev Y := t.Z × Option N

open scoped Classical in
/-- Output. -/
abbrev X := N × t.Y

open scoped Classical in
/-- Base view at negative shore and cloud. -/
def base (r : ℝ) (s : Finset Plane) (J : ℝ) : View Site t.Y :=
  (mail r s J R t.g).prod (t.h.pouch r s)

open scoped Classical in
lemma base_sup : (t.base r s J).supp ⊆ market r s (hub (-J)) :=
  (View.supp_prod ..).trans (Set.union_subset mail_sup
    (fun _ h => Finset.mem_insert_of_mem (box_sup (g := t.h.gen) h)))

open scoped Classical in
/-- Score on input. -/
def fee (α : ℝ) : t.Y → ℝ := pairScore (stamp R t.g α) t.h.face

open scoped Classical in
/-- Updated score on output columns. -/
def offset (C : Tariff K) (α : ℝ) : t.Y → ℝ :=
  pairScore (stamp R t.g α) (t.h.back C)

open scoped Classical in
/-- Cargo active plus singleton. -/
def input : t.Y → K
  | (some (j, x), some y) => t.g.mat (t.row j).1 x * t.h.mat (t.row j).2 y
  | (none, none) => 1
  | _ => 0

open scoped Classical in
/-- Blue/dark wire or dual. -/
def output : Matrix N t.Y K :=
  Matrix.of fun i p => match p with
    | (some (j, x), none) => if i = (t.row j).2 then t.g.mat (t.row j).1 x else 0
    | (none, some y) => t.h.dual.mat i y
    | _ => 0

open scoped Classical in
lemma conversion : t.h.dual.mat * Square.send t.input = t.output := by
  have eq (i) (j : R) (x) : ∑ a, t.h.dual.mat i a *
        (t.g.mat (t.row j).1 x * t.h.mat (t.row j).2 a) =
      if i = (t.row j).2 then t.g.mat (t.row j).1 x else 0 := by
    simp_rw [mul_left_comm _ (t.g.mat _ _), ← Finset.mul_sum, t.h.pair]
    split <;> simp
  ext i ⟨_ | ⟨j, x⟩, _ | y⟩ <;> simp [Square.send, input, output, Matrix.mul_apply, eq]

open scoped Classical in
/-- Whole output view. -/
def fleet (r : ℝ) (s : Finset Plane) (L J : ℝ) : View Site t.X :=
  (View.atom (hub L) N).prod (t.base r s J)

open scoped Classical in
lemma fleet_sup : (t.fleet r s L J).supp ⊆ sea r s L J :=
  (View.supp_prod ..).trans (Set.union_subset
    ((View.supp_atom ..).trans (Set.singleton_subset_iff.mpr Strip.left))
    (fun _ h => Finset.mem_insert_of_mem (t.base_sup h)))

open scoped Classical in
/-- Whole output score. -/
def tax (C : Tariff K) (α : ℝ) : t.X → ℝ :=
  pairScore 0 (t.offset C α)

namespace Loaded
variable {t} (w : t.Loaded s k)
include w

open scoped Classical in
lemma fleet_sep : (t.fleet r s L J).Separates :=
  (View.separates_atom ..).prod ((mail_sep w.ig).prod (box_sep w.ih))

open scoped Classical in
lemma fee_sc (α : ℝ) : (t.base r s J).Score (t.fee α) :=
  (mail_score w.ig α).prod (t.h.face_sc w.ih)

open scoped Classical in
lemma offset_sc (α : ℝ) : (t.base r s J).Score (t.offset C α) :=
  (mail_score w.ig α).prod (t.h.back_sc w.ih)

open scoped Classical in
lemma tax_sc (α : ℝ) : (t.fleet r s L J).Score (t.tax C α) :=
  View.Score.prod (.const _) (w.offset_sc α)

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
