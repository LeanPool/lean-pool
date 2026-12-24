/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Basic
public import LeanPool.OrdinaryChowla.Lift.Fresh
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Int.Basic

/-! # Exact and real edge relations on the last lift -/

@[expose] public section

/-! ## Closing a scalar frequency loop -/

section

namespace Chowla.Lift

namespace Near
variable {x ε : ℝ}

/-- Small displacement forces an exact congruence for a rational point. -/
theorem exact_of_denom {b : ℕ} (hb : 0 < b) (hx : Near (b * x) 0)
    (h : Near x ε) (hsmall : b * ε < 1) : Near x 0 := by
  obtain ⟨j, hj⟩ := exact_iff.mp hx
  obtain ⟨k, hk⟩ := h
  have eq : j - (b : ℤ) * k = 0 := by
    apply int_eq_of_abs_lt
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hj, ← mul_sub,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans_lt hsmall
  apply of_eq k
  rw [sub_eq_zero.mp eq, Int.cast_mul, Int.cast_natCast] at hj
  exact mul_left_cancel₀ (by positivity : (b : ℝ) ≠ 0) hj

theorem abs_le_of_small (h : Near x ε) (hsmall : |x| + ε < 1) : |x| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  have eq : k = 0 := by
    apply int_eq_of_abs_lt
    calc
      |(k : ℝ)| = |x + ((k : ℝ) - x)| := by congr 1; ring
      _ ≤ |x| + |(k : ℝ) - x| := abs_add_le _ _
      _ ≤ |x| + ε := by rw [abs_sub_comm]; exact add_le_add le_rfl hk
      _ < 1 := hsmall
  simpa [eq] using hk

/-- Rational approximation from a single nonzero return to the origin. -/
theorem approx {m : ℕ} (hm : 0 < m) (h : Near (m * x) ε) :
    ∃ a : ℚ, a.den ≤ m ∧ |x - a| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Rat.divInt k m, Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp
    (Rat.den_dvd k m)), ?_⟩
  rw [Rat.cast_divInt, Int.cast_natCast]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (abs_nonneg _) hm1).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    ← abs_mul, mul_sub, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    mul_div_cancel₀ _ (by positivity)]
  exact hk

theorem rat_den (a : ℚ) : (a.den : ℝ) * a = a.num := by
  have hd := a.den_pos
  rw [Rat.cast_def, mul_div_cancel₀ _ (by positivity)]

/-- The two components of a small displacement decouple after clearing denominators. -/
theorem split {a b : ℚ} {m n : ℕ} {y D : ℝ}
    (h : Near (m * x - n * y) ε)
    (hxy : |m * (x - a) - n * (y - b)| ≤ D)
    (hsmall : (a.den : ℝ) * b.den * (ε + D) < 1) :
    Near (m * (a : ℝ) - n * (b : ℝ)) 0 ∧ |m * (x - a) - n * (y - b)| ≤ ε := by
  let z : ℝ := m * (a : ℝ) - n * (b : ℝ)
  have hd1 : (1 : ℝ) ≤ a.den * (b.den : ℝ) := by
    exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  have hz : Near z 0 := by
    apply exact_of_denom (Nat.mul_pos a.den_pos b.den_pos) _ _ (ε := ε + D)
    · rw [Nat.cast_mul]
      exact hsmall
    · apply of_eq ((b.den : ℤ) * m * a.num - (a.den : ℤ) * n * b.num)
      push_cast
      simp only [← rat_den a, ← rat_den b, z]
      ring
    · have g := h.sub (of_abs hxy)
      convert g using 1
      dsimp [z]
      ring
  refine ⟨hz, ?_⟩
  have g : Near (m * (x - a) - n * (y - b)) ε := by
    have g := h.sub hz
    rw [add_zero] at g
    convert g using 1
    dsimp [z]
    ring
  apply g.abs_le_of_small
  have hD := (abs_nonneg _).trans hxy
  have hE := h.nonneg
  linarith [le_mul_of_one_le_left (add_nonneg hE hD) hd1]

/-- The denominator at one end of a rational edge divides the other denominator
when its own multiplier is coprime to it. -/
theorem den_dvd {a b : ℚ} {m n : ℕ}
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) (hm : m.Coprime a.den) :
    a.den ∣ b.den := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have hdiv : (a.den : ℤ) ∣ (m : ℤ) * a.num * b.den := by
    refine ⟨k * b.den + n * b.num, ?_⟩
    suffices hh : (m : ℝ) * a.num * b.den =
        (a.den : ℝ) * (k * b.den + n * (b.num : ℝ)) by exact_mod_cast hh
    rw [← rat_den a, ← rat_den b]
    linear_combination (a.den : ℝ) * b.den * hk
  apply (hm.mul_left a.reduced).symm.dvd_of_dvd_mul_left
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv

theorem num_unit (a : ℚ) : IsUnit (a.num : ZMod a.den) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact a.reduced.symm

/-- Integer congruence after the two denominators have been identified. -/
theorem numerator_eq {a b : ℚ} {m n t : ℕ} (ha : a.den = t) (hb : b.den = t)
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) :
    (b.num : ZMod t) * n = a.num * m := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have h1 := rat_den a
  have h2 := rat_den b
  rw [ha] at h1
  rw [hb] at h2
  have he : a.num * (m : ℤ) - b.num * n = (t : ℤ) * k := by
    suffices hh : (a.num : ℝ) * m - b.num * n = (t : ℝ) * k by exact_mod_cast hh
    rw [← h1, ← h2]
    linear_combination (t : ℝ) * hk
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub (b.num * n) (a.num * m) t).mpr ⟨k, he⟩
  push_cast at he'
  exact he'

end Near

end Chowla.Lift

end

/-! ## Unequal-product loops and rational approximations at every vertex -/

section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d i l : ℕ} {M ε : ℝ} {φ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {x : α}

/-- Congruences along the retained edge set. Real representatives of all
frequencies may be chosen independently. -/
def Phase (E : Edges α) (φ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄ ⦃p q : ℕ⦄, (p, q) ∈ E x y →
    Near ((q : ℝ) ^ d * φ x - (p : ℝ) ^ d * φ y) ε

/-- Product bounds and the accumulated congruence of one path. -/
structure Record (V : Finset α) (φ : α → ℝ) (d : ℕ) (ε M : ℝ)
    (x : α) (i : ℕ) (u : State α) : Prop extends Valid V i u where
  first : (u.2.1 : ℝ) ^ d ≤ M ^ i
  second : (u.2.2 : ℝ) ^ d ≤ M ^ i
  phase : Near ((u.2.2 : ℝ) ^ d * φ x - (u.2.1 : ℝ) ^ d * φ u.1) (i * M ^ i * ε)

theorem record_initial (hx : x ∈ V) : Record V φ d ε M x 0 (x, 1, 1) := by
  refine ⟨valid_initial hx, ?_, ?_, Near.of_abs ?_⟩ <;> simp

section Finite
variable [DecidableEq α]

theorem record_advance (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ) ^ d ≤ M)
    {u z : State α} (hu : Record V φ d ε M x i u) (hz : z ∈ fresh E V u) :
    Record V φ d ε M x (i + 1) (advance u z) := by
  obtain ⟨y, p, q⟩ := z
  have he := (mem_fresh.mp hz).2.1
  obtain ⟨hp', hq'⟩ := hE.labels he
  have h1 := hp p hp'
  have h2 := hp q hq'
  have hM0 : 0 ≤ M := by linarith
  refine ⟨valid_advance hE hu.toValid hz, ?_, ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.first h1 (by positivity) (by positivity)
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.second h2 (by positivity) (by positivity)
  · have h := (hu.phase.pow_mul q d).add ((hφ he).pow_mul u.2.1 d)
    dsimp [advance]
    rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow]
    refine Near.mono ?_ ?_ (ε := (q : ℝ) ^ d * (i * M ^ i * ε) + (u.2.1 : ℝ) ^ d * ε)
    · convert h using 1
      ring
    · rw [Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        _ ≤ M * (i * M ^ i * ε) + M ^ i * (M * ε) := by
          exact add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
            (mul_le_mul hu.first (le_mul_of_one_le_left hε hM) hε (by positivity))
        _ = _ := by ring

theorem many_records (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ) ^ d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hx : x ∈ V)
    (hi : i ≤ l) : ∃ s : Finset (State α), P.card ^ i ≤ s.card ∧
      ∀ u ∈ s, Record V φ d ε M x i u := by
  induction i with
  | zero =>
    refine ⟨{(x, 1, 1)}, by simp, ?_⟩
    simp only [mem_singleton, forall_eq]
    exact record_initial hx
  | succ i ih =>
    obtain ⟨s, hsize, hs⟩ := ih (by omega)
    refine ⟨(extensions E V s).image endState, ?_, ?_⟩
    · rw [pow_succ]
      exact (Nat.mul_le_mul_right _ hsize).trans
        (grow hE hdeg (fun u hu => (hs u hu).toValid) (by omega))
    · intro z hz
      obtain ⟨⟨u, t⟩, h, rfl⟩ := mem_image.mp hz
      exact record_advance hE hφ hε hM hp (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2

end Finite

theorem approx_diff {a b : ℕ} {x C : ℝ} (hab : a ≠ b)
    (ha : (a : ℝ) ≤ C) (hb : (b : ℝ) ≤ C)
    (h : Near (((a : ℝ) - b) * x) ε) :
    ∃ r : ℚ, (r.den : ℝ) ≤ C ∧ |x - r| ≤ ε := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h' : Near (((b - a : ℕ) : ℝ) * x) ε := by
      rw [Nat.cast_sub hlt.le]
      convert h.neg using 1
      ring
    obtain ⟨r, hr, hx⟩ := h'.approx (Nat.sub_pos_of_lt hlt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans hb, hx⟩
  · rw [← Nat.cast_sub hgt.le] at h
    obtain ⟨r, hr, hx⟩ := h.approx (Nat.sub_pos_of_lt hgt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans ha, hx⟩

theorem close_loop (hd : 0 < d) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {u v : State α} (hu : Record V φ d ε M x l u) (hv : Record V φ d ε M x l v)
    (he : u.1 = v.1) (hne : u.2.1 * v.2.2 ≠ v.2.1 * u.2.2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M ^ l) ^ 2 ∧
      |φ x - r| ≤ 2 * l * (M ^ l) ^ 2 * ε := by
  have hne' : (u.2.1 * v.2.2) ^ d ≠ (v.2.1 * u.2.2) ^ d :=
    fun h => hne ((pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hd.ne').mp h)
  apply approx_diff hne'
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hu.first hv.second (by positivity) (by positivity)
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hv.first hu.second (by positivity) (by positivity)
  · have h := (hv.phase.pow_mul u.2.1 d).sub (hu.phase.pow_mul v.2.1 d)
    rw [he] at h
    have hle : (u.2.1 : ℝ) ^ d * (l * M ^ l * ε) + (v.2.1 : ℝ) ^ d * (l * M ^ l * ε)
        ≤ 2 * l * (M ^ l) ^ 2 * ε := by
      calc
        _ ≤ M ^ l * (l * M ^ l * ε) + M ^ l * (l * M ^ l * ε) :=
          add_le_add (mul_le_mul_of_nonneg_right hu.first (by positivity))
            (mul_le_mul_of_nonneg_right hv.first (by positivity))
        _ = _ := by ring
    convert h.mono hle using 1
    push_cast
    ring

/-- The unequal-product loop estimate. Counting states loses at most (i+1)^2
per step, without explicitly enumerating the (i!)^2 orderings of a pair of
products. -/
theorem rational_of_walks [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ) ^ d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card ^ l)
    (hx : x ∈ V) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M ^ l) ^ 2 ∧
      |φ x - r| ≤ 2 * l * (M ^ l) ^ 2 * ε := by
  obtain ⟨s, hn, hs⟩ := many_records hE hφ hε hM hp hdeg hx le_rfl
  obtain ⟨u, hu, v, hv, he, hne⟩ := collision hsize (fun z hz => (hs z hz).toValid) hn
  exact close_loop hd hε (by linarith) (hs _ hu) (hs _ hv) he hne

end Chowla.Lift

end

namespace Chowla.Lift

open Finset

variable {α : Type*} {d l : ℕ} {M ε R : ℝ} {φ ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {a : α → ℚ}

/-- A rational solution of all the edge equations. -/
def ExactEdges (E : Edges α) (V : Finset α) (a : α → ℚ) (d : ℕ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p, q) ∈ E x y →
    Near ((q : ℝ) ^ d * (a x : ℝ) - (p : ℝ) ^ d * (a y : ℝ)) 0

/-- The real error left after removing the rational solution. -/
def RealEdges (E : Edges α) (V : Finset α) (ρ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p, q) ∈ E x y →
    |(q : ℝ) ^ d * ρ x - (p : ℝ) ^ d * ρ y| ≤ ε

theorem split_edges (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hp : ∀ p ∈ P, (p : ℝ) ^ d ≤ M)
    (ha : ∀ x ∈ V, ((a x).den : ℝ) ≤ R ∧ |φ x - (a x : ℝ)| ≤ 2 * l * R * ε)
    (hsmall : R ^ 2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ExactEdges E V a d ∧ RealEdges E V (fun x => φ x - a x) d ε := by
  have both : ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p, q) ∈ E x y →
      Near ((q : ℝ) ^ d * (a x : ℝ) - (p : ℝ) ^ d * (a y : ℝ)) 0 ∧
      |(q : ℝ) ^ d * (φ x - a x) - (p : ℝ) ^ d * (φ y - a y)| ≤ ε := by
    intro x y hx hy p q he
    have hx' := ha _ hx
    have hy' := ha _ hy
    have hR := (Nat.cast_nonneg _).trans hx'.1
    obtain ⟨hp', hq'⟩ := hE.labels he
    have hφ' := hφ he
    rw [← Nat.cast_pow, ← Nat.cast_pow] at hφ' ⊢
    apply Near.split (D := 2 * M * (2 * l * R * ε)) hφ'
    · rw [Nat.cast_pow, Nat.cast_pow, two_mul, add_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ d),
        abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ d)]
      exact add_le_add (mul_le_mul (hp _ hq') hx'.2 (abs_nonneg _) hM)
        (mul_le_mul (hp _ hp') hy'.2 (abs_nonneg _) hM)
    · refine lt_of_le_of_lt ?_ hsmall
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hx'.1 hy'.1 (by positivity) hR) (by positivity)
  exact ⟨fun _ _ hx hy _ _ he => (both hx hy he).1, fun _ _ hx hy _ _ he => (both hx hy he).2⟩

/-- At a sufficiently high lift, the closed walks give a rational solution on
every retained vertex and the real residual has the original sharp error. -/
theorem decompose [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ) ^ d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card ^ l)
    (hR : (M ^ l) ^ 2 ≤ R) (hsmall : R ^ 2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ∃ (a : α → ℚ) (ρ : α → ℝ), (∀ x, φ x = (a x : ℝ) + ρ x) ∧
      (∀ x ∈ V, ((a x).den : ℝ) ≤ R) ∧ ExactEdges E V a d ∧ RealEdges E V ρ d ε := by
  have h : ∀ x, ∃ r : ℚ, x ∈ V → (r.den : ℝ) ≤ R ∧ |φ x - r| ≤ 2 * l * R * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨r, hr, hx'⟩ := rational_of_walks hE hφ hd hε hM hp hdeg hsize hx
      exact ⟨r, fun _ => ⟨hr.trans hR, hx'.trans (by gcongr)⟩⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose a ha using h
  exact ⟨a, fun x => φ x - a x, fun x => by ring, fun x hx => (ha x hx).1,
    split_edges hE hφ hε (zero_le_one.trans hM) hp ha hsmall⟩

theorem ExactEdges.transfer (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p, q) ∈ E x y)
    (hq : q.Coprime (a x).den) : (a x).den ∣ (a y).den := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh (hq.pow_left _)

theorem ExactEdges.edge_congr (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p, q) ∈ E x y)
    {b : ℕ} (ha : (a x).den = b) (hb : (a y).den = b) :
    ((a y).num : ZMod b) * (p : ZMod b) ^ d = (a x).num * (q : ZMod b) ^ d := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  simpa only [Nat.cast_pow] using Near.numerator_eq ha hb hh

end Chowla.Lift
