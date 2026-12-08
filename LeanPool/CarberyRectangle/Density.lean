/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.CylinderCount
public import LeanPool.CarberyRectangle.ScheduleRows
public import Mathlib.Analysis.Complex.Exponential

/-! # Density of the revised incidence construction

Fix one word in round `r` (numbered from zero). For each earlier round
choose its prefix label when it exists, and any label of that round otherwise.
Excluding the marker on all these earlier top blocks gives a subset of
the paper's cylinder. Their disjoint coordinate supports allow an exact count.
-/

@[expose] public section
noncomputable section
open Function Finset
open scoped BigOperators
namespace Carbery.Schedule

private def earlierRound {R : ℕ} (l : Label R) (i : Fin l.1.val) : Fin R :=
  ⟨i.val, i.isLt.trans l.1.isLt⟩

private def prefixMatches {R} (a l : Label R) : Prop :=
  ∀ i : Fin R, i ≤ a.1 → word l i.val = word a i.val

private noncomputable def prior {R : ℕ} (l : Label R) (i : Fin l.1.val) : Label R := by
  classical
  let r := earlierRound l i
  exact ⟨r, if h : ∃ tag : Tags r.val, prefixMatches ⟨r, tag⟩ l then h.choose else (0, 0)⟩

private theorem prior_round {R : ℕ} (l : Label R) (i : Fin l.1.val) :
    (prior l i).1 = earlierRound l i := rfl

private theorem prior_eq {R : ℕ} {a l : Label R} (hlt : a.1 < l.1) (h : prefixMatches a l) :
    prior l ⟨a.1.val, hlt⟩ = a := by
  classical
  let i : Fin l.1.val := ⟨a.1.val, hlt⟩
  have he : ∃ tag : Tags (earlierRound l i).val, prefixMatches ⟨earlierRound l i, tag⟩ l :=
    ⟨a.2, h⟩
  have hh : prefixMatches (prior l i) l := by
    simpa only [prior, dite_eq_left he] using he.choose_spec
  exact word_prefix_inj (fun j hj ha ↦ (hh j hj).symm.trans (h j ha)) rfl

private def smallIndex {R} (l : Label R) (i : Fin (l.1.val + 1)) : Fin R :=
  ⟨i.val, by have := l.1.isLt; have := i.isLt; omega⟩

private def posMap {R} (s : ℕ) (hs : 0 < s) (l : Label R) :
    CylinderCount.Positions l.1.val s → Fin (2 ^ before s R) :=
  Sum.elim (Sum.elim (fun i ↦ reserved s (smallIndex l i)) (top s hs l))
    (fun p ↦ top s hs (prior l p.1) p.2)

private theorem posMap_injective {R} (s : ℕ) (hs : 0 < s) (l : Label R) :
    Function.Injective (posMap s hs l) := by
  intro x y h
  have htop {a b : Label R} {i j : Fin s} (e : top s hs a i = top s hs b j) :
      a = b ∧ i = j := by
    have t : (a, i) = (b, j) := top_inj hs e
    exact ⟨congrArg Prod.fst t, congrArg Prod.snd t⟩
  have hd (i : Fin l.1.val) : l ≠ prior l i := by
    intro e
    have he := congrArg (fun k : Label R ↦ k.1.val) e
    change l.1.val = i.val at he
    exact (Nat.ne_of_lt i.isLt) he.symm
  rcases x with (i | j) | ⟨i, j⟩ <;> rcases y with (u | v) | ⟨u, v⟩
  · have e := reserved_inj s h
    exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (congrArg (Fin.val (n := R)) e))
  · exact (reserved_ne_top hs _ _ _ h).elim
  · exact (reserved_ne_top hs _ _ _ h).elim
  · exact (reserved_ne_top hs _ _ _ h.symm).elim
  · exact congrArg (Sum.inl ∘ Sum.inr) (htop h).2
  · exact (hd u (htop h).1).elim
  · exact (reserved_ne_top hs _ _ _ h.symm).elim
  · exact (hd i (htop h).1.symm).elim
  · obtain ⟨he, hj⟩ := htop h
    have hi : i = u := Fin.ext (congrArg (fun k : Label R ↦ k.1.val) he)
    cases hi
    cases hj
    rfl

private theorem admissible_mem {R s} (hs : 0 < s) (l : Label R) (x : Word s R)
    (hx : CylinderCount.Admissible (fun i : Fin (l.1.val + 1) ↦ word l i.val) marker
      (x ∘ posMap s hs l)) : Cyl s hs l x := by
  refine ⟨fun i hi ↦ hx.1 ⟨i.val, by omega⟩, hx.2.1, ?_⟩
  intro a ha hw e
  apply hx.2.2 ⟨a.1.val, ha⟩
  funext j
  change x (top s hs (prior l _) j) = marker j
  rw [prior_eq ha hw]
  exact e j

/-- The order of the ambient field after `R` rounds with blocks of length `s`. -/
abbrev fieldOrder (s R : ℕ) := 3 ^ (2 ^ before s R)

/-- A word in a scheduled cylinder together with its label. -/
abbrev Seeds {R s : ℕ} (hs : 0 < s) := (l : Label R) × {x : Word s R // Cyl s hs l x}

/-- The number of words in the cylinder for the given label. -/
def cylinderCount {R s : ℕ} (hs : 0 < s) (l : Label R) : ℕ := Nat.card {x // Cyl s hs l x}

/-- Individual density before summation. The subtraction is in the naturals. -/
theorem cylinder_count_lower {R s : ℕ} (hs : 0 < s) (l : Label R) :
    (3 ^ s - 1) ^ l.1.val * fieldOrder s R ≤
      cylinderCount hs l * (3 ^ (l.1.val + 1) * 3 ^ s * (3 ^ s) ^ l.1.val) := by
  classical
  let e := (⟨posMap s hs l, posMap_injective s hs l⟩ :
    CylinderCount.Positions l.1.val s ↪ Fin (2 ^ before s R))
  let test := CylinderCount.Admissible (fun i : Fin (l.1.val + 1) ↦ word l i.val) (@marker s)
  have h := CylinderCount.count_pullback e test
  have hinj : Nat.card {x : Word s R // test (x ∘ e)} ≤ cylinderCount hs l :=
    Nat.card_le_card_of_injective (fun x ↦ (⟨x.val, admissible_mem hs l x.val x.property⟩ :
      {x // Cyl s hs l x}))
      (fun a b hab ↦ Subtype.ext (congrArg (fun u : {x // Cyl s hs l x} ↦ u.val) hab))
  rw [CylinderCount.card_positions, CylinderCount.card_admissible] at h
  have he : Nat.card (Word s R) = fieldOrder s R := by
    simp [Word, fieldOrder, Nat.card_eq_fintype_card, ZMod.card]
  rw [he] at h
  exact h.symm.le.trans (Nat.mul_le_mul_right _ hinj)


private theorem real_cylinder_lower {R s : ℕ} (hs : 0 < s) (l : Label R) :
    (fieldOrder s R : ℝ) * (1 - 1 / (3 ^ s : ℝ)) ^ l.1.val /
      (3 ^ (l.1.val + 1) * 3 ^ s) ≤ cylinderCount hs l := by
  let r := l.1.val
  let P : ℝ := 3 ^ s
  have hp : 0 < P := by dsimp [P]; positivity
  have hone : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by decide)
  have h : (P - 1) ^ r * (fieldOrder s R : ℝ) ≤
      (cylinderCount hs l : ℝ) * (3 ^ (r + 1) * P * P ^ r) := by
    dsimp [r, P]
    exact_mod_cast cylinder_count_lower hs l
  change (fieldOrder s R : ℝ) * (1 - 1 / P) ^ r / (3 ^ (r + 1) * P) ≤ _
  rw [show 1 - 1 / P = (P - 1) / P by field_simp, div_pow]
  field_simp at ⊢
  nlinarith only [h]

theorem card_seeds {R s : ℕ} (hs : 0 < s) :
    Nat.card (Seeds (R := R) hs) = ∑ l : Label R, cylinderCount hs l := by
  classical
  simp [Seeds, cylinderCount, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Summing over the labels in a round cancels the cost of prescribing the
reserved word, leaving a geometric series over rounds. -/
theorem seeds_geometric {R s : ℕ} (hs : 0 < s) :
    (fieldOrder s R : ℝ) * (2 / 3) * (1 - (1 - 1 / (3 ^ s : ℝ)) ^ R) ≤
      Nat.card (Seeds (R := R) hs) := by
  classical
  let P : ℝ := 3 ^ s
  let q : ℝ := fieldOrder s R
  let u := 1 - 1 / P
  have hp : 0 < P := by dsimp [P]; positivity
  have hsum : ∑ l : Label R, q * u ^ l.1.val / (3 ^ (l.1.val + 1) * P) ≤
      (Nat.card (Seeds (R := R) hs) : ℝ) := by
    rw [card_seeds, Nat.cast_sum]
    exact Finset.sum_le_sum fun l _ ↦ real_cylinder_lower hs l
  have hround (r : Fin R) :
      (∑ _ : Tags r.val, q * u ^ r.val / (3 ^ (r.val + 1) * P)) =
        (q * (2 / 3) / P) * u ^ r.val := by
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ]
    field_simp
  rw [Fintype.sum_sigma] at hsum
  change (∑ r : Fin R, ∑ _ : Tags r.val, q * u ^ r.val / (3 ^ (r.val + 1) * P)) ≤ _ at hsum
  simp_rw [hround] at hsum
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range] at hsum
  have hgeom := geom_sum_mul_neg u R
  have huu : 1 - u = 1 / P := by dsimp [u]; ring
  rw [huu] at hgeom
  change q * (2 / 3) * (1 - u ^ R) ≤ _
  rw [← hgeom]
  convert hsum using 1
  ring

/-- The lower mass estimate in equation (mass), before division by `q`. -/
theorem seeds_lower {s : ℕ} (hs : 0 < s) :
    (fieldOrder s (3 ^ s) : ℝ) * (2 / 3) * (1 - Real.exp (-1)) ≤
      Nat.card (Seeds (R := 3 ^ s) hs) := by
  have h : 1 ≤ ((3 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 3)
  have he := Real.one_sub_div_pow_le_exp_neg h
  push_cast at he
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)).trans
    (seeds_geometric hs)

theorem seeds_third {s : ℕ} (hs : 0 < s) :
    fieldOrder s (3 ^ s) ≤ 3 * Nat.card (Seeds (R := 3 ^ s) hs) := by
  have htwo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) htwo
  have h := seeds_lower hs
  have hq : (0 : ℝ) ≤ fieldOrder s (3 ^ s) := by positivity
  have hi := mul_le_mul_of_nonneg_left he hq
  exact_mod_cast (show (fieldOrder s (3 ^ s) : ℝ) ≤ 3 * Nat.card (Seeds (R := 3 ^ s) hs) by
    nlinarith)

private def projectSeed {s R : ℕ} (hs : 0 < s) :
    Seeds (R := R) hs → {x : Word s R // ∃ l : Label R, Cyl s hs l x} :=
  fun p ↦ ⟨p.2.val, p.1, p.2.property⟩

theorem card_seed_union {s R : ℕ} (hs : 0 < s) :
    Nat.card (Seeds (R := R) hs) = Nat.card {x : Word s R // ∃ l : Label R, Cyl s hs l x} := by
  apply Nat.card_congr (Equiv.ofBijective (projectSeed hs) ?_)
  constructor
  · rintro ⟨a, x, hx⟩ ⟨b, y, hy⟩ hab
    have e : x = y := congrArg (fun z : {x : Word s R // ∃ l, Cyl s hs l x} ↦ z.val) hab
    subst y
    have := cyl_disjoint hx hy
    subst b
    rfl
  · rintro ⟨x, l, hx⟩
    exact ⟨⟨l, x, hx⟩, rfl⟩

theorem seeds_upper {s R : ℕ} (hs : 0 < s) : Nat.card (Seeds (R := R) hs) ≤ fieldOrder s R := by
  rw [card_seed_union]
  calc
    _ ≤ Nat.card (Word s R) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [Word, fieldOrder, Nat.card_eq_fintype_card, ZMod.card]

/-- The row cardinality is independent of both row coordinates. With `q` the
ambient field order, every row contains between `q / 3` and `q` marks. -/
theorem row_count_bounds (s : ℕ) (hs : 0 < s) (T : DigitTower (before s (3 ^ s))) :
    ∃ t : ℕ, fieldOrder s (3 ^ s) ≤ 3 * t ∧ t ≤ fieldOrder s (3 ^ s) ∧
      ∀ p : T.F × T.F, Nat.card {q : T.F × T.F // ∃ l : Label (3 ^ s),
        X s hs l (T.digits (p.1 + q.1)) ∧ p.2 + q.2 - p.1 * q.1 ∈ T.V (level s l)} = t := by
  refine ⟨Nat.card (Seeds (R := 3 ^ s) hs), seeds_third hs, seeds_upper hs, fun p ↦ ?_⟩
  exact (card_marked_eq hs T p).trans (card_seed_union hs).symm

end Carbery.Schedule
