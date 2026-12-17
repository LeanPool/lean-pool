/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Place
public import LeanPool.SlotTrees.Main
public import LeanPool.SlotTrees.Rescale

/-! # Complement transfer to skiving stock (§7)

The item of weight w with capacity C becomes C-w with target 2*C.
Integer solutions are disjoint groups, fractional solutions use at most
one unit of each label. Model.BP means proper; Model.CS permits repeats.
-/
@[expose] public section

namespace SlotTree.Skiving
open Finset Bins Real Filter Topology
noncomputable section

variable {I : Type} [Fintype I] {C p c : ℕ} {w : I → ℕ}

open scoped Classical in
/-- The objective values of fractional groups using at most one unit of each label. -/
def Scores (M : Model) (C : ℕ) (w : I → ℕ) : Set ℝ :=
  {z | ∃ (B : Type) (_ : Fintype B) (a : B → I → ℕ) (x : B → ℝ),
    (∀ b, C ≤ ∑ i, a b i * w i) ∧ (M = .BP → ∀ b i, a b i ≤ 1) ∧
    (∀ b, 0 ≤ x b) ∧ (∀ i, ∑ b, x b * (a b i : ℝ) ≤ 1) ∧ ∑ b, x b = z}

open scoped Classical in
/-- Disjoint groups of available labels that each meet the weight threshold. -/
def Groups (C : ℕ) (w : I → ℕ) (s : Finset I) (c : ℕ) : Prop :=
  ∃ g : Fin c → Finset I, (∀ j, g j ⊆ s) ∧
    (∀ j, C ≤ ∑ i ∈ g j, w i) ∧ Pairwise (fun i j => Disjoint (g i) (g j))

open scoped Classical in
/-- An integral skiving solution attaining the given number of groups. -/
def Skives (C : ℕ) (w : I → ℕ) (c : ℕ) := Groups C w univ c

open scoped Classical in
/-- The reflected numerator, to be used with twice the original capacity. -/
def mirror (C : ℕ) (w : I → ℕ) (i : I) := C - w i

open scoped Classical in
omit [Fintype I] in
theorem mirror_range (h : TwoThree C w) : TwoThree (2 * C) (mirror C w) := by
  intro i
  specialize h i
  unfold mirror
  omega

open scoped Classical in
omit [Fintype I] in
theorem total (h : TwoThree C w) (s : Finset I) :
    (∑ i ∈ s, mirror C w i) + (∑ i ∈ s, w i) = s.card * C := by
  rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i _ => Nat.sub_add_cancel (by have := h i; omega)

open scoped Classical in
omit [Fintype I] in
private theorem bounds (h : TwoThree C w) (s : Finset I) :
    (C + 1) * s.card ≤ 4 * (∑ i ∈ s, w i) ∧
    2 * (∑ i ∈ s, w i) + s.card ≤ s.card * C := by
  constructor
  · rw [mul_sum, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => (h i).1
  · rw [mul_sum]
    have a := sum_le_sum (s := s) (f := fun i => 2 * w i + 1) (g := fun _ => C)
      (fun i _ => (h i).2)
    simpa [sum_add_distrib] using a

open scoped Classical in
private theorem score_upper (h : TwoThree C w) (pos : 0 < C) {M : Model} {z : ℝ}
    (hz : z ∈ Scores M C w) : z ≤ Fintype.card I / (3 : ℝ) := by
  obtain ⟨B, hB, a, x, ha, _, hx, hi, rfl⟩ := hz
  have hb (b : B) : 3 ≤ ∑ i, a b i := by
    have H : 2 * (∑ i, a b i * w i) + (∑ i, a b i) ≤ (∑ i, a b i) * C := by
      rw [mul_sum, ← sum_add_distrib, sum_mul]
      apply sum_le_sum
      intro i _
      have t := Nat.mul_le_mul_left (a b i) (show 2 * w i + 1 ≤ C from (h i).2)
      rwa [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at t
    by_contra! h'
    have := Nat.mul_le_mul_right C (show (∑ i, a b i) ≤ 2 by omega)
    have := ha b
    by_cases hz : (∑ i, a b i) = 0
    · rw [hz] at H; omega
    · omega
  have r := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_comm] at r
  have a' : (∑ b, x b * 3) ≤ ∑ b, ∑ i, x b * (a b i : ℝ) := by
    apply sum_le_sum
    intro b _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hx b)
    exact_mod_cast hb b
  rw [← sum_mul] at a'
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at r
  linarith

open scoped Classical in
/-- Only positive columns are transported. At the cardinality bound each
    such column is a triple, with the original coefficient unchanged. -/
theorem fractional_mirror (h : TwoThree C w) (pos : 0 < C) (full : Full C w)
    (M : Model) : IsGreatest (Scores M (2 * C) (mirror C w)) ((Fintype.card I : ℝ) / 3) := by
  refine ⟨?_, fun _ hz => score_upper (mirror_range h) (by omega) hz⟩
  obtain ⟨B, hB, a, x, ha, hx, hi, hz⟩ := full
  have E := sum_congr (s₁ := univ) rfl (fun i _ => hi i)
  rw [sum_comm (f := fun i b => x b * (a b i : ℝ))] at E
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at E
  have eq (b : B) (_ : b ∈ univ) : x b * (∑ i, (a b i : ℝ)) ≤ x b * 3 := by
    apply mul_le_mul_of_nonneg_left _ (hx b)
    exact_mod_cast at_most_three h (ha b).1
  have tight := (sum_eq_sum_iff_of_le eq).mp (by rw [E, ← sum_mul, hz]; ring)
  let s := univ.filter (fun b => x b ≠ 0)
  have cut (f : B → ℝ) (zero : ∀ b, x b = 0 → f b = 0) :
      (∑ b : s, f b) = ∑ b, f b := by
    have H : (∑ b : s, f b) = ∑ b ∈ s, f b := by
      exact sum_bij' (fun i _ => i.val) (fun i h => ⟨i, h⟩)
        (fun i _ => i.property) (by simp) (by simp) (by simp) (by simp)
    rw [H]
    exact sum_subset (subset_univ _) (fun b _ hn => zero b (by simpa [s] using hn))
  refine ⟨↥s, inferInstance, fun b => a b, fun b => x b, ?_, fun _ b => (ha b).2 rfl,
    fun b => hx b, ?_, (cut x (fun _ hx => hx)).trans hz⟩
  · intro b
    have ne : x b ≠ 0 := (mem_filter.mp b.property).2
    have sz : (∑ i, a b i) = 3 := by
      exact_mod_cast mul_left_cancel₀ ne (tight b (mem_univ _))
    have L : (∑ i, a b i * mirror C w i) + (∑ i, a b i * w i) = 3 * C := by
      rw [← sum_add_distrib, ← sz, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← Nat.mul_add, mirror, Nat.sub_add_cancel (by have := h i; omega)]
    have := (ha b).1
    change 2 * C ≤ ∑ i, a b i * mirror C w i
    omega
  · intro i
    exact ((cut (fun b => x b * (a b i : ℝ)) (fun _ hb => by rw [hb, zero_mul])).trans
      (hi i)).le

/- An ordered choice of disjoint triples in a given set. -/
open scoped Classical in
private inductive Tri (C : ℕ) (w : I → ℕ) : Finset I → ℕ → Prop
  | empty (s) : Tri C w s 0
  | add {A s : Finset I} {m : ℕ} : A ⊆ s → A.card = 3 → (∑ i ∈ A, w i) ≤ C →
      Tri C w (s \ A) m → Tri C w s (m + 1)

open scoped Classical in
omit [Fintype I] in
private theorem extract {J : Type} (g : J → Finset I)
    (dis : Pairwise fun i j => Disjoint (g i) (g j))
    (ok : ∀ i, (g i).card = 3 → (∑ x ∈ g i, w x) ≤ C)
    (f : Finset J) (size : ∀ i ∈ f, (g i).card = 3)
    (s : Finset I) (inside : ∀ i ∈ f, g i ⊆ s) : Tri C w s f.card := by
  induction f using Finset.induction_on generalizing s with
  | empty => exact .empty s
  | @insert i f hi ih =>
    rw [card_insert_of_notMem hi]
    have a := size i (mem_insert_self _ _)
    refine .add (inside i (mem_insert_self _ _)) a (ok _ a)
      (ih (fun j hj => size j (mem_insert_of_mem hj)) _ ?_)
    intro j hj x hx
    exact mem_sdiff.mpr ⟨inside j (mem_insert_of_mem hj) hx,
      disjoint_left.mp (dis (show j ≠ i by rintro rfl; contradiction)) hx⟩

open scoped Classical in
omit [Fintype I] in
private theorem prepend {s A : Finset I} (sub : A ⊆ s) (ok : C ≤ ∑ i ∈ A, w i)
    (tail : Groups C w (s \ A) c) : Groups C w s (c + 1) := by
  obtain ⟨g, hs, hg, hd⟩ := tail
  have side (i : Fin c) : Disjoint (g i) A :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hs i hx)).2
  refine ⟨Fin.cons (α := fun _ => Finset I) A g, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using sub
    | succ i => simpa using (hs i).trans sdiff_subset
  · intro j
    cases j using Fin.cases with
    | zero => simpa using ok
    | succ i => simpa using hg i
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · simpa using (side _).symm
    · simpa using side _
    · simp only [Fin.cons_succ]
      exact hd (fun h => ne (congrArg Fin.succ h))

open scoped Classical in
omit [Fintype I] in
private theorem fours (h : TwoThree C w) (s : Finset I) (c : ℕ) (size : 4 * c ≤ s.card) :
    Groups (2 * C) (mirror C w) s c := by
  induction c generalizing s with
  | zero => exact ⟨Fin.elim0, by simp, by simp, fun {i} => Fin.elim0 i⟩
  | succ c ih =>
    obtain ⟨A, sub, ha⟩ := exists_subset_card_eq (show 4 ≤ s.card by omega)
    apply prepend sub
    · have l := (bounds h A).2
      have e := total h A
      rw [ha] at l e
      omega
    · exact ih _ (by rw [card_sdiff_of_subset sub]; omega)

open scoped Classical in
omit [Fintype I] in
private theorem convert_triples {s : Finset I} {m : ℕ} (h : TwoThree C w)
    (f : Tri C w s m) :
    3 * m ≤ s.card ∧ Place C w s ((s.card + 1 - m) / 2) ∧
    Groups (2 * C) (mirror C w) s ((s.card + m) / 4) := by
  induction f with
  | empty s => exact ⟨by omega, pairs h s _ (by omega), fours h s _ (by omega)⟩
  | @add A s m sub ha hw _ ih =>
    obtain ⟨n, place, cover⟩ := ih
    have e := card_sdiff_of_subset sub
    have := card_le_card sub
    refine ⟨by omega, ?_, ?_⟩
    · have z := place.add A hw
      rw [union_sdiff_of_subset sub] at z
      exact z.more (by omega)
    · rw [show (s.card + (m + 1)) / 4 = ((s \ A).card + m) / 4 + 1 by omega]
      apply prepend sub _ cover
      have a := total h A
      rw [ha] at a
      omega

open scoped Classical in
theorem integer_mirror (h : TwoThree C w) (pos : 0 < C)
    (opt : IsLeast {d | Packs C w d} p) :
    IsGreatest {c | Skives (2 * C) (mirror C w) c} ((Fintype.card I - p) / 2) := by
  constructor
  · obtain ⟨f, hf⟩ := opt.1
    let g (j : Fin p) := univ.filter (fun i => f i = j)
    have dis : Pairwise fun i j => Disjoint (g i) (g j) := by
      intro i j ne
      exact disjoint_left.mpr fun _ hi hj =>
        ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have ok (j) : (∑ i ∈ g j, w i) ≤ C := by
      simp only [g, sum_filter]
      convert hf j using 1
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    let s := univ.filter fun i => (g i).card = 3
    have H := extract g dis (fun i _ => ok i) s
      (fun _ hi => (mem_filter.mp hi).2) univ (by simp)
    have le : Fintype.card I ≤ 2 * p + s.card := by
      have total : (∑ j, (g j).card) = Fintype.card I := by
        simpa [g] using sum_card_fiberwise_eq_card_filter univ univ f
      have step (i : Fin p) : (g i).card ≤ 2 + (if (g i).card = 3 then 1 else 0) := by
        have l := (bounds h (g i)).1
        have a := ok i
        have t : (g i).card ≤ 3 := by
          by_contra! hh
          have := Nat.mul_le_mul_left (C + 1) (show 4 ≤ (g i).card by omega)
          omega
        split <;> omega
      rw [← total]
      simpa [s, sum_add_distrib, sum_boole, Nat.mul_comm] using
        sum_le_sum (s := univ) (fun i _ => step i)
    obtain ⟨n, a, b⟩ := convert_triples h H
    rw [card_univ] at a b n
    have := opt.2 a.total
    change Groups _ _ univ _
    rwa [show (Fintype.card I - p) / 2 = (Fintype.card I + s.card) / 4 by omega]
  · rintro c ⟨g, _, hg, dis⟩
    let s := univ.filter fun i => (g i).card = 3
    have ok (i) (hi : (g i).card = 3) : (∑ x ∈ g i, w x) ≤ C := by
      have e := total h (g i)
      rw [hi] at e
      have := hg i
      omega
    have H := extract g dis ok s (fun _ hi => (mem_filter.mp hi).2) univ (by simp)
    have le : 4 * c ≤ Fintype.card I + s.card := by
      have total' : (∑ j, (g j).card) ≤ Fintype.card I := by
        rw [← card_biUnion (s := univ) (t := g) (fun _ _ _ _ ne => dis ne)]
        exact card_le_univ _
      have step (i : Fin c) : 4 ≤ (g i).card + (if (g i).card = 3 then 1 else 0) := by
        have l := (bounds (mirror_range h) (g i)).2
        have a := hg i
        have t : 3 ≤ (g i).card := by
          by_contra! hh
          have := Nat.mul_le_mul_right (2 * C) (show (g i).card ≤ 2 by omega)
          by_cases z : (g i).card = 0
          · rw [z] at l; omega
          · omega
        split <;> omega
      have z := sum_le_sum (s := univ) (fun i _ => step i)
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_boole,
        Nat.cast_id] at z
      unfold s
      omega
    obtain ⟨len, a, _⟩ := convert_triples h H
    rw [card_univ] at a len
    have := opt.2 a.total
    omega

open scoped Classical in
omit [Fintype I] in
theorem mirror_close {ε : ℝ} (pos : 0 < C) (h : TwoThree C w)
    (close : ∀ i, |(w i : ℝ) / C - 1 / 3| < ε) :
    ∀ i, |(mirror C w i : ℝ) / ↑(2 * C : ℕ) - 1 / 3| < ε := by
  intro i
  have le : w i ≤ C := by have := h i; omega
  have cp : (0 : ℝ) < C := by exact_mod_cast pos
  have e : (mirror C w i : ℝ) / (↑(2 * C : ℕ) : ℝ) - 1 / 3 =
      -((w i : ℝ) / C - 1 / 3) / 2 := by
    rw [mirror, Nat.cast_sub le]
    push_cast
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [close i, abs_nonneg ((w i : ℝ) / C - 1 / 3)]

open scoped Classical in
/-- Both skiving LPs have value n/3. Use proper = Model.BP, ordinary = Model.CS. -/
def Witness (n c : ℕ) (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ),
    Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
    (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧ IsGreatest {d | Skives C w d} c ∧
    ∀ M : Model, IsGreatest (Scores M C w) ((n : ℝ) / 3)

open scoped Classical in
theorem reflect_instance {n : ℕ} {ε : ℝ} (inst : Realizes n p) (pos : 0 < ε) :
    Witness n ((n - p) / 2) ε := by
  obtain ⟨I, hI, C, w, card, cp, h, inj, close, opt, lp⟩ := inst.near_third pos
  subst n
  refine ⟨I, hI, 2 * C, mirror C w, rfl, by omega, mirror_range h, ?_, mirror_close cp h close,
    integer_mirror h cp opt, fractional_mirror h cp (lp .BP).1⟩
  intro i j eq
  apply inj
  unfold mirror at eq
  have := h i
  have := h j
  omega

open scoped Classical in
theorem rounding (n p : ℕ) (hp : p ≤ n) :
    (n : ℝ) / 3 - ↑((n - p) / 2 : ℕ) =
      ((p : ℝ) - (n : ℝ) / 3) / 2 + ↑((n - p)%2 : ℕ) / 2 := by
  have e : (n : ℝ) = p + 2 * ↑((n - p) / 2 : ℕ) + ↑((n - p)%2 : ℕ) := by
    exact_mod_cast (show n = p + 2 * ((n - p) / 2) + (n - p)%2 by omega)
  linarith

end
end SlotTree.Skiving

namespace SlotTree
open Real Filter Topology Finset
noncomputable section

open scoped Classical in
theorem F_tendsto : Tendsto F atTop atTop := by
  have hn : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp hn
  apply tendsto_atTop_mono' _ _ ((tendsto_sqrt_atTop.comp hd).atTop_div_const
    (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_atTop 0)] with n h d
  change √(log (log n)) / 2 ≤ F n
  linarith [large_F h d]

open scoped Classical in
/-- §7, without the volume assumption. -/
theorem skiving :
    (∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      Skiving.Witness n ((n - binCount n) / 2) ε) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) / 3 - ↑((n - binCount n) / 2 : ℕ)) / F n) atTop (𝓝 (1 / 8)) := by
  obtain ⟨hb, hl⟩ := main_explicit
  constructor
  · filter_upwards [hb] with n hn
    intro ε he
    exact Skiving.reflect_instance hn he
  · have half : Tendsto (fun n => (((binCount n : ℝ) - (n : ℝ) / 3) / F n) / 2)
        atTop (𝓝 (1 / 8)) := by
      convert hl.div_const 2 using 2
      norm_num
    have upper := half.add F_tendsto.inv_tendsto_atTop
    rw [add_zero] at upper
    have eq : ∀ᶠ n in atTop, binCount n ≤ n := by
      filter_upwards [hb] with n hn
      obtain ⟨I, hI, C, w, card, _, h, _, opt, _⟩ := hn
      exact opt.2 (Bins.Place.total (Bins.pairs h univ n (by rw [Finset.card_univ, card]; omega)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' half upper
    · filter_upwards [eq, F_tendsto.eventually (eventually_gt_atTop 0)] with n h hp
      rw [Skiving.rounding n _ h, div_right_comm _ (F n) 2]
      apply div_le_div_of_nonneg_right _ hp.le
      simp only [le_add_iff_nonneg_right]
      positivity
    · filter_upwards [eq, F_tendsto.eventually (eventually_gt_atTop 0)] with n h hp
      dsimp
      rw [Skiving.rounding n _ h, div_right_comm _ (F n) 2, ← one_div (F n), ← add_div _ 1 (F n)]
      apply div_le_div_of_nonneg_right _ hp.le
      have m : (↑((n - binCount n)%2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast
        (show (n - binCount n)%2 ≤ 1 by omega)
      linarith

end
end SlotTree
