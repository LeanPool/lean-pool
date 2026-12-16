/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.HallWitt
public import LeanPool.EffectiveBGT.Tails

/-! # Boxes in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
open Finset
variable {G : Type} {L : Local G} {C : Chart L} {r D P : ℕ} {δ : ℝ}

open Classical in
/-- The enlargement used to count ordered coordinate vectors for arbitrary words. -/
def factor (_ : ℕ) : ℕ := 4
open Classical in
/-- The normal-form constant for the progression obtained from a chart of dimension bound `D`. -/
def normalC (D : ℕ) : ℝ := ((factor D ^ D : ℕ) : ℝ)

open Classical in
theorem factor_one (D : ℕ) : 1 ≤ factor D := by unfold factor; decide
open Classical in
theorem normalC_one (D : ℕ) : 1 ≤ normalC D := by
  unfold normalC
  exact_mod_cast one_le_pow₀ (factor_one D)

open Classical in
/-- The common radius at which packing and linear independence are both available. -/
def cutoff (D P : ℕ) := min (limit D P) (linearRadius D)

open Classical in
theorem cutoff_pos (D P : ℕ) : 0 < cutoff D P :=
  lt_min (limit_pos D P) (linearRadius_pos D)

open Classical in
theorem normalC_eq (D : ℕ) : normalC D = (2 : ℝ) ^ (2 * D) := by
  rw [normalC, factor, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  norm_num

open Classical in
/-- All the local product domains are fixed before the choice of chart. -/
structure Budget (r D : ℕ) (δ : ℝ) : Prop where
  rank : r ≤ D
  pos : 0 < δ
  tiny : growth r * δ ≤ 1 / 1000000
  boxes : growth r * (r * δ) ≤ 1 / 10000000
  aux : (r : ℝ) * (normalC D * δ) ≤ 1
  tree : (4 : ℝ) ^ (r + 1) * δ ≤ 1 / 10
  slack : (growth r) ^ 3 * ((r : ℝ) + 1) ^ 2 * δ ≤ 1 / 10000000

open Classical in
theorem growth_le_pow (D : ℕ) : growth D ≤ (2 : ℝ) ^ (34 * D) := by
  rw [growth, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

open Classical in
theorem succ_le_pow (D : ℕ) : (D : ℝ) + 1 ≤ 2 ^ D := by
  exact_mod_cast (show D + 1 ≤ 2 ^ D from Nat.lt_two_pow_self)

open Classical in
theorem radius_budget (h : r ≤ D) (pos : 0 < δ) (le : δ ≤ linearRadius D) :
    Budget r D δ := by
  have g := growth_pos r
  have sub {b : ℝ} {n : ℕ} (_p : 0 ≤ b) (bnd : b ≤ 2 ^ n) (hn : n + 24 ≤ 128 * (D + 1)) :
      b * δ ≤ 1 / 10000000 := by
    apply (mul_le_mul bnd le pos.le (by positivity)).trans
    rw [linearRadius, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num),
        one_mul]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (10000000 : ℝ) ≤ 2 ^ 24) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hn)
  have gr := growth_le_pow r
  have z := succ_le_pow r
  have v : (r : ℝ) ≤ 2 ^ r := by linarith
  refine ⟨h, pos,?_,?_,?_,?_,?_⟩
  · exact (sub g.le gr (by omega)).trans (by norm_num)
  · rw [← mul_assoc]
    exact sub (by positivity) ((mul_le_mul gr v (by positivity) (by positivity)).trans_eq
      (pow_add _ _ _).symm) (by omega)
  · rw [← mul_assoc, normalC_eq]
    exact (sub (by positivity) ((mul_le_mul_of_nonneg_right v (by positivity)).trans_eq
      (pow_add _ _ _).symm) (by omega)).trans (by norm_num)
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact (sub (by positivity) le_rfl (by omega)).trans (by norm_num)
  · have u := mul_le_mul (pow_le_pow_left₀ g.le gr 3)
      (pow_le_pow_left₀ (by positivity) z 2) (by positivity) (by positivity)
    rw [← pow_mul, ← pow_mul, ← pow_add] at u
    exact sub (by positivity) u (by omega)

open Classical in
theorem cutoff_budget (P : ℕ) (h : r ≤ D) : Budget r D (cutoff D P) :=
  radius_budget h (cutoff_pos _ _) (min_le_right _ _)

open Classical in
theorem Budget.small (b : Budget r D δ) : δ ≤ 1 / 1000000 :=
  (le_mul_of_one_le_left b.pos.le (growth_one r)).trans b.tiny

open Classical in
theorem Budget.cost (b : Budget r D δ) : (r : ℝ) * δ ≤ 1 / 1000000 :=
  (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) b.pos.le)
    (growth_one r)).trans (b.boxes.trans (by norm_num))

open Classical in
/-- The side lengths obtained by dividing the available radius by each generator cost. -/
def sides (δ : ℝ) (m : Fin r → ℝ) := fun i => δ / m i

open Classical in
/-- The defined products represented by words that fit the given generator bounds. -/
def values (L : Local G) (g : Fin r → G) (N : Fin r → ℝ) : Set G :=
  {z | ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter g)) z}

open Classical in
/-- The finite word progression obtained from the chart. -/
def progression (C : Chart L) (g : Fin r → G) (N : Fin r → ℝ) : Finset G :=
  letI := C.finite
  (Set.toFinite (values L g N)).toFinset

variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop} {N : Fin r → ℝ}

open Classical in
theorem mem_progression {x : G} : x ∈ C.progression g N ↔ x ∈ values L g N := by
  unfold progression
  exact Set.Finite.mem_toFinset _

open Classical in
theorem values_box (C : Chart L) {c : ℝ} (le : ∀ i, N i * C.d (g i) ≤ c)
    (small : (r : ℝ) * c ≤ 1) : L.Box g N (values L g N) :=
  ⟨fun _ fit => ⟨_, C.product _ ((C.fits_cost fit le).trans small)⟩, fun _ => Iff.rfl⟩

namespace Tower
variable (T : Tower δ C g m S)
include T

open Classical in
theorem side_one (i : Fin r) : 1 ≤ sides δ m i := (one_le_div (T.pos i)).mpr (T.le i)

open Classical in
theorem side_pos (i : Fin r) : 0 < sides δ m i := zero_lt_one.trans_le (T.side_one i)

open Classical in
theorem side_cost (i : Fin r) : sides δ m i * C.d (g i) ≤ δ :=
  (mul_le_mul_of_nonneg_left (T.gen i) (T.side_pos i).le).trans_eq
    (div_mul_cancel₀ _ (T.pos i).ne')

open Classical in
theorem main_box (b : Budget r D δ) :
    L.Box g (sides δ m) (C.progression g (sides δ m)) :=
  ⟨(C.values_box T.side_cost (b.cost.trans (by norm_num))).1, fun _ => mem_progression⟩

open Classical in
theorem exponent_bound (b : Budget r D δ) {n : Fin r → ℤ}
    (hn : ∀ i, |(n i : ℝ)| ≤ sides δ m i) : expCost m n ≤ 1 / 1000000 := by
  apply le_trans _ b.cost
  simpa [expCost] using sum_le_sum (s := univ)
    (fun i _ => (le_div_iff₀ (T.pos i)).mp (hn i))

open Classical in
theorem realization {n : Fin r → ℤ} (le : expCost m n ≤ 1 / 1000000) :
    L.Product (L.sequence g n) (L.val (L.sequence g n)) :=
  C.product _ ((C.sequence_cost T.gen n).trans (le.trans (by norm_num)))

open Classical in
theorem contains_ball (b : Budget r D δ) {x : G} (hx : C.d x ≤ δ / growth D) :
    x ∈ C.progression g (sides δ m) := by
  have h : growth r * C.d x ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (growth_mono b.rank) (C.nn x)).trans
      ((le_div_iff₀ (growth_pos D)).mp hx)
  obtain ⟨n, cost, _, eq⟩ := T.expand 0 x (T.tiny (b.small.trans (by norm_num)) x h)
    (h.trans b.small)
  refine mem_progression.mpr ⟨ordered n, ordered_fits.mpr ?_,?_⟩
  · intro i
    exact (le_div_iff₀ (T.pos i)).mpr ((expCost_entry T.pos n i).trans (cost.trans h))
  exact eq ▸ T.realization (cost.trans (h.trans b.small))

open Classical in
theorem proper_box (b : Budget r D δ) : L.Proper g (sides δ m) (normalC D) := by
  have aux (n : Fin r → ℤ) (hn : ∀ i, |(n i : ℝ)| ≤ sides δ m i / normalC D) :=
    T.exponent_bound b (n := n) (fun i =>
      (hn i).trans (div_le_self (T.side_pos i).le (normalC_one D)))
  intro n hn
  refine ⟨_, T.realization (aux n hn),?_⟩
  intro l hl p
  exact T.proper l n (aux l hl) (aux n hn) (Paths.product_val p)

open Classical in
theorem aux_box (b : Budget r D δ) (i j : Fin r) :
    let M := fun k => if j < k then normalC D * sides δ m k / (sides δ m i * sides δ m j) else 0
    L.Box g M (values L g M) := by
  apply C.values_box _ b.aux
  intro k
  have nc := zero_lt_one.trans_le (normalC_one D)
  have pd := b.pos
  split
  · have den := one_le_mul_of_one_le_of_one_le (T.side_one i) (T.side_one j)
    have pk := T.side_pos k
    exact (mul_le_mul_of_nonneg_right (div_le_self (by positivity) den) (C.nn _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.side_cost k) nc.le)
  rw [zero_mul]
  positivity

open Classical in
theorem aux_coord (b : Budget r D δ) (i j k : Fin r) :
    growth r * (m i * m j) / m k ≤
      normalC D * sides δ m k / (sides δ m i * sides δ m j) := by
  have pi := T.pos i
  have pj := T.pos j
  have pk := T.pos k
  have pd := b.pos
  have l : growth r ≤ normalC D / δ :=
    (le_div_iff₀ pd).mpr (b.tiny.trans ((by norm_num : (1 : ℝ) / 1000000 ≤ 1).trans
      (normalC_one D)))
  calc
    _ ≤ (normalC D / δ) * (m i * m j) / m k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (by positivity)) pk.le
    _ = _ := by unfold sides; field_simp

open Classical in
theorem triangular (b : Budget r D δ) : L.Triangular g (sides δ m) (normalC D) := by
  intro i j lt a d
  let x := L.readLetter g (i, a)
  let y := L.readLetter g (j, d)
  have ux : C.d x ≤ m i := T.read_le _ _
  have uy : C.d y ≤ m j := T.read_le _ _
  have p := T.pos i
  have q := T.pos j
  have sm : C.d x + C.d y ≤ 1 / 20 := by linarith [T.le i, T.le j, b.small]
  obtain ⟨prod, bound⟩ := C.comm_spec (sm.trans (by norm_num))
  have hz := bound.trans (mul_le_mul ux uy (C.nn _) p.le)
  have h : m i * m j ≤ δ :=
    (mul_le_of_le_one_right p.le ((T.le j).trans (b.small.trans (by norm_num)))).trans (T.le i)
  have len := mul_le_mul_of_nonneg_left hz (growth_pos r).le
  have cost := len.trans ((mul_le_mul_of_nonneg_left h (growth_pos r).le).trans b.tiny)
  obtain ⟨n, cn, pre, eq⟩ := T.expand _ _ (T.bracket_tail b.small i j lt a d _ prod) cost
  refine ⟨_, T.aux_box b i j, L.comm x y, ⟨ordered n, ordered_fits.mpr ?_,?_⟩,?_⟩
  · intro k
    split
    · exact ((le_div_iff₀ (T.pos k)).mpr
        ((expCost_entry T.pos n k).trans (cn.trans len))).trans (T.aux_coord b i j k)
    next h =>
      rw [pre k (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (le_of_not_gt h)))]
      simp
  · exact eq ▸ T.realization (cn.trans cost)
  rw [← C.bracket_letters g (i, a) (j, d) sm]
  apply C.product
  apply (C.word_length_bound g (fun k => (T.gen k).trans (T.le k)) _).trans
  rw [show (Local.bracket [(i, a)] [(j, d)]).length = 4 from rfl]
  norm_num
  linarith [b.small]

end Tower
end BGT.Local.Chart
