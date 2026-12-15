/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FixedStatement
public import LeanPool.EffectiveBGT.Enlarge

/-! # Frozen in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.LogRank.Series
open Finset Fixed
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {Z : ℕ → Subgroup G}
  {c i n b j k l : ℕ} {W X Y T : Finset G} {v w x y : G}

open Classical in
/-- Use only commutators with original letters. Each new generator has a
short spelling, so we can also conjugate by words in the enlarged alphabet. -/
def letters (X : Finset G) : ℕ → Finset G
  | 0 => X
  | d + 1 => letters X d ∪ ((letters X d ×ˢ X).image
      (fun p => p.1⁻¹ * p.2⁻¹ * p.1 * p.2))

open Classical in
theorem letters_sub (X : Finset G) (d : ℕ) : X ⊆ letters X d := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ _ e => exact e.trans subset_union_left

open Classical in
theorem letters_size (size : X.card ≤ b) (d : ℕ) :
    (letters X d).card ≤ (b + 1) ^ (d + 1) := by
  induction d with
  | zero => simpa [letters] using size.trans (Nat.le_succ b)
  | succ d ih =>
    rw [letters, pow_succ, mul_add, mul_one, add_comm]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add ih
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ih size)

open Classical in
theorem spelling (one : (1 : G) ∈ X) (sym : ∀ x ∈ X, x⁻¹ ∈ X) (d : ℕ) :
    letters X d ⊆ X ^ (4 ^ d) := by
  induction d with
  | zero => simp [letters]
  | succ d ih =>
    have u : X ⊆ X ^ (4 ^ d) := (letters_sub _ _).trans ih
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact pad one (ih a) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    obtain ⟨⟨y, z⟩, m, rfl⟩ := mem_image.mp a
    obtain ⟨p, q⟩ := mem_product.mp m
    rw [pow_succ, show 4 ^ d * 4=4 ^ d + 4 ^ d + 4 ^ d + 4 ^ d by omega]
    exact mul_pow (mul_pow (mul_pow (Balls.symmetric sym _ _ (ih p)) (u (sym _ q))) (ih p)) (u q)

variable (S : Series U Z c)
include S

open Classical in
omit [DecidableEq G] in
theorem bracket (hx : x ∈ U) (hy : y ∈ Z (i + 1)) :
    y⁻¹ * x⁻¹ * y * x ∈ Z i := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    (Z i).inv_mem (S.comm i (U.inv_mem hx) ((Z (i + 1)).inv_mem hy))

open Classical in
theorem truncate (sub : ∀ x ∈ X, x ∈ U) (d j : ℕ) (hj : j ≤ c) :
    ∀ x ∈ letters X d, x ∈ letters X j ∨ x ∈ Z (c - j) := by
  induction j generalizing d with
  | zero =>
    rw [Nat.sub_zero, S.top]
    induction d with
    | zero => exact fun _ h => .inr (sub _ h)
    | succ d ih =>
      intro x hx
      rcases mem_union.mp hx with a|a
      · exact ih _ a
      obtain ⟨⟨y, z⟩, m, rfl⟩ := mem_image.mp a
      obtain ⟨p, q⟩ := mem_product.mp m
      have u := (ih _ p).elim (sub _) id
      exact .inr (U.mul_mem (U.mul_mem (U.mul_mem (U.inv_mem u) (U.inv_mem (sub _ q))) u) (sub _ q))
  | succ j ih =>
    induction d with
    | zero => exact fun _ h => .inl (letters_sub _ _ h)
    | succ d rec =>
      intro x hx
      rcases mem_union.mp hx with a|a
      · exact rec _ a
      obtain ⟨⟨y, z⟩, m, rfl⟩ := mem_image.mp a
      obtain ⟨p, q⟩ := mem_product.mp m
      rcases ih d (by omega) _ p with h|h
      · exact .inl (mem_union_right _ (mem_image.mpr ⟨(y, z), mem_product.mpr ⟨h, q⟩, rfl⟩))
      rw [show c - j=c - (j + 1) + 1 by omega] at h
      exact .inr (S.bracket (sub _ q) h)

open Classical in
omit S in
/-- A finite alphabet and a bounded word representation of the new letters in an enlargement step.
-/
structure Dictionary (U : Subgroup G) (Z : ℕ → Subgroup G) (X Y : Finset G) (l : ℕ) : Prop where
  one : (1 : G) ∈ X
  sub : ∀ x ∈ X, x ∈ U
  unit : (1 : G) ∈ Y
  spell : Y ⊆ X ^ l
  closed : ∀ y ∈ Y, ∀ x ∈ X, y⁻¹ * x⁻¹ * y * x ∈ Y ∨ y⁻¹ * x⁻¹ * y * x ∈ Z 0

variable (D : Dictionary U Z X Y l)
include D

open Classical in
theorem conjugated (hv : v ∈ X ^ j) (hy : y ∈ Y ∨ y ∈ Z 0) (lo : y ∈ Z i)
    (bound : Z i ≤ Z k) :
    ∃ z ∈ (slice Y (Z k)) ^ ((j + 1) ^ i), z⁻¹ * (v⁻¹ * y * v) ∈ Z 0 := by
  have one : (1 : G) ∈ slice Y (Z k) := mem_filter.mpr ⟨D.unit, (Z _).one_mem⟩
  have su : ∀ x ∈ slice Y (Z k), x ∈ U := fun _ h => S.le _ (mem_filter.mp h).2
  induction j generalizing y i v with
  | zero =>
    simp only [pow_zero, mem_one] at hv
    subst v
    rcases hy with m|m
    · exact ⟨y, by simp [slice, m, bound lo], by simp⟩
    exact ⟨1, one_mem_pow one, by simpa⟩
  | succ j ih =>
    cases i with
    | zero => exact ⟨1, one_mem_pow one, by simpa using S.normal _ (in_pow D.sub _ _ hv) lo⟩
    | succ i =>
      rcases hy with m|m
      · rw [pow_succ'] at hv
        obtain ⟨x, hx, u, hu, rfl⟩ := Finset.mem_mul.mp hv
        obtain ⟨a, ma, ea⟩ := ih hu (.inl m) lo bound
        obtain ⟨b, mb, eb⟩ := ih hu (D.closed _ m _ hx) (S.bracket (D.sub _ hx) lo)
          ((S.mono (Nat.le_succ i)).trans bound)
        refine ⟨a * b, pad one (mul_pow ma mb) ?_,?_⟩
        · rw [pow_succ _ i, pow_succ (j + 1 + 1) i, ← Nat.mul_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        have e := S.times ea eb (in_pow su _ _ mb)
        convert e using 2
        group
      exact ⟨1, one_mem_pow one, by simpa using S.normal _ (in_pow D.sub _ _ hv) m⟩

open Classical in
/-- Move a letter across a word v in the presence of a suffix w. Only the
commutator is charged to the next layer. -/
theorem move (hv : v ∈ X ^ j) (hw : w ∈ X ^ k) (hy : y ∈ Y) (lo : y ∈ Z (i + 1)) :
    ∃ z ∈ (slice Y (Z i)) ^ (j * (j + k + 1) ^ i), (v * y * w * z)⁻¹ * (y * v * w) ∈ Z 0 := by
  have one : (1 : G) ∈ slice Y (Z i) := mem_filter.mpr ⟨D.unit, (Z _).one_mem⟩
  induction j generalizing v with
  | zero =>
    simp only [pow_zero, mem_one] at hv
    exact ⟨1, one_mem_pow one, by simp [hv, mul_assoc]⟩
  | succ j ih =>
    rw [pow_succ'] at hv
    obtain ⟨x, hx, u, hu, rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨a, ma, ea⟩ := ih hu
    obtain ⟨b, mb, eb⟩ := S.conjugated D (mul_pow hu hw) (D.closed _ hy _ hx)
      (S.bracket (D.sub _ hx) lo) le_rfl
    refine ⟨a * b, pad one (mul_pow ma mb) ?_,?_⟩
    · rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have ub := S.le _ (in_pow (fun _ m => (mem_filter.mp m).2) _ _ mb)
    have e := S.times ea eb ub
    convert e using 1
    group

open Classical in
omit S in
theorem spell_word (sub : T ⊆ Y) (hv : v ∈ T ^ j) : v ∈ X ^ (j * l) := by
  rw [mul_comm, pow_mul]
  exact Finset.pow_subset_pow_left (sub.trans D.spell) hv

open Classical in
theorem extract_letter (sub : T ⊆ Y) (low : ∀ t ∈ T, t ∈ Z (i + 1))
    (hx : x ∈ T) (hz : v ∈ T ^ n) {B : ℕ}
    (big : n * l * (2 * (n * l) + 1) ^ i ≤ B) :
    ∃ j ≤ n, ∃ w ∈ (insert 1 (T.erase x)) ^ n, ∃ a ∈ (slice Y (Z i)) ^ (n * B),
      (x ^ j * w * a)⁻¹ * v ∈ Z 0 := by
  let R := insert 1 (T.erase x)
  have one : (1 : G) ∈ R := mem_insert_self ..
  have sy : R ⊆ Y := insert_subset D.unit ((erase_subset ..).trans sub)
  have unit : (1 : G) ∈ slice Y (Z i) := mem_filter.mpr ⟨D.unit, (Z _).one_mem⟩
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, mem_one] at hz
    exact ⟨0, le_rfl, 1, one_mem_pow one, 1, one_mem_pow unit, by simp [hz]⟩
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨y, hy, z, mz, rfl⟩ := Finset.mem_mul.mp hz
    have le : n * l ≤ (n + 1) * l := Nat.mul_le_mul_right _ (Nat.le_succ n)
    obtain ⟨j, hj, w, mw, a, ma, ea⟩ := ih mz (le_trans (by gcongr) big)
    rw [Nat.succ_mul n B]
    by_cases h : y = x
    · subst y
      refine ⟨j + 1, by omega, w, pad one mw (Nat.le_succ _), a, pad unit ma (by omega),?_⟩
      simpa only [pow_succ' x, mul_assoc, mul_inv_rev, inv_mul_cancel_left] using ea
    have pv : x ^ j ∈ T ^ j := Finset.pow_mem_pow hx
    obtain ⟨d, md, ed⟩ := S.move D (spell_word D sub pv) (spell_word D sy mw) (sub hy) (low y hy)
    have jl := (Nat.mul_le_mul_right l hj).trans le
    refine ⟨j, by omega, y * w,?_, d * a, pad unit (mul_pow md ma) ?_,?_⟩
    · rw [pow_succ']
      exact mul_mem_mul (mem_insert_of_mem (mem_erase.mpr ⟨h, hy⟩)) mw
    · rw [add_comm _ (n * B)]
      exact Nat.add_le_add_left ((Nat.mul_le_mul jl
        (Nat.pow_le_pow_left (by omega) i)).trans big) _
    have ua := S.le _ (in_pow (fun _ m => (mem_filter.mp m).2) _ _ ma)
    have e := S.times ed (show a⁻¹ * a ∈ Z 0 by simp) ua
    rw [← mul_assoc (x ^ j), ← mul_assoc _ d]
    apply chain e
    simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left] using ea

open Classical in
/-- Collect all letters before recursively collecting the errors. The
word being sorted stays of length n during the whole pass. -/
theorem sort_layer (sub : T ⊆ Y) (low : ∀ t ∈ T, t ∈ Z (i + 1)) (h : ℕ)
    (card : (T.erase 1).card ≤ h) (n B : ℕ) (big : n * l * (2 * (n * l) + 1) ^ i ≤ B) :
    ∃ F : Finset G, F.card ≤ (n + 1) ^ h ∧ ∀ z ∈ T ^ n,
      ∃ r ∈ F, ∃ a ∈ (slice Y (Z i)) ^ (h * (n * B)), (r * a)⁻¹ * z ∈ Z 0 := by
  have one : (1 : G) ∈ slice Y (Z i) := mem_filter.mpr ⟨D.unit, (Z _).one_mem⟩
  have empty {T : Finset G} (ne : ¬ (T.erase 1).Nonempty) (h : ℕ) :
      ∃ F : Finset G, F.card ≤ (n + 1) ^ h ∧ ∀ z ∈ T ^ n,
        ∃ r ∈ F, ∃ a ∈ (slice Y (Z i)) ^ (h * (n * B)), (r * a)⁻¹ * z ∈ Z 0 := by
    have s : T ⊆ (1 : Finset G) := fun x hx => mem_one.mpr
      (by_contra fun p => ne ⟨x, mem_erase.mpr ⟨p, hx⟩⟩)
    refine ⟨{1}, by rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega),
      fun z hz => ⟨1, by simp, 1, one_mem_pow one,?_⟩⟩
    have m := Finset.pow_subset_pow_left s hz
    simp at m
    simp [m]
  induction h generalizing T with
  | zero => exact empty (fun m => (Nat.not_lt_of_ge card) (card_pos.mpr m)) _
  | succ h ih =>
      by_cases ne : (T.erase 1).Nonempty
      case neg => exact empty ne _
      obtain ⟨x, hx⟩ := ne
      obtain ⟨nx, mx⟩ := mem_erase.mp hx
      let R := insert 1 (T.erase x)
      have sy : R ⊆ Y := insert_subset D.unit ((erase_subset ..).trans sub)
      have lo : ∀ t ∈ R, t ∈ Z (i + 1) := by
        intro t ht
        rcases mem_insert.mp ht with rfl|e
        · exact (Z _).one_mem
        exact low _ (mem_of_mem_erase e)
      have small : (R.erase 1).card ≤ h := by
        unfold R
        rw [erase_insert_eq_erase, erase_right_comm, card_erase_of_mem hx]
        omega
      obtain ⟨F, sz, cov⟩ := ih sy lo small
      refine ⟨((range (n + 1)).image (x^·)) * F, card_mul_le.trans ?_,?_⟩
      · rw [pow_succ']
        exact Nat.mul_le_mul (card_image_le.trans (card_range _).le) sz
      intro z hz
      obtain ⟨j, hj, w, mw, a, ma, ea⟩ := S.extract_letter D sub low mx hz big
      obtain ⟨r, mr, d, md, ed⟩ := cov _ mw
      rw [Nat.succ_mul]
      refine ⟨x ^ j * r, mul_mem_mul (mem_image_of_mem _ (mem_range.mpr (by omega : j<n + 1))) mr,
        d * a, mul_pow md ma,?_⟩
      have ua := S.le _ (in_pow (fun _ m => (mem_filter.mp m).2) _ _ ma)
      have e := S.times ed (show a⁻¹ * a ∈ Z 0 by simp) ua
      apply chain _ ea
      simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left] using e

open Classical in
omit S D in
theorem error_length (b : ℕ) (hn : 0 < n) (hi : i ≤ c) :
    alphabet c b * (n * (n * 4 ^ c * (2 * (n * 4 ^ c) + 1) ^ i)) + 1 ≤ (n + 1) ^ (degreeFactor c b
        - 1) := by
  let m := n + 1
  have two : 2 ≤ m := by unfold m; omega
  have h : alphabet c b ≤ m ^ ((2 * b + 2) * (c + 1)) := by
    rw [alphabet, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two _)) _
  have f : n * 4 ^ c ≤ m ^ (1 + 2 * c) := by
    rw [pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.pow_le_pow_left two 2) _)
  have g : 2 * (n * 4 ^ c) + 1 ≤ m ^ (3 + 2 * c) := by
    rw [show 3 + 2 * c=2 + (1 + 2 * c) by omega, pow_add]
    have w := Nat.mul_le_mul (Nat.pow_le_pow_left two 2) f
    have := Nat.mul_pos hn (by positivity : 0 < 4 ^ c)
    omega
  have u := Nat.mul_le_mul h (Nat.mul_le_mul (show n ≤ m ^ 1 by simp [m])
    (Nat.mul_le_mul f ((Nat.pow_le_pow_left g i).trans (Nat.pow_le_pow_right (by positivity) hi))))
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add] at u
  unfold degreeFactor
  rw [show ∀ x : ℕ, x + 2 - 1=x + 1 by intro; omega, pow_succ]
  apply le_trans (Nat.add_le_add_right u 1)
  change m ^ _ + 1 ≤ m ^ _ * m
  have pos (j : ℕ) : 1 ≤ m ^ j := Nat.one_le_pow _ _ (by omega)
  nlinarith [pos ((2 * b + 2) * (c + 1) + (1 + (1 + 2 * c + (3 + 2 * c) * c)))]

open Classical in
omit D in
theorem frozen_count (dict : Dictionary U Z X Y (4 ^ c)) (size : Y.card ≤ alphabet c b)
    (hi : i ≤ c) (sub : T ⊆ Y) (low : ∀ t ∈ T, t ∈ Z i) :
    Count (Z 0) T ((alphabet c b + 1) * (degreeFactor c b) ^ i) := by
  induction i generalizing T with
  | zero =>
    intro n
    exact ⟨{1}, by rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega),
      fun z hz => ⟨1, by simp, by simpa using in_pow low n _ hz⟩⟩
  | succ i ih =>
    intro n
    by_cases hn : n = 0
    · subst n
      refine ⟨{1}, by simp, ?_⟩
      intro z hz
      simp only [pow_zero, mem_one] at hz
      subst z
      exact ⟨1, by simp, by simp⟩
    let B := n * 4 ^ c * (2 * (n * 4 ^ c) + 1) ^ i
    let N := alphabet c b * (n * B)
    have small : (T.erase 1).card ≤ alphabet c b :=
      (card_le_card ((erase_subset ..).trans sub)).trans size
    obtain ⟨F, sz, cov⟩ := S.sort_layer dict sub low _ small n B le_rfl
    have t : slice Y (Z i) ⊆ Y := filter_subset ..
    obtain ⟨M, sz', cov'⟩ := ih (by omega) t (fun _ m => (mem_filter.mp m).2) N
    refine ⟨F * M, card_mul_le.trans ?_,?_⟩
    · apply (Nat.mul_le_mul sz (sz'.trans
        (Nat.pow_le_pow_left (error_length b (Nat.pos_of_ne_zero hn) (by omega : i ≤ c)) _))).trans
      rw [← pow_mul, ← pow_add, pow_succ (degreeFactor c b), ← mul_assoc (alphabet c b + 1)]
      apply Nat.pow_le_pow_right (by omega)
      have p : 1 ≤ degreeFactor c b := by unfold degreeFactor; omega
      have u : alphabet c b ≤ (alphabet c b + 1) * degreeFactor c b ^ i :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos p _))
      nlinarith [Nat.sub_add_cancel p]
    intro z hz
    obtain ⟨r, mr, a, ma, ea⟩ := cov _ hz
    obtain ⟨q, mq, eq⟩ := cov' a ma
    exact ⟨r * q, mul_mem_mul mr mq, chain (y := r * a) (by
      simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left] using eq) ea⟩

open Classical in
omit S D in
/-- A polynomial bound on the relative size of every finite-set power. -/
def Growth (W : Finset G) (D : ℕ) :=
  ∀ n : ℕ, (W ^ n).card ≤ (n + 1) ^ D * W.card

open Classical in
omit D in
theorem frozen_growth (H : Region U (Z 0) W b) : Growth W (base c b) := by
  obtain ⟨X, size, sub, cov⟩ := H.cover
  let V := insert (1 : G) (X ∪ X⁻¹)
  have one : (1 : G) ∈ V := mem_insert_self ..
  have sym : ∀ x ∈ V, x⁻¹ ∈ V := by
    intro x hx
    simpa [V, or_comm, or_left_comm, or_assoc] using hx
  have su : ∀ x ∈ V, x ∈ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact U.one_mem
    rcases mem_union.mp e with m|m
    · exact sub _ m
    simpa using U.inv_mem (sub _ (show x⁻¹ ∈ X by simpa using m))
  have szV : V.card ≤ 2 * b + 1 := by
    have a := (card_insert_le (1 : G) (X ∪ X⁻¹)).trans (Nat.add_le_add_right (card_union_le ..) 1)
    rw [card_inv] at a
    unfold V
    omega
  have d : Dictionary U Z V (letters V c) (4 ^ c) := by
    refine ⟨one, su, letters_sub _ _ one, spelling one sym _,?_⟩
    intro y hy x hx
    simpa only [Nat.sub_self] using S.truncate su (c + 1) c le_rfl _
      (mem_union_right _ (mem_image.mpr ⟨(y, x), mem_product.mpr ⟨hy, hx⟩, rfl⟩))
  have bnd : (letters V c).card ≤ alphabet c b := letters_size szV _
  have inc : X ⊆ letters V c := (subset_union_left.trans (subset_insert ..)).trans (letters_sub V c)
  intro n
  by_cases hn : n = 0
  · simpa [hn] using (card_pos.mpr (show W.Nonempty from ⟨_, H.one⟩))
  obtain ⟨F, sz, h⟩ := S.frozen_count d bnd (le_refl c) inc (by rwa [S.top]) n
  have ub : W ^ n ⊆ F * (W ^ 2) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp (powers_cover cov n (pad H.one hz (Nat.le_succ
        _)))
    obtain ⟨r, mr, er⟩ := h _ hx
    rw [sq]
    exact Finset.mem_mul.mpr ⟨r, mr, _, mul_mem_mul (H.incl _ er) hy, by group⟩
  have sm : (W ^ 2).card ≤ (n + 1) ^ (b + 1) * W.card :=
    (card_le_card cov).trans (card_mul_le.trans (Nat.mul_le_mul_right _
      (size.trans (Nat.lt_two_pow_self.le.trans
        ((Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) b).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))))))
  rw [base, add_assoc, pow_add, mul_assoc]
  exact (card_le_card ub).trans (card_mul_le.trans (Nat.mul_le_mul sz sm))

end BGT.LogRank.Series
