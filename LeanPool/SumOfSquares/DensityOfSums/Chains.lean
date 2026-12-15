/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Antichain
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antichains in products of chains

For `M : ι → ℕ` with all `M i ≥ 1`, let `B = ∏ i, {0, …, M i - 1}` (`DensityOfSums.box M univ`),
ordered componentwise, with rank `|x| = ∑ i, x i`, and let `V = ∑ i, (M i ^ 2 - 1) / 12` be the
variance of the rank of a uniform point of `B`.

* `ProbabilityTheory.DensityOfSums.card_sq_mul_le_of_isAntichain`: every antichain `A ⊆ B` has
  `|A|² V ≤ 4 |B|²`.

## Proof sketch

*Symmetric chains.* By induction on the coordinates, `B` is partitioned into chains
`x_s < x_{s+1} < … < x_{N-s}` with `|x_r| = r`, where `N = ∑ i, (M i - 1)`: given such a chain
`c` of length `ℓ` and a new coordinate with values `{0, …, m - 1}`, the product `c × {0, …, m-1}`
is the union over `j < min ℓ m` of the chains `(c_j, 0), …, (c_j, m-1-j), (c_{j+1}, m-1-j), …,
(c_{ℓ-1}, m-1-j)`. Each chain meets an antichain at most once and the middle rank `⌊N/2⌋` exactly
once, so `|A| ≤ f(⌊N/2⌋)` for the rank counts `f(k) = #{x ∈ B | |x| = k}`.

*Log-concavity.* `f` is an iterated convolution of indicators of intervals. Such a convolution
has `f(a) f(d) ≤ f(b) f(c)` whenever `a ≤ b, c` and `b + c = a + d`, by the 2 × 2 Cauchy–Binet
identity for the Toeplitz matrices `(f(k - y))` and `(1[0 ≤ y - l < m])`.

*Peak bound.* With `T = ∑_{s ≥ 0} f(b₀ + s)`, log-concavity gives
`f(b₀) ∑_{r ≥ s} f(b₀ + r) ≤ f(b₀ + s) T`; summing with weights `1` and `2s + 1` gives
`f(b₀)² ∑_s s² f(b₀ + s) ≤ 2 T³`. With the same on the left, `f(b₀)² ∑_x (|x| - b₀)² ≤ 4 |B|³`,
while `∑_x (|x| - b₀)² ≥ |B| V` by additivity of variances.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory.DensityOfSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box of points `x : ι → ℕ` with `x i < M i` for `i ∈ s` and `x i = 0` otherwise. -/
def box (M : ι → ℕ) (s : Finset ι) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i ↦ if i ∈ s then range (M i) else {0}

/-- The rank `∑ i, x i` of a point. -/
def rank (x : ι → ℕ) : ℕ := ∑ i, x i

/-- The full box consists of the points with `x i < M i` for all `i`. -/
theorem mem_box_univ {M : ι → ℕ} {x : ι → ℕ} : x ∈ box M univ ↔ ∀ i, x i < M i := by
  simp [box]

/-- The full box has `∏ i, M i` points. -/
theorem card_box_univ (M : ι → ℕ) : #(box M univ) = ∏ i, M i := by
  simp [box]

private lemma mem_box {M : ι → ℕ} {s : Finset ι} {x : ι → ℕ} :
    x ∈ box M s ↔ ∀ i, (i ∈ s → x i < M i) ∧ (i ∉ s → x i = 0) := by
  simp only [box, Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

private lemma mem_box_insert {M : ι → ℕ} {s : Finset ι} {a : ι} (ha : a ∉ s) {w : ι → ℕ} :
    w ∈ box M (insert a s) ↔ Function.update w a 0 ∈ box M s ∧ w a < M a := by
  simp only [mem_box, mem_insert]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, (h a).1 (Or.inl rfl)⟩
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simpa [Function.update_of_ne hia, hia] using h i
  · rintro ⟨h, hwa⟩ i
    by_cases hia : i = a
    · subst hia; exact ⟨fun _ ↦ hwa, fun h' ↦ absurd (Or.inl rfl) h'⟩
    · simpa [Function.update_of_ne hia, hia] using h i

private lemma rank_eq_rank_update (w : ι → ℕ) (a : ι) :
    rank w = rank (Function.update w a 0) + w a := by
  simp only [rank, Finset.sum_update_of_mem (mem_univ a), zero_add]
  rw [← Finset.sum_erase_add _ _ (mem_univ a), Finset.sdiff_singleton_eq_erase]

private lemma apply_eq_zero_of_mem_box {M : ι → ℕ} {s : Finset ι} {a : ι} (ha : a ∉ s)
    {x : ι → ℕ} (hx : x ∈ box M s) : x a = 0 :=
  ((mem_box.1 hx) a).2 ha

/-- Sums over `box M (insert a s)` as iterated sums over `box M s` and the new coordinate. -/
private lemma sum_box_insert {M : ι → ℕ} {s : Finset ι} {a : ι} (ha : a ∉ s) {β : Type*}
    [AddCommMonoid β] (g : (ι → ℕ) → β) :
    ∑ w ∈ box M (insert a s), g w =
      ∑ z ∈ box M s, ∑ y ∈ range (M a), g (Function.update z a y) := by
  have himage : box M (insert a s) =
      (box M s ×ˢ range (M a)).image fun p ↦ Function.update p.1 a p.2 := by
    ext w
    simp only [mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · intro hw
      rw [mem_box_insert ha] at hw
      exact ⟨_, _, hw, by simp⟩
    · rintro ⟨z, y, ⟨hz, hy⟩, rfl⟩
      rw [mem_box_insert ha]
      have hza := apply_eq_zero_of_mem_box ha hz
      simp only [Function.update_idem, Function.update_self]
      refine ⟨?_, hy⟩
      convert hz
      exact Function.update_eq_self_iff.2 hza.symm
  rw [himage, sum_image, sum_product]
  rintro ⟨z, y⟩ hp ⟨z', y'⟩ hp' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hp'
  have hya : y = y' := by simpa using congrFun h a
  subst hya
  refine Prod.ext (funext fun i ↦ ?_) rfl
  dsimp only
  by_cases hia : i = a
  · subst hia
    rw [apply_eq_zero_of_mem_box ha hp.1, apply_eq_zero_of_mem_box ha hp'.1]
  · simpa [Function.update_of_ne hia] using congrFun h i

/-! ### Symmetric chain decompositions -/

/-- A symmetric chain decomposition of `P` with ranks in `[0, N]`: the point `x` is at position
`π x` of the chain labelled `κ x`, which starts at rank `σ (κ x)` and ends at `N - σ (κ x)`. -/
private structure IsSCD (P : Finset (ι → ℕ)) (N : ℕ) (κ : (ι → ℕ) → ι → ℕ)
    (π : (ι → ℕ) → ℕ) (σ : (ι → ℕ) → ℕ) : Prop where
  rank_eq : ∀ x ∈ P, rank x = σ (κ x) + π x
  rank_add_le : ∀ x ∈ P, rank x + σ (κ x) ≤ N
  le_of_le : ∀ x ∈ P, ∀ y ∈ P, κ x = κ y → π x ≤ π y → x ≤ y
  exists_pos : ∀ x ∈ P, ∀ p, σ (κ x) + p + σ (κ x) ≤ N → ∃ y ∈ P, κ y = κ x ∧ π y = p

omit [DecidableEq ι] in
/-- An antichain meets each chain at most once, and each chain meets the middle rank. -/
private lemma IsSCD.card_le {P : Finset (ι → ℕ)} {N : ℕ} {κ : (ι → ℕ) → ι → ℕ}
    {π : (ι → ℕ) → ℕ} {σ : (ι → ℕ) → ℕ} (h : IsSCD P N κ π σ) {A : Finset (ι → ℕ)}
    (hA : A ⊆ P) (hanti : IsAntichain (· ≤ ·) (A : Set (ι → ℕ))) :
    #A ≤ #{x ∈ P | rank x = N / 2} := by
  classical
  have hinj : Set.InjOn κ A := by
    intro x hx y hy hxy
    rcases le_total (π x) (π y) with hp | hp
    · exact hanti.eq hx hy (h.le_of_le x (hA hx) y (hA hy) hxy hp)
    · exact (hanti.eq hy hx (h.le_of_le y (hA hy) x (hA hx) hxy.symm hp)).symm
  rw [← card_image_of_injOn hinj]
  refine (card_le_card (t := {x ∈ P | rank x = N / 2}.image κ) ?_).trans card_image_le
  intro l hl
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
  have h1 := h.rank_eq x (hA hx)
  have h2 := h.rank_add_le x (hA hx)
  obtain ⟨y, hy, hyx, hpy⟩ := h.exists_pos x (hA hx) (N / 2 - σ (κ x)) (by omega)
  refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, ?_⟩, hyx⟩
  rw [h.rank_eq y hy, hyx, hpy]
  omega

/-- The new chain label: the old label, with the index `j` of the L-shaped piece in coordinate
`a`. -/
private def stepκ (κ : (ι → ℕ) → ι → ℕ) (π : (ι → ℕ) → ℕ) (a : ι) (m : ℕ) (w : ι → ℕ) :
    ι → ℕ :=
  Function.update (κ (Function.update w a 0)) a
    (min (π (Function.update w a 0)) (m - 1 - w a))

/-- The new position: along the vertical, then the horizontal part of the L-shaped chain. -/
private def stepπ (π : (ι → ℕ) → ℕ) (a : ι) (m : ℕ) (w : ι → ℕ) : ℕ :=
  if π (Function.update w a 0) + w a ≤ m - 1 then w a
  else π (Function.update w a 0) + 2 * w a + 1 - m

/-- The new starting rank. -/
private def stepσ (σ : (ι → ℕ) → ℕ) (a : ι) (l : ι → ℕ) : ℕ := σ (Function.update l a 0) + l a

omit [Fintype ι] in
private lemma stepσ_stepκ {κ : (ι → ℕ) → ι → ℕ} {π : (ι → ℕ) → ℕ} {σ : (ι → ℕ) → ℕ} {a : ι}
    {m : ℕ} {w : ι → ℕ} (hκ : κ (Function.update w a 0) a = 0) :
    stepσ σ a (stepκ κ π a m w) =
      σ (κ (Function.update w a 0)) + min (π (Function.update w a 0)) (m - 1 - w a) := by
  simp only [stepσ, stepκ, Function.update_idem, Function.update_self]
  rw [Function.update_eq_self_iff.2 hκ.symm]

omit [Fintype ι] in
private lemma stepκ_eq {κ : (ι → ℕ) → ι → ℕ} {π : (ι → ℕ) → ℕ} {a : ι} {m : ℕ} {w w' : ι → ℕ}
    (hκ : κ (Function.update w a 0) a = 0) (hκ' : κ (Function.update w' a 0) a = 0)
    (h : stepκ κ π a m w = stepκ κ π a m w') :
    κ (Function.update w a 0) = κ (Function.update w' a 0) ∧
      min (π (Function.update w a 0)) (m - 1 - w a) =
        min (π (Function.update w' a 0)) (m - 1 - w' a) := by
  refine ⟨?_, by simpa [stepκ] using congrFun h a⟩
  have := congrArg (Function.update · a 0) h
  simp only [stepκ, Function.update_idem] at this
  have e : Function.update (κ (Function.update w a 0)) a 0 = κ (Function.update w a 0) :=
    Function.update_eq_self_iff.2 hκ.symm
  have e' : Function.update (κ (Function.update w' a 0)) a 0 = κ (Function.update w' a 0) :=
    Function.update_eq_self_iff.2 hκ'.symm
  rwa [e, e'] at this

omit [Fintype ι] in
private lemma update_update_zero {a : ι} {z : ι → ℕ} (hz : z a = 0) (y : ℕ) :
    Function.update (Function.update z a y) a 0 = z := by
  rw [Function.update_idem, Function.update_eq_self_iff.2 hz.symm]

/-- The product of a symmetric chain decomposition with a chain `{0, …, m - 1}` in a new
coordinate `a`, split into L-shaped chains. -/
private lemma IsSCD.step {P P' : Finset (ι → ℕ)} {N m : ℕ} {a : ι} {κ : (ι → ℕ) → ι → ℕ}
    {π : (ι → ℕ) → ℕ} {σ : (ι → ℕ) → ℕ} (h : IsSCD P N κ π σ) (hm : 0 < m)
    (hPa : ∀ x ∈ P, x a = 0) (hκa : ∀ x ∈ P, κ x a = 0)
    (hP' : ∀ w, w ∈ P' ↔ Function.update w a 0 ∈ P ∧ w a < m) :
    IsSCD P' (N + m - 1) (stepκ κ π a m) (stepπ π a m) (stepσ σ a) where
  rank_eq w hw := by
    obtain ⟨hz, hy⟩ := (hP' w).1 hw
    rw [stepσ_stepκ (hκa _ hz), rank_eq_rank_update w a, h.rank_eq _ hz, stepπ]
    split_ifs <;> omega
  rank_add_le w hw := by
    obtain ⟨hz, hy⟩ := (hP' w).1 hw
    have := h.rank_add_le _ hz
    have := h.rank_eq _ hz
    rw [stepσ_stepκ (hκa _ hz), rank_eq_rank_update w a]
    omega
  le_of_le w hw w' hw' hκ hπ := by
    obtain ⟨hz, hy⟩ := (hP' w).1 hw
    obtain ⟨hz', hy'⟩ := (hP' w').1 hw'
    obtain ⟨hκz, hj⟩ := stepκ_eq (hκa _ hz) (hκa _ hz') hκ
    have hxy : π (Function.update w a 0) ≤ π (Function.update w' a 0) ∧ w a ≤ w' a := by
      simp only [stepπ] at hπ
      split_ifs at hπ <;> omega
    have hzz := h.le_of_le _ hz _ hz' hκz hxy.1
    intro i
    by_cases hia : i = a
    · subst hia; exact hxy.2
    · simpa [Function.update_of_ne hia] using hzz i
  exists_pos w hw p hp := by
    obtain ⟨hz, hy⟩ := (hP' w).1 hw
    rw [stepσ_stepκ (hκa _ hz)] at hp
    have h1 := h.rank_eq _ hz
    have h2 := h.rank_add_le _ hz
    obtain ⟨j, hj⟩ : ∃ j, j = min (π (Function.update w a 0)) (m - 1 - w a) := ⟨_, rfl⟩
    rw [← hj] at hp
    obtain ⟨z'', hz'', hκ'', hπ''⟩ := h.exists_pos _ hz
      (if p ≤ m - 1 - j then j else p + 2 * j + 1 - m) (by split_ifs <;> omega)
    have e := update_update_zero (hPa _ hz'') (if p ≤ m - 1 - j then p else m - 1 - j)
    refine ⟨Function.update z'' a (if p ≤ m - 1 - j then p else m - 1 - j),
      (hP' _).2 ⟨by rwa [e], ?_⟩, ?_, ?_⟩
    · simp only [Function.update_self]
      split_ifs <;> omega
    · simp only [stepκ, e, hκ'', hπ'', Function.update_self]
      congr 1
      split_ifs <;> omega
    · simp only [stepπ, e, hπ'', Function.update_self]
      split_ifs <;> omega

/-- The box `box M s` has a symmetric chain decomposition with labels vanishing outside `s`. -/
private lemma exists_isSCD {M : ι → ℕ} (hM : ∀ i, 0 < M i) (s : Finset ι) :
    ∃ κ π σ, IsSCD (box M s) (∑ i ∈ s, (M i - 1)) κ π σ ∧
      ∀ x ∈ box M s, ∀ i ∉ s, κ x i = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ x ∈ box M ∅, x = 0 := fun x hx ↦
      funext fun i ↦ ((mem_box.1 hx) i).2 (notMem_empty i)
    refine ⟨id, fun _ ↦ 0, fun _ ↦ 0, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx y hy _ _ ↦ ?_,
      fun x hx p hp ↦ ⟨x, hx, rfl, by simp at hp; omega⟩⟩, fun x hx i _ ↦ by simp [h0 x hx]⟩
    · simp [h0 x hx, rank]
    · simp [h0 x hx, rank]
    · rw [h0 x hx, h0 y hy]
  | insert a s ha ih =>
    obtain ⟨κ, π, σ, h, hκ⟩ := ih
    refine ⟨stepκ κ π a (M a), stepπ π a (M a), stepσ σ a, ?_, fun w hw i hi ↦ ?_⟩
    · rw [sum_insert ha, show M a - 1 + ∑ i ∈ s, (M i - 1) = ∑ i ∈ s, (M i - 1) + M a - 1 by
        have := hM a; omega]
      exact h.step (hM a) (fun x hx ↦ apply_eq_zero_of_mem_box ha hx)
        (fun x hx ↦ hκ x hx a ha) (fun w ↦ mem_box_insert ha)
    · rw [mem_insert, not_or] at hi
      have hz := ((mem_box_insert ha).1 hw).1
      simp [stepκ, Function.update_of_ne hi.1, hκ _ hz i hi.2]

/-- **de Bruijn–Tengbergen–Kruyswijk**: an antichain of the box is at most as large as its middle
rank. -/
private lemma card_le_card_middle {M : ι → ℕ} (hM : ∀ i, 0 < M i) {A : Finset (ι → ℕ)}
    (hA : A ⊆ box M univ) (hanti : IsAntichain (· ≤ ·) (A : Set (ι → ℕ))) :
    #A ≤ #{x ∈ box M univ | rank x = (∑ i, (M i - 1)) / 2} := by
  obtain ⟨κ, π, σ, h, -⟩ := exists_isSCD hM univ
  exact h.card_le hA hanti

/-! ### Log-concavity of the rank counts -/

/-- The number of points of `box M s` of rank `k`. -/
private noncomputable def layer (M : ι → ℕ) (s : Finset ι) (k : ℤ) : ℝ :=
  ∑ x ∈ box M s, if (rank x : ℤ) = k then 1 else 0

private lemma layer_nonneg (M : ι → ℕ) (s : Finset ι) (k : ℤ) : 0 ≤ layer M s k :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma rank_update_of_mem_box {M : ι → ℕ} {s : Finset ι} {a : ι} (ha : a ∉ s)
    {z : ι → ℕ} (hz : z ∈ box M s) (y : ℕ) : rank (Function.update z a y) = rank z + y := by
  rw [rank_eq_rank_update _ a, update_update_zero (apply_eq_zero_of_mem_box ha hz),
    Function.update_self]

private lemma layer_insert {M : ι → ℕ} {s : Finset ι} {a : ι} (ha : a ∉ s) (k : ℤ) :
    layer M (insert a s) k = ∑ y ∈ range (M a), layer M s (k - y) := by
  simp only [layer]
  rw [sum_box_insert ha, sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z hz ↦ ?_
  rw [rank_update_of_mem_box ha hz, Nat.cast_add]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `f` is totally positive of order two: `f a f d ≤ f b f c` whenever `a ≤ b, c` and
`b + c = a + d`. -/
private def TP2 (f : ℤ → ℝ) : Prop :=
  ∀ a b c d : ℤ, a ≤ b → a ≤ c → b + c = a + d → f a * f d ≤ f b * f c

/-- The `2 × 2` Cauchy–Binet inequality for totally positive kernels. -/
private lemma binet (Y : Finset ℕ) (u₁ u₂ v₁ v₂ : ℕ → ℝ)
    (hu : ∀ y y', y ≤ y' → u₁ y' * u₂ y ≤ u₁ y * u₂ y')
    (hv : ∀ y y', y ≤ y' → v₁ y' * v₂ y ≤ v₁ y * v₂ y') :
    (∑ y ∈ Y, u₁ y * v₂ y) * (∑ y ∈ Y, u₂ y * v₁ y) ≤
      (∑ y ∈ Y, u₁ y * v₁ y) * (∑ y ∈ Y, u₂ y * v₂ y) := by
  let T : ℕ → ℕ → ℝ := fun y y' ↦
    u₁ y * v₁ y * (u₂ y' * v₂ y') - u₁ y * v₂ y * (u₂ y' * v₁ y')
  have hT : ∀ y y', 0 ≤ T y y' + T y' y := by
    intro y y'
    have e : T y y' + T y' y =
        (u₁ y * u₂ y' - u₁ y' * u₂ y) * (v₁ y * v₂ y' - v₁ y' * v₂ y) := by
      simp only [T]; ring
    rw [e]
    rcases le_total y y' with h | h
    · exact mul_nonneg (by linarith [hu y y' h]) (by linarith [hv y y' h])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hu y' y h]) (by linarith [hv y' y h])
  have h2 : 0 ≤ ∑ y ∈ Y, ∑ y' ∈ Y, T y y' := by
    have := sum_nonneg fun y (_ : y ∈ Y) ↦ sum_nonneg fun y' (_ : y' ∈ Y) ↦ hT y y'
    simp only [sum_add_distrib] at this
    rw [sum_comm (f := fun y y' ↦ T y' y)] at this
    linarith
  have h3 : ∑ y ∈ Y, ∑ y' ∈ Y, T y y' = (∑ y ∈ Y, u₁ y * v₁ y) * (∑ y ∈ Y, u₂ y * v₂ y) -
      (∑ y ∈ Y, u₁ y * v₂ y) * (∑ y ∈ Y, u₂ y * v₁ y) := by
    simp only [T, sum_sub_distrib, sum_mul_sum]
  linarith

private lemma sum_range_mul_ite_lt (f : ℕ → ℝ) (δ m : ℕ) :
    ∑ y ∈ range m, f y = ∑ y ∈ range (δ + m), f y * (if y < m then 1 else 0) := by
  rw [add_comm δ m, sum_range_add, sum_eq_zero (s := range δ) (fun x _ ↦ by simp), add_zero]
  exact sum_congr rfl fun y hy ↦ by simp [mem_range.1 hy]

private lemma sum_range_mul_ite_le (f : ℕ → ℝ) (δ m : ℕ) :
    ∑ y ∈ range m, f (δ + y) = ∑ y ∈ range (δ + m), f y * (if δ ≤ y then 1 else 0) := by
  rw [sum_range_add, sum_eq_zero (s := range δ) (fun x hx ↦ by simp [mem_range.1 hx]),
    zero_add]
  exact sum_congr rfl fun y _ ↦ by simp

/-- Convolution with the indicator of `{0, …, m - 1}` preserves total positivity. -/
private lemma tp2_conv {f : ℤ → ℝ} (hf : TP2 f) (m : ℕ) :
    TP2 fun k ↦ ∑ y ∈ range m, f (k - y) := by
  intro a b c d hab hac hbcd
  obtain ⟨δ, rfl⟩ : ∃ δ : ℕ, b = a + δ := ⟨(b - a).toNat, by omega⟩
  obtain rfl : d = c + δ := by omega
  have e : ∀ k : ℤ, ∑ y ∈ range m, f (k - y) = ∑ y ∈ range m, f (k + δ - ↑(δ + y)) :=
    fun k ↦ sum_congr rfl fun y _ ↦ by push_cast; ring_nf
  simp only
  rw [e a, e c, sum_range_mul_ite_le (fun y ↦ f (a + δ - y)),
    sum_range_mul_ite_le (fun y ↦ f (c + δ - y)), sum_range_mul_ite_lt (fun y ↦ f (a + δ - y)) δ,
    sum_range_mul_ite_lt (fun y ↦ f (c + δ - y)) δ]
  refine binet _ (fun y ↦ f (a + δ - y)) (fun y ↦ f (c + δ - y)) _ _ (fun y y' h ↦ ?_)
    (fun y y' h ↦ ?_)
  · exact hf _ _ _ _ (by omega) (by omega) (by ring)
  · split_ifs <;> first | (exfalso; omega) | norm_num

private lemma box_empty (M : ι → ℕ) : box M ∅ = {0} := by
  ext x
  simp [mem_box, funext_iff]

private lemma tp2_layer (M : ι → ℕ) (s : Finset ι) : TP2 (layer M s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro a b c d hab hac h
    simp only [layer, box_empty, sum_singleton, rank, Pi.zero_apply, sum_const_zero,
      Nat.cast_zero]
    split_ifs <;> first | (exfalso; omega) | norm_num
  | insert a s ha ih =>
    rw [show layer M (insert a s) = fun k ↦ ∑ y ∈ range (M a), layer M s (k - y) from
      funext (layer_insert ha)]
    exact tp2_conv ih _

/-! ### The peak bound -/

private lemma sum_mul_sum_Ico (R : ℕ) (w a : ℕ → ℝ) :
    ∑ s ∈ range R, w s * ∑ r ∈ Ico s R, a r =
      ∑ r ∈ range R, a r * ∑ s ∈ range (r + 1), w s := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := range R) (s' := fun r ↦ range (r + 1))]
  · exact sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ mul_comm _ _
  · intro s r
    simp only [mem_range, mem_Ico]
    omega

private lemma mul_sum_Ico_le {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s)
    (h : ∀ s j, a 0 * a (s + j) ≤ a s * a j) (R s : ℕ) :
    a 0 * ∑ r ∈ Ico s R, a r ≤ a s * ∑ r ∈ range R, a r := by
  rw [sum_Ico_eq_sum_range, mul_sum]
  calc ∑ j ∈ range (R - s), a 0 * a (s + j) ≤ ∑ j ∈ range (R - s), a s * a j :=
        sum_le_sum fun j _ ↦ h s j
    _ = a s * ∑ j ∈ range (R - s), a j := (mul_sum ..).symm
    _ ≤ a s * ∑ r ∈ range R, a r :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (range_subset_range.2 (by omega)) fun _ _ _ ↦ ha _) (ha s)

private lemma sum_range_succ_two_mul_add_one (r : ℕ) :
    ∑ s ∈ range (r + 1), (2 * (s : ℝ) + 1) = ((r : ℝ) + 1) ^ 2 := by
  induction r with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **One-sided peak bound**: if `a₀ a_{s+j} ≤ a_s a_j`, then
`a₀² ∑_{r < R} r² a_r ≤ 2 (∑_{r < R} a_r)³`. -/
private lemma sq_mul_sum_sq_mul_le {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s)
    (h : ∀ s j, a 0 * a (s + j) ≤ a s * a j) (R : ℕ) :
    a 0 ^ 2 * ∑ r ∈ range R, (r : ℝ) ^ 2 * a r ≤ 2 * (∑ r ∈ range R, a r) ^ 3 := by
  set T := ∑ r ∈ range R, a r
  have hT : 0 ≤ T := sum_nonneg fun r _ ↦ ha r
  have ha0 := ha 0
  set S₁ := ∑ r ∈ range R, a r * ((r : ℝ) + 1)
  set S₃ := ∑ s ∈ range R, (2 * (s : ℝ) + 1) * a s
  have e₁ : a 0 * S₁ ≤ T ^ 2 := by
    have : S₁ = ∑ s ∈ range R, 1 * ∑ r ∈ Ico s R, a r := by
      rw [sum_mul_sum_Ico]; simp [S₁]
    rw [this, mul_sum, sq, sum_mul]
    exact sum_le_sum fun s _ ↦ by rw [one_mul]; exact mul_sum_Ico_le ha h R s
  have e₂ : a 0 * ∑ r ∈ range R, a r * ((r : ℝ) + 1) ^ 2 ≤ T * S₃ := by
    have : ∑ r ∈ range R, a r * ((r : ℝ) + 1) ^ 2 =
        ∑ s ∈ range R, (2 * (s : ℝ) + 1) * ∑ r ∈ Ico s R, a r := by
      rw [sum_mul_sum_Ico]; simp [sum_range_succ_two_mul_add_one]
    rw [this, mul_sum, mul_sum]
    refine sum_le_sum fun s _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (mul_sum_Ico_le ha h R s)
      (by positivity : (0 : ℝ) ≤ 2 * s + 1)
    linarith
  have e₃ : S₃ ≤ 2 * S₁ := by
    rw [mul_sum]
    exact sum_le_sum fun s _ ↦ by nlinarith [ha s]
  have e₄ : ∑ r ∈ range R, (r : ℝ) ^ 2 * a r ≤ ∑ r ∈ range R, a r * ((r : ℝ) + 1) ^ 2 :=
    sum_le_sum fun r _ ↦ by
      nlinarith [mul_nonneg (ha r) (by positivity : (0 : ℝ) ≤ 2 * r + 1)]
  calc a 0 ^ 2 * ∑ r ∈ range R, (r : ℝ) ^ 2 * a r
      ≤ a 0 * (a 0 * ∑ r ∈ range R, a r * ((r : ℝ) + 1) ^ 2) := by
        rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left e₄ (sq_nonneg _)
    _ ≤ a 0 * (T * (2 * S₁)) :=
        mul_le_mul_of_nonneg_left (e₂.trans (mul_le_mul_of_nonneg_left e₃ hT)) ha0
    _ = 2 * T * (a 0 * S₁) := by ring
    _ ≤ 2 * T * T ^ 2 := mul_le_mul_of_nonneg_left e₁ (by positivity)
    _ = 2 * T ^ 3 := by ring

omit [DecidableEq ι] in
private lemma sum_ite_le_one (B : Finset (ι → ℕ)) (R : ℕ) (g : ℕ → ℤ) (hg : g.Injective) :
    ∑ s ∈ range R, (∑ x ∈ B, if (rank x : ℤ) = g s then (1 : ℝ) else 0) ≤ #B := by
  rw [sum_comm]
  calc ∑ x ∈ B, ∑ s ∈ range R, (if (rank x : ℤ) = g s then (1 : ℝ) else 0)
      ≤ ∑ x ∈ B, (1 : ℝ) := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [sum_boole]
        exact_mod_cast card_le_one.2 fun s hs s' hs' ↦ hg <| by
          simp only [mem_filter] at hs hs'; rw [← hs.2, ← hs'.2]
    _ = #B := by simp

omit [DecidableEq ι] in
private lemma sq_le_sum_ite (B : Finset (ι → ℕ)) (b R : ℕ)
    (hR : ∀ x ∈ B, rank x < b + R ∧ b < rank x + R) {x : ι → ℕ} (hx : x ∈ B) :
    ((rank x : ℝ) - b) ^ 2 ≤
      ∑ s ∈ range R, (s : ℝ) ^ 2 * (if (rank x : ℤ) = b + s then 1 else 0) +
        ∑ s ∈ range R, (s : ℝ) ^ 2 * (if (rank x : ℤ) = b - s then 1 else 0) := by
  obtain ⟨h₁, h₂⟩ := hR x hx
  have hnn : ∀ (p : ℕ → Prop) [DecidablePred p],
      0 ≤ ∑ s ∈ range R, (s : ℝ) ^ 2 * (if p s then 1 else 0) :=
    fun p _ ↦ sum_nonneg fun s _ ↦ by positivity
  rcases le_total b (rank x) with h | h
  · have := single_le_sum (f := fun s : ℕ ↦ (s : ℝ) ^ 2 *
      (if (rank x : ℤ) = b + s then 1 else 0)) (fun s _ ↦ by positivity)
      (mem_range.2 (by omega : rank x - b < R))
    rw [ite_eq_left (by omega), mul_one, Nat.cast_sub h] at this
    linarith [hnn fun s ↦ (rank x : ℤ) = b - s]
  · have := single_le_sum (f := fun s : ℕ ↦ (s : ℝ) ^ 2 *
      (if (rank x : ℤ) = b - s then 1 else 0)) (fun s _ ↦ by positivity)
      (mem_range.2 (by omega : b - rank x < R))
    rw [ite_eq_left (by omega), mul_one, Nat.cast_sub h] at this
    nlinarith [hnn fun s ↦ (rank x : ℤ) = b + s]

/-- **Peak bound**: `f(b)² ∑_x (|x| - b)² ≤ 4 |B|³` for the rank counts `f` of the box `B`. -/
private lemma layer_sq_mul_sum_sq_le (M : ι → ℕ) (b R : ℕ)
    (hR : ∀ x ∈ box M univ, rank x < b + R ∧ b < rank x + R) :
    layer M univ b ^ 2 * ∑ x ∈ box M univ, ((rank x : ℝ) - b) ^ 2 ≤
      4 * (#(box M univ) : ℝ) ^ 3 := by
  have hf := tp2_layer M univ
  have hf0 := layer_nonneg M univ
  have hp := sq_mul_sum_sq_mul_le (a := fun s ↦ layer M univ (b + s)) (fun s ↦ hf0 _)
    (fun s j ↦ hf _ _ _ _ (by omega) (by omega) (by push_cast; ring)) R
  have hm := sq_mul_sum_sq_mul_le (a := fun s ↦ layer M univ (b - s)) (fun s ↦ hf0 _)
    (fun s j ↦ by
      have := hf (b - s - j) (b - s) (b - j) b (by omega) (by omega) (by ring)
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add]
      rw [show (b : ℤ) - (s + j) = b - s - j by ring]
      linarith) R
  simp only [Nat.cast_zero, add_zero, sub_zero] at hp hm
  have hTp : ∑ s ∈ range R, layer M univ (b + s) ≤ #(box M univ) :=
    sum_ite_le_one _ R (fun s ↦ b + s) fun s s' h ↦ by simpa using h
  have hTm : ∑ s ∈ range R, layer M univ (b - s) ≤ #(box M univ) :=
    sum_ite_le_one _ R (fun s ↦ b - s) fun s s' h ↦ by simpa using h
  have hsq : ∑ x ∈ box M univ, ((rank x : ℝ) - b) ^ 2 ≤
      ∑ s ∈ range R, (s : ℝ) ^ 2 * layer M univ (b + s) +
        ∑ s ∈ range R, (s : ℝ) ^ 2 * layer M univ (b - s) := by
    simp only [layer, mul_sum]
    rw [sum_comm, sum_comm (s := range R), ← sum_add_distrib]
    exact sum_le_sum fun x hx ↦ sq_le_sum_ite _ b R hR hx
  have hcube : ∀ T : ℝ, 0 ≤ T → T ≤ #(box M univ) → T ^ 3 ≤ (#(box M univ) : ℝ) ^ 3 :=
    fun T h0 h1 ↦ pow_le_pow_left₀ h0 h1 3
  calc layer M univ b ^ 2 * ∑ x ∈ box M univ, ((rank x : ℝ) - b) ^ 2
      ≤ layer M univ b ^ 2 * (∑ s ∈ range R, (s : ℝ) ^ 2 * layer M univ (b + s) +
          ∑ s ∈ range R, (s : ℝ) ^ 2 * layer M univ (b - s)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ ≤ 2 * (∑ s ∈ range R, layer M univ (b + s)) ^ 3 +
          2 * (∑ s ∈ range R, layer M univ (b - s)) ^ 3 := by
        rw [mul_add]; exact add_le_add hp hm
    _ ≤ 4 * (#(box M univ) : ℝ) ^ 3 := by
        linarith [hcube _ (sum_nonneg fun s _ ↦ hf0 _) hTp,
          hcube _ (sum_nonneg fun s _ ↦ hf0 _) hTm]

/-! ### The variance of the rank -/

private lemma sum_range_add_sq (u : ℝ) (m : ℕ) :
    ∑ y ∈ range m, (u + y) ^ 2 = m * (u + (m - 1) / 2) ^ 2 + m * ((m : ℝ) ^ 2 - 1) / 12 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The rank of a uniform point of `box M s` has variance `∑_{i ∈ s} (M i ^ 2 - 1) / 12`. -/
private lemma card_mul_le_sum_sq (M : ι → ℕ) (s : Finset ι) (c : ℝ) :
    (#(box M s) : ℝ) * ∑ i ∈ s, ((M i : ℝ) ^ 2 - 1) / 12 ≤
      ∑ x ∈ box M s, ((rank x : ℝ) - c) ^ 2 := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simp only [sum_empty, mul_zero]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  | insert a s ha ih =>
    have hcard : (#(box M (insert a s)) : ℝ) = M a * #(box M s) := by
      rw [card_eq_sum_ones, card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum, sum_box_insert ha]
      simp [mul_comm]
    have hsum : ∑ w ∈ box M (insert a s), ((rank w : ℝ) - c) ^ 2 =
        ∑ z ∈ box M s, (M a * ((rank z : ℝ) - (c - (M a - 1) / 2)) ^ 2 +
          M a * ((M a : ℝ) ^ 2 - 1) / 12) := by
      rw [sum_box_insert ha]
      refine sum_congr rfl fun z hz ↦ ?_
      have e := sum_range_add_sq ((rank z : ℝ) - c) (M a)
      rw [show (rank z : ℝ) - (c - (M a - 1) / 2) = rank z - c + (M a - 1) / 2 by ring, ← e]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [rank_update_of_mem_box ha hz]
      push_cast; ring
    have := mul_le_mul_of_nonneg_left (ih (c - (M a - 1) / 2))
      (Nat.cast_nonneg (M a) : (0 : ℝ) ≤ M a)
    rw [hsum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_insert ha, hcard]
    nlinarith

/-! ### Proof of the bound -/

/-- **Antichains in a product of chains**: an antichain `A` of the box `∏ i, {0, …, M i - 1}`
satisfies `|A|² ∑ i, (M i ^ 2 - 1) / 12 ≤ 4 |box|²`. -/
theorem card_sq_mul_le_of_isAntichain {M : ι → ℕ} (hM : ∀ i, 0 < M i) {A : Finset (ι → ℕ)}
    (hA : A ⊆ box M univ) (hanti : IsAntichain (· ≤ ·) (A : Set (ι → ℕ))) :
    (#A : ℝ) ^ 2 * ∑ i, ((M i : ℝ) ^ 2 - 1) / 12 ≤ 4 * (#(box M univ) : ℝ) ^ 2 := by
  set N := ∑ i, (M i - 1)
  have hS : 0 < (#(box M univ) : ℝ) := by
    rw [card_box_univ]; exact_mod_cast prod_pos fun i _ ↦ hM i
  have hA' : (#A : ℝ) ≤ layer M univ (N / 2 : ℕ) := by
    have h := card_le_card_middle hM hA hanti
    rw [layer, sum_boole]
    exact_mod_cast h
  have hrank : ∀ x ∈ box M univ, rank x ≤ N := fun x hx ↦
    sum_le_sum fun i _ ↦ by have := mem_box_univ.1 hx i; omega
  have hpeak := layer_sq_mul_sum_sq_le M (N / 2) (N + 1) fun x hx ↦ by
    have := hrank x hx; omega
  have hvar := card_mul_le_sum_sq M univ ((N / 2 : ℕ) : ℝ)
  have hV : 0 ≤ ∑ i, ((M i : ℝ) ^ 2 - 1) / 12 := sum_nonneg fun i _ ↦ by
    have : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
    nlinarith
  have hf0 := layer_nonneg M univ (N / 2 : ℕ)
  have key : layer M univ (N / 2 : ℕ) ^ 2 * ∑ i, ((M i : ℝ) ^ 2 - 1) / 12 ≤
      4 * (#(box M univ) : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hS
    calc (#(box M univ) : ℝ) * (layer M univ (N / 2 : ℕ) ^ 2 * ∑ i, ((M i : ℝ) ^ 2 - 1) / 12)
        = layer M univ (N / 2 : ℕ) ^ 2 *
            ((#(box M univ) : ℝ) * ∑ i, ((M i : ℝ) ^ 2 - 1) / 12) := by ring
      _ ≤ layer M univ (N / 2 : ℕ) ^ 2 *
            ∑ x ∈ box M univ, ((rank x : ℝ) - ((N / 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
      _ ≤ 4 * (#(box M univ) : ℝ) ^ 3 := by exact_mod_cast hpeak
      _ = (#(box M univ) : ℝ) * (4 * (#(box M univ) : ℝ) ^ 2) := by ring
  calc (#A : ℝ) ^ 2 * ∑ i, ((M i : ℝ) ^ 2 - 1) / 12
      ≤ layer M univ (N / 2 : ℕ) ^ 2 * ∑ i, ((M i : ℝ) ^ 2 - 1) / 12 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA' 2) hV
    _ ≤ 4 * (#(box M univ) : ℝ) ^ 2 := key

end ProbabilityTheory.DensityOfSums
