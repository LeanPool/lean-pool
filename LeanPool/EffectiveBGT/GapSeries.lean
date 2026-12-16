/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapContraction

/-! A tower of finite-index and abelian extensions with short generators. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T U B : Finset G}
variable {u L : ℕ}


/-- Only abelian extensions are charged. The ambient ball B is fixed
throughout, including at the bottom of the series. -/
inductive Series (B : Finset G) : ℕ → Subgroup G → Prop
  | start {H : Subgroup G} (fin : Finite H) : Series B 0 H
  | extend {n : ℕ} {H K : Subgroup G} (prev : Series B n H) (sub : H ≤ K)
      (fi : Covers H K) : Series B n K
  | abelian {n : ℕ} {X Y : Finset G} (prev : Series B n (gen Y))
      (xs : X ⊆ B) (ys : Y ⊆ B) (eq : gen Y = ⁅gen X, gen X⁆) : Series B (n + 1) (gen X)

theorem local_vol (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ Walks.walkVolumeExponent)).card ≤ L ^ u) (sub : T ⊆ S ^ L) {n : ℕ} (le : n ≤
        L) :
    (T ^ n).card < 2 ^ (cutoff u) := by
  have cap : L * n ≤ L ^ Walks.walkVolumeExponent := by
    exact (Nat.mul_le_mul_left _ le).trans
      ((sq L).symm.le.trans (Nat.pow_le_pow_right h.lp (by decide)))
  exact (card_le_card (flatten_le s.unit sub cap)).trans_lt (vol.trans_lt h.vol_cut)

theorem series_tower (h : Scale u L) (s : Alphabet S) (a : Alphabet T)
    (sub : T ⊆ S ^ (initial u)) (vol : (S ^ (L ^ Walks.walkVolumeExponent)).card ≤ L ^ u)
    (room : S ^ (cost u) ⊆ B) {i : ℕ} (hi : i ≤ u + 1) {n : ℕ}
    (prev : Series B n (gen (tower T u i))) :
    Series B (n + i) (gen T) := by
  induction i generalizing n with
  | zero => exact prev
  | succ i ih =>
    have inc := tower_local h s a sub (show i ≤ u + 1 by omega)
    have bd := local_vol h s vol (inc.trans (pow_subset_pow_right s.unit h.cost_le)) h.stage_le
    have eq : gen (tower T u (i + 1)) = ⁅gen (tower T u i), gen (tower T u i)⁆ :=
      brackets_complete (tower_alpha a _ _) bd
    have step := Series.abelian prev (inc.trans room) ((tower_local h s a sub hi).trans room) eq
    rw [show n + (i + 1) = n + 1 + i by omega]
    exact ih (by omega) step

/-- A digit can be prefixed to all the subsequent words without any collisions. -/
def Digit (S T : Finset G) (L : ℕ) : Prop :=
  ∃ f : Fin L → G, (∀ i, f i ∈ S ^ (L ^ 24)) ∧
    ∀ i j x, x ∈ T ^ (L ^ 28) → ∀ y ∈ T ^ (L ^ 28), f i * x = f j * y → i = j

theorem descend (h : Scale u L) (s : Alphabet S)
    (inf : Infinite (gen S)) (vol : (S ^ (L ^ Walks.walkVolumeExponent)).card ≤ L ^ u)
    (room : S ^ (cost u) ⊆ B) :
    ∃ U ⊆ S ^ (cost u), Alphabet U ∧ Digit S U L ∧
      ∀ n : ℕ, Series B n (gen U) → Series B (n + (u + 1)) (gen S) := by
  have localS : S ⊆ S ^ L := fun _ hx => in_power s.unit hx h.lp
  obtain ⟨R, rs, r, eq, sz⟩ := small_generators s (local_vol h s vol localS h.cutoff_le)
  have ir : Infinite (gen R) := eq.symm ▸ inf
  obtain ⟨d⟩ := detector_exists (by have := h.up; positivity) h.exp h.big h.ul r.unit r.inv ir
    (sz.trans h.trim_le) ((card_le_card (pow_subset_pow_left rs)).trans vol)
  obtain ⟨T, ts, a, fi, near⟩ := rotation_subgroup r d h.palette
  let U := tower T u (u + 1)
  have us : U ⊆ R ^ (cost u) := tower_local h r a ts le_rfl
  have small := tower_quiet h r a ts d near
  refine ⟨U, us.trans (pow_subset_pow_left rs), tower_alpha a _ _,?_,?_⟩
  · obtain ⟨f, hf, sep⟩ := d.sep
    exact ⟨f, fun i => pow_subset_pow_left rs (hf i),
      sep U (us.trans (pow_subset_pow_right r.unit h.cost_le)) small⟩
  intro n prev
  have base := series_tower h r a ts ((card_le_card (pow_subset_pow_left rs)).trans vol)
    ((pow_subset_pow_left rs).trans room) (le_refl (u + 1)) prev
  rw [← eq]
  exact base.extend (gen_power ts) fi

end BGT.Gap
