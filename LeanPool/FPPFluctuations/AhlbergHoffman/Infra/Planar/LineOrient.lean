/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.LineFar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Orientation of lines going right at both ends, and the end order

For a simple line `ℓ` both of whose ends go to `s = +∞`, with its backward end below its forward
end in end order:

* `leftValue_eq_zero_of_eventuallyBelow`: the left side is the exterior (winding number `0`), the
  right side the region between the two ends (winding number `-1`);
* `exists_isLeftOf_of_slopeCone`: if both ends lie eventually in one cone of the right
  half-plane, every remote point outside that cone is on the left;
* `eventually_isRightOf_iff`: a rightward walk eventually off the line is eventually on its right
  exactly when it lies between the two ends in end order.

The proofs compare `ℓ` with the line `straighten ℓ M μa μc` which follows `ℓ` between the first
hits of a distant column `s = M` by its two ends and continues from there along horizontal rays.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

variable {ℓ : ℤ → ℤ × ℤ}

theorem not_eq_or_sbtw_sub_one (α γ : Fin 4) (hne : α ≠ γ) : ¬ (γ - 1 = γ ∨ sbtw γ (γ - 1) α) := by
  revert α γ; simp only [Fin.sbtw_iff]; decide

/-- The squares to the right of a simple line have winding number `leftValue ℓ - 1`. -/
theorem lineWinding_rightFace (hℓ : IsLine squareLattice ℓ) (hc : ColumnFinite ℓ) (n : ℤ) :
    lineWinding ℓ (rightFace (ℓ n) (ℓ (n + 1))) = leftValue ℓ - 1 := by
  have hne : dirIndex (ℓ (n - 1) - ℓ n) ≠ dirIndex (ℓ (n + 1) - ℓ n) := by
    intro h
    have := hℓ.injective (eq_of_dirIndex_sub_eq (adj_pred_of_adj hℓ.adj n) (hℓ.adj n) h)
    omega
  rw [rightFace, (isWindingPair_line hℓ.adj hc).face_eq_of_turn hne (lineNet_unitVec hℓ n),
    ite_eq_right (not_eq_or_sbtw_sub_one _ _ hne), ← leftFace, lineWinding_leftFace hℓ hc]

/-! ### The straightened line -/

/-- In along the horizontal ray at the height of `ℓ (-μa)` from `+∞` to the column `s = M`, then
along `ℓ` from `ℓ (-μa)` to `ℓ μc`, then out along the horizontal ray at the height of `ℓ μc`. -/
def straighten (ℓ : ℤ → ℤ × ℤ) (M : ℤ) (μa μc : ℕ) : ℤ → ℤ × ℤ := fun n =>
  if n ≤ -(μa : ℤ) then (M - μa - n, (ℓ (-(μa : ℤ))).2)
  else if n ≤ μc then ℓ n
  else (M + n - μc, (ℓ μc).2)

section Straighten

variable {M : ℤ} {μa μc : ℕ}

theorem straighten_low {n : ℤ} (hn : n ≤ -(μa : ℤ)) :
    straighten ℓ M μa μc n = (M - μa - n, (ℓ (-(μa : ℤ))).2) := by
  simp [straighten, hn]

theorem straighten_mid (ha : (ℓ (-(μa : ℤ))).1 = M) {n : ℤ} (h1 : -(μa : ℤ) ≤ n)
    (h2 : n ≤ μc) : straighten ℓ M μa μc n = ℓ n := by
  unfold straighten
  split_ifs with h
  · have : n = -(μa : ℤ) := le_antisymm h h1
    subst this
    ext
    · simp [ha]
    · rfl
  · rfl

theorem straighten_high (hc : (ℓ μc).1 = M) {n : ℤ} (hn : (μc : ℤ) ≤ n) (hμ : 1 ≤ μa) :
    straighten ℓ M μa μc n = (M + n - μc, (ℓ μc).2) := by
  unfold straighten
  split_ifs with h h'
  · omega
  · have : n = μc := le_antisymm h' hn
    subst this
    ext
    · simp [hc]
    · rfl
  · rfl

variable (hℓ : IsLine squareLattice ℓ) (ha : (ℓ (-(μa : ℤ))).1 = M) (hc : (ℓ μc).1 = M)
  (hmid : ∀ n, -(μa : ℤ) < n → n < μc → (ℓ n).1 < M) (hμa : 1 ≤ μa) (hμc : 1 ≤ μc)

include hℓ ha hc hmid hμa hμc

omit hmid hμc in
theorem straighten_adj (n : ℤ) :
    squareLattice.Adj (straighten ℓ M μa μc n) (straighten ℓ M μa μc (n + 1)) := by
  rcases lt_or_ge n (-(μa : ℤ)) with h | h
  · rw [straighten_low h.le, straighten_low (n := n + 1) (by omega), squareLattice_adj_iff]
    right; right; left; exact ⟨by simp only; ring, rfl⟩
  · rcases lt_or_ge n μc with h' | h'
    · rw [straighten_mid ha h h'.le, straighten_mid ha (n := n + 1) (by omega) (by omega)]
      exact hℓ.adj n
    · rw [straighten_high hc h' hμa, straighten_high hc (n := n + 1) (by omega) hμa,
        squareLattice_adj_iff]
      left; exact ⟨by simp only; ring, rfl⟩

omit hμc in
theorem straighten_injective (hαγ : (ℓ (-(μa : ℤ))).2 ≠ (ℓ μc).2) :
    Function.Injective (straighten ℓ M μa μc) := by
  -- the value in each region
  have reg : ∀ n, (n < -(μa : ℤ) ∧ straighten ℓ M μa μc n = (M - μa - n, (ℓ (-(μa : ℤ))).2)) ∨
      (-(μa : ℤ) ≤ n ∧ n ≤ μc ∧ straighten ℓ M μa μc n = ℓ n) ∨
      ((μc : ℤ) < n ∧ straighten ℓ M μa μc n = (M + n - μc, (ℓ μc).2)) := by
    intro n
    rcases lt_or_ge n (-(μa : ℤ)) with h | h
    · exact Or.inl ⟨h, straighten_low h.le⟩
    · rcases le_or_gt n μc with h' | h'
      · exact Or.inr (Or.inl ⟨h, h', straighten_mid ha h h'⟩)
      · exact Or.inr (Or.inr ⟨h', straighten_high hc h'.le hμa⟩)
  have mids : ∀ n, -(μa : ℤ) ≤ n → n ≤ μc → (ℓ n).1 ≤ M := fun n h1 h2 => by
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [ha]
    · rcases eq_or_lt_of_le h2 with rfl | h2
      · rw [hc]
      · exact (hmid n h1 h2).le
  have midsM : ∀ n, -(μa : ℤ) ≤ n → n ≤ μc → (ℓ n).1 = M →
      ℓ n = ℓ (-(μa : ℤ)) ∨ ℓ n = ℓ μc := fun n h1 h2 h3 => by
    rcases eq_or_lt_of_le h1 with rfl | h1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le h2 with rfl | h2
      · exact Or.inr rfl
      · have := hmid n h1 h2; omega
  intro n m hnm
  rcases reg n with ⟨hn, en⟩ | ⟨hn1, hn2, en⟩ | ⟨hn, en⟩ <;>
    rcases reg m with ⟨hm, em⟩ | ⟨hm1, hm2, em⟩ | ⟨hm, em⟩ <;> rw [en, em] at hnm
  · have := congrArg Prod.fst hnm; simp only at this; omega
  · have h1 := congrArg Prod.fst hnm; simp only at h1
    have := mids m hm1 hm2; omega
  · have := congrArg Prod.snd hnm; simp only at this; exact absurd this hαγ
  · have h1 := congrArg Prod.fst hnm; simp only at h1
    have := mids n hn1 hn2; omega
  · exact hℓ.injective hnm
  · have h1 := congrArg Prod.fst hnm; simp only at h1
    have := mids n hn1 hn2; omega
  · have := congrArg Prod.snd hnm; simp only at this; exact absurd this.symm hαγ
  · have h1 := congrArg Prod.fst hnm; simp only at h1
    have := mids m hm1 hm2; omega
  · have := congrArg Prod.fst hnm; simp only at this; omega

omit hμc in
theorem straighten_isLine (hαγ : (ℓ (-(μa : ℤ))).2 ≠ (ℓ μc).2) :
    IsLine squareLattice (straighten ℓ M μa μc) :=
  ⟨straighten_adj hℓ ha hc hμa, straighten_injective hℓ ha hc hmid hμa hαγ⟩

omit hℓ ha hmid hμc in
theorem straighten_columnFinite : ColumnFinite (straighten ℓ M μa μc) := by
  apply columnFinite_of_tendsto
  · rw [tendsto_atTop]
    intro S
    filter_upwards [eventually_ge_atTop (μa + (S - M).toNat)] with k hk
    rw [straighten_low (n := -(k : ℤ)) (by omega)]
    simp only
    omega
  · rw [tendsto_atTop]
    intro S
    filter_upwards [eventually_ge_atTop (μc + (S - M).toNat)] with k hk
    rw [straighten_high hc (n := (k : ℤ)) (by omega) hμa]
    simp only
    omega

omit hℓ in
/-- The winding number of the straightened line at a square of a column `X ≥ M`. -/
theorem lineWinding_straighten {X τ : ℤ} (hX : M ≤ X) :
    lineWinding (straighten ℓ M μa μc) (X, τ) =
      (if τ < (ℓ (-(μa : ℤ))).2 then 1 else 0) - (if τ < (ℓ μc).2 then 1 else 0) := by
  set α := (ℓ (-(μa : ℤ))).2
  set γ := (ℓ μc).2
  set n₁ : ℤ := μc + (X - M) with hn₁
  set n₂ : ℤ := -(μa : ℤ) - 1 - (X - M) with hn₂
  have hne : n₂ ≠ n₁ := by omega
  have hzero : ∀ n, n ≠ n₁ → n ≠ n₂ →
      crossing (straighten ℓ M μa μc n) (straighten ℓ M μa μc (n + 1)) (X, τ) = 0 := by
    intro n h1 h2
    rcases lt_or_ge n (-(μa : ℤ)) with h | h
    · rw [straighten_low h.le, straighten_low (n := n + 1) (by omega)]
      apply crossing_eq_zero_of_not; left; simp only; omega
    · rcases lt_or_ge n μc with h' | h'
      · rw [straighten_mid ha h h'.le, straighten_mid ha (n := n + 1) (by omega) (by omega)]
        apply crossing_eq_zero_of_fst_ne
        rcases eq_or_lt_of_le h with h'' | h''
        · right
          have := hmid (n + 1) (by omega) (by omega)
          omega
        · left
          have := hmid n h'' h'
          omega
      · rw [straighten_high hc h' hμa, straighten_high hc (n := n + 1) (by omega) hμa]
        apply crossing_eq_zero_of_not; left; simp only; omega
  have c₂ : crossing (straighten ℓ M μa μc n₂) (straighten ℓ M μa μc (n₂ + 1)) (X, τ) =
      if τ < α then 1 else 0 := by
    rw [straighten_low (n := n₂) (by omega), straighten_low (n := n₂ + 1) (by omega),
      show M - (μa : ℤ) - n₂ = X + 1 by omega, show M - (μa : ℤ) - (n₂ + 1) = X by omega]
    by_cases hτ : τ < α
    · rw [ite_eq_left hτ]; exact crossing_eq_one_of rfl rfl rfl hτ
    · rw [ite_eq_right hτ]; exact crossing_eq_zero_of_not (Or.inr (by simp only; omega))
  have c₁ : crossing (straighten ℓ M μa μc n₁) (straighten ℓ M μa μc (n₁ + 1)) (X, τ) =
      -(if τ < γ then 1 else 0) := by
    rw [straighten_high hc (n := n₁) (by omega) hμa,
      straighten_high hc (n := n₁ + 1) (by omega) hμa,
      show M + n₁ - (μc : ℤ) = X by omega, show M + (n₁ + 1) - (μc : ℤ) = X + 1 by omega]
    by_cases hτ : τ < γ
    · rw [ite_eq_left hτ]; exact crossing_eq_neg_one_of rfl rfl rfl hτ
    · rw [ite_eq_right hτ, neg_zero]
      exact crossing_eq_zero_of_not (Or.inr (by simp only; omega))
  rw [lineWinding, finsum_eq_sum_of_support_subset _ (s := {n₂, n₁})]
  · rw [Finset.sum_pair hne, c₁, c₂]
    ring
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra h
    simp only [not_or] at h
    exact hn (hzero n h.2 h.1)

theorem leftValue_straighten (hαγ : (ℓ (-(μa : ℤ))).2 < (ℓ μc).2) :
    leftValue (straighten ℓ M μa μc) = 0 := by
  have hL := straighten_isLine hℓ ha hc hmid hμa hαγ.ne
  have hC := straighten_columnFinite hc hμa
  have h1 := lineWinding_rightFace hL hC μc
  rw [straighten_mid ha (n := μc) (by omega) le_rfl,
    straighten_high hc (n := μc + 1) (by omega) hμa] at h1
  have e : rightFace (ℓ μc) (M + (μc + 1 : ℤ) - μc, (ℓ μc).2) = (M, (ℓ μc).2 - 1) := by
    have : (M + (μc + 1 : ℤ) - μc, (ℓ μc).2) - ℓ μc = (1, 0) := by
      ext <;> simp [hc]; ring
    have hd : dirIndex ((1, 0) : ℤ × ℤ) - 1 = (3 : Fin 4) := by decide
    rw [rightFace, this, hd]
    simp only [face]
    ext <;> simp [hc]
  rw [e, lineWinding_straighten ha hc hmid hμa hμc le_rfl] at h1
  simp only [sub_lt_self_iff, zero_lt_one, ite_true] at h1
  rw [ite_eq_right (by omega)] at h1
  omega

end Straighten

/-! ### First hits of a distant column by the two ends -/

/-- For a line both of whose ends go right and a column `N` reached by both, every sufficiently
distant column `M` is first hit by the two ends after their last visits of `N`. -/
theorem eventually_straighten_data (hℓ : IsLine squareLattice ℓ)
    (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop) {N : ℤ} (hN : (ℓ 0).1 ≤ N) :
    ∀ᶠ M in atTop, ∃ μa μc : ℕ, 1 ≤ μa ∧ 1 ≤ μc ∧
      firstHit (fun n : ℕ => ℓ (-(n : ℤ))) M = ℓ (-(μa : ℤ)) ∧
      firstHit (fun n : ℕ => ℓ n) M = ℓ μc ∧ (ℓ (-(μa : ℤ))).1 = M ∧ (ℓ μc).1 = M ∧
      (∀ n, -(μa : ℤ) < n → n < μc → (ℓ n).1 < M) ∧ (∀ n, (μc : ℤ) ≤ n → N < (ℓ n).1) ∧
      (∀ n, n ≤ -(μa : ℤ) → N < (ℓ n).1) := by
  have hadja : ∀ n : ℕ, squareLattice.Adj (ℓ (-(n : ℤ))) (ℓ (-((n + 1 : ℕ) : ℤ))) := fun n => by
    have := hℓ.adj (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at this
    exact this.symm
  have hadjc : ∀ n : ℕ, squareLattice.Adj (ℓ (n : ℤ)) (ℓ ((n + 1 : ℕ) : ℤ)) := fun n => by
    have := hℓ.adj n; push_cast; exact this
  obtain ⟨la, -, hla, hla'⟩ := exists_lastVisit (f := fun n : ℕ => ℓ (-(n : ℤ))) hadja hlo
    (N := N) (i := 0) (by simpa using hN)
  obtain ⟨lc, -, hlc, hlc'⟩ := exists_lastVisit (f := fun n : ℕ => ℓ (n : ℤ)) hadjc hhi
    (N := N) (i := 0) (by simpa using hN)
  obtain ⟨Aa, hAa⟩ := exists_bound_range (fun n => (ℓ (-(n : ℤ))).1) la
  obtain ⟨Ac, hAc⟩ := exists_bound_range (fun n => (ℓ (n : ℤ)).1) lc
  filter_upwards [eventually_ge_atTop (max (max Aa Ac) (N + 1))] with M hM
  obtain ⟨μa, hμa, hμa1, hμa2⟩ := firstHit_spec (f := fun n : ℕ => ℓ (-(n : ℤ))) hadja hlo
    (M := M) (by simp only [Nat.cast_zero, neg_zero]; omega)
  obtain ⟨μc, hμc, hμc1, hμc2⟩ := firstHit_spec (f := fun n : ℕ => ℓ (n : ℤ)) hadjc hhi
    (M := M) (by simp only [Nat.cast_zero]; omega)
  have hμla : la < μa := by
    by_contra h; simp only [not_lt] at h; have := hAa μa h; omega
  have hμlc : lc < μc := by
    by_contra h; simp only [not_lt] at h; have := hAc μc h; omega
  refine ⟨μa, μc, by omega, by omega, hμa, hμc, hμa1, hμc1, ?_, ?_, ?_⟩
  · intro n h1 h2
    rcases le_or_gt n 0 with h | h
    · have := hμa2 (-n).toNat (by omega)
      rwa [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at this
    · have := hμc2 n.toNat (by omega)
      rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this
  · intro n hn
    have := hlc' n.toNat (by omega)
    rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this
  · intro n hn
    have := hla' (-n).toNat (by omega)
    rwa [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at this

/-! ### Orientation -/

/-- A simple line both of whose ends go right, its backward end below its forward end, has the
exterior on its left: `leftValue ℓ = 0`. -/
theorem leftValue_eq_zero_of_eventuallyBelow (hℓ : IsLine squareLattice ℓ)
    (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop)
    (hord : EventuallyBelow (fun n : ℕ => ℓ (-(n : ℤ))) (fun n : ℕ => ℓ n)) :
    leftValue ℓ = 0 := by
  have hcf := columnFinite_of_tendsto hlo hhi
  set N : ℤ := (ℓ 0).1 + 3 with hN
  obtain ⟨M, hM, μa, μc, hμa, hμc, hfa, hfc, ha, hc, hmid, htc, hta⟩ :=
    (hord.and (eventually_straighten_data hℓ hlo hhi (N := N) (by omega))).exists
  have hαγ : (ℓ (-(μa : ℤ))).2 < (ℓ μc).2 := by rw [← hfa, ← hfc]; exact hM
  have hM' : N < M := by
    have := hta (-(μa : ℤ)) le_rfl; omega
  -- the left square of the first step is far to the left of everything that changed
  set F := leftFace (ℓ 0) (ℓ 1) with hF
  have hF1 : (ℓ 0).1 - 1 ≤ F.1 ∧ F.1 ≤ (ℓ 0).1 := by
    rw [hF, leftFace]
    generalize dirIndex (ℓ 1 - ℓ 0) = i
    fin_cases i <;> simp [face]
  have hterm : ∀ n, crossing (ℓ n) (ℓ (n + 1)) F = crossing ((straighten ℓ M μa μc) n) ((straighten
  ℓ M μa μc) (n + 1)) F := by
    intro n
    by_cases hn : -(μa : ℤ) ≤ n ∧ n + 1 ≤ μc
    · rw [straighten_mid ha hn.1 (by omega), straighten_mid ha (by omega) hn.2]
    · have hfar : N < (ℓ n).1 := by
        rcases not_and_or.1 hn with h | h
        · exact hta n (by omega)
        · exact htc n (by omega)
      have hfar' : M ≤ ((straighten ℓ M μa μc) n).1 := by
        rcases not_and_or.1 hn with h | h
        · rw [straighten_low (by omega)]; simp only; omega
        · rw [straighten_high hc (by omega) (by omega)]; simp only; omega
      rw [crossing_eq_zero_of_fst_ne (Or.inl ⟨by omega, by omega⟩),
        crossing_eq_zero_of_fst_ne (Or.inl ⟨by omega, by omega⟩)]
  have h0 : (straighten ℓ M μa μc) 0 = ℓ 0 := straighten_mid ha (by omega) (by omega)
  have h1 : (straighten ℓ M μa μc) 1 = ℓ 1 := straighten_mid ha (by omega) (by omega)
  have : leftValue ℓ = leftValue (straighten ℓ M μa μc) := by
    rw [leftValue, leftValue, h0, h1, lineWinding, lineWinding]
    exact finsum_congr hterm
  rw [this]
  exact leftValue_straighten hℓ ha hc hmid hμa hμc hαγ

/-! ### Remote points outside a cone -/

/-- A line both of whose ends lie eventually in one cone, its backward end below its forward
end in end order, has every remote point outside that cone on its left. -/
theorem exists_isLeftOf_of_slopeCone (hℓ : IsLine squareLattice ℓ)
    {θ₁ θ₂ : ℝ} (hlo : ∀ᶠ n in atBot, ℓ n ∈ slopeCone θ₁ θ₂)
    (hhi : ∀ᶠ n in atTop, ℓ n ∈ slopeCone θ₁ θ₂)
    (hord : EventuallyBelow (fun n : ℕ => ℓ (-(n : ℤ))) (fun n : ℕ => ℓ n)) :
    ∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ |z.1| + |z.2| → z ∉ slopeCone θ₁ θ₂ → IsLeftOf ℓ z := by
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.1 hlo
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.1 hhi
  set n₀ : ℕ := (|a₁| + |a₂|).toNat with hn₀
  have hn₀' : (n₀ : ℤ) = |a₁| + |a₂| := Int.toNat_of_nonneg (by positivity)
  have hcone : ∀ n : ℤ, (n ≤ -(n₀ : ℤ) ∨ (n₀ : ℤ) ≤ n) → ℓ n ∈ slopeCone θ₁ θ₂ := by
    rintro n (hn | hn)
    · exact ha₁ n (by have := neg_abs_le a₁; have := abs_nonneg a₂; omega)
    · exact ha₂ n (by have := le_abs_self a₂; have := abs_nonneg a₁; omega)
  have hloT : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop :=
    tendsto_fst_of_eventually_mem_slopeCone (g := fun n : ℕ => ℓ (-(n : ℤ)))
      (fun x y h => by have := hℓ.injective h; omega)
      (eventually_atTop.2 ⟨n₀, fun n hn => hcone _ (Or.inl (by omega))⟩)
  have hhiT : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop :=
    tendsto_fst_of_eventually_mem_slopeCone (g := fun n : ℕ => ℓ n)
      (fun x y h => by have := hℓ.injective h; omega)
      (eventually_atTop.2 ⟨n₀, fun n hn => hcone _ (Or.inr (by omega))⟩)
  have hc := columnFinite_of_tendsto hloT hhiT
  have hlv := leftValue_eq_zero_of_eventuallyBelow hℓ hloT hhiT hord
  -- bounds on the finitely many vertices between the two ends
  obtain ⟨B₁, hB₁⟩ := exists_bound_range (fun k => (ℓ (-(n₀ : ℤ) + k)).1) (2 * n₀)
  obtain ⟨B₂, hB₂⟩ := exists_bound_range (fun k => -(ℓ (-(n₀ : ℤ) + k)).1) (2 * n₀)
  obtain ⟨B₃, hB₃⟩ := exists_bound_range (fun k => (ℓ (-(n₀ : ℤ) + k)).2) (2 * n₀)
  obtain ⟨B₄, hB₄⟩ := exists_bound_range (fun k => -(ℓ (-(n₀ : ℤ) + k)).2) (2 * n₀)
  set S₀ := max (max (max B₁ B₂) (max B₃ B₄)) 1 with hS₀
  have hmid : ∀ n : ℤ, -(n₀ : ℤ) < n → n < n₀ → |(ℓ n).1| < S₀ ∧ |(ℓ n).2| < S₀ := by
    intro n h1 h2
    have e : -(n₀ : ℤ) + (((n + n₀).toNat : ℕ) : ℤ) = n := by omega
    have b1 := hB₁ (n + n₀).toNat (by omega)
    have b2 := hB₂ (n + n₀).toNat (by omega)
    have b3 := hB₃ (n + n₀).toNat (by omega)
    have b4 := hB₄ (n + n₀).toNat (by omega)
    simp only [e] at b1 b2 b3 b4
    constructor <;> rw [abs_lt] <;> constructor <;> omega
  set C : ℤ := ⌈|θ₁| + |θ₂|⌉ with hC
  have hC0 : 0 ≤ C := Int.ceil_nonneg (by positivity)
  have hconeb : ∀ n : ℤ, (n ≤ -(n₀ : ℤ) ∨ (n₀ : ℤ) ≤ n) →
      0 < (ℓ n).1 ∧ |(ℓ n).2| ≤ C * (ℓ n).1 := by
    intro n hn
    obtain ⟨h0, h1, h2⟩ := hcone n hn
    refine ⟨h0, ?_⟩
    have hs : (0 : ℝ) < (ℓ n).1 := by exact_mod_cast h0
    have hCr : |θ₁| + |θ₂| ≤ (C : ℝ) := Int.le_ceil _
    have : |((ℓ n).2 : ℝ)| ≤ (C : ℝ) * (ℓ n).1 := by
      rw [abs_le]
      constructor
      · have := neg_abs_le θ₁; nlinarith [abs_nonneg θ₂]
      · have := le_abs_self θ₂; nlinarith [abs_nonneg θ₁]
    exact_mod_cast this
  refine ⟨2 * S₀ + C * S₀ + 1, fun z hR hz => ?_⟩
  -- every visit of the column of `z`
  have hvis : ∀ n : ℤ, (ℓ n).1 = z.1 →
      (|(ℓ n).1| < S₀ ∧ |(ℓ n).2| < S₀) ∨ (0 < (ℓ n).1 ∧ |(ℓ n).2| ≤ C * (ℓ n).1 ∧
        ℓ n ∈ slopeCone θ₁ θ₂) := by
    intro n _
    by_cases hn : -(n₀ : ℤ) < n ∧ n < n₀
    · exact Or.inl (hmid n hn.1 hn.2)
    · have h' : n ≤ -(n₀ : ℤ) ∨ (n₀ : ℤ) ≤ n := by omega
      exact Or.inr ⟨(hconeb n h').1, (hconeb n h').2, hcone n h'⟩
  have hW : lineWinding ℓ z = 0 ∧ z ∉ Set.range ℓ := by
    by_cases hA : z.1 < -S₀
    · have hno : ∀ n, (ℓ n).1 ≠ z.1 := by
        intro n hn
        rcases hvis n hn with ⟨h1, -⟩ | ⟨h1, -, -⟩
        · rw [abs_lt] at h1; omega
        · omega
      exact ⟨lineWinding_eq_zero_of_col fun n hn => absurd hn (hno n),
        fun ⟨n, hn⟩ => hno n (by rw [hn])⟩
    · by_cases hB : z.1 ≤ S₀
      · have hz2 : S₀ + C * S₀ < |z.2| := by
          have : |z.1| ≤ S₀ := abs_le.2 ⟨by omega, hB⟩
          linarith
        have hbd : ∀ n, (ℓ n).1 = z.1 → |(ℓ n).2| ≤ S₀ + C * S₀ := by
          intro n hn
          rcases hvis n hn with ⟨-, h2⟩ | ⟨h1, h2, -⟩
          · nlinarith
          · have : (ℓ n).1 ≤ S₀ := by omega
            have := mul_le_mul_of_nonneg_left this hC0
            nlinarith
        rcases le_or_gt 0 z.2 with hpos | hneg
        · have hz2' : S₀ + C * S₀ < z.2 := by rw [abs_of_nonneg hpos] at hz2; exact hz2
          refine ⟨lineWinding_eq_zero_of_col fun n hn => ?_, fun ⟨n, hn⟩ => ?_⟩
          · have := hbd n hn; rw [abs_le] at this; linarith
          · have := hbd n (by rw [hn]); rw [hn, abs_le] at this; linarith
        · have hz2' : z.2 < -(S₀ + C * S₀) := by rw [abs_of_neg hneg] at hz2; linarith
          refine ⟨lineWinding_eq_zero_of_col_below hℓ.adj hloT hhiT fun n hn => ?_,
            fun ⟨n, hn⟩ => ?_⟩
          · have := hbd n hn; rw [abs_le] at this; linarith
          · have := hbd n (by rw [hn]); rw [hn, abs_le] at this; linarith
      · -- the column of `z` only meets the cone part of the line
        simp only [not_le] at hB
        have hz0 : 0 < z.1 := by omega
        have hvis' : ∀ n, (ℓ n).1 = z.1 → ℓ n ∈ slopeCone θ₁ θ₂ := by
          intro n hn
          rcases hvis n hn with ⟨h1, -⟩ | ⟨-, -, h3⟩
          · rw [abs_lt] at h1; omega
          · exact h3
        have hzc : (z.2 : ℝ) < θ₁ * z.1 ∨ θ₂ * z.1 < z.2 := by
          by_contra h
          simp only [not_or, not_lt] at h
          exact hz ⟨hz0, h.1, h.2⟩
        rcases hzc with hlow | hhigh
        · have hb : ∀ n, (ℓ n).1 = z.1 → z.2 < (ℓ n).2 := by
            intro n hn
            have h1 := (hvis' n hn).2.1
            rw [hn] at h1
            have : (z.2 : ℝ) < (ℓ n).2 := by linarith
            exact_mod_cast this
          exact ⟨lineWinding_eq_zero_of_col_below hℓ.adj hloT hhiT hb,
            fun ⟨n, hn⟩ => by have := hb n (by rw [hn]); rw [hn] at this; omega⟩
        · have hb : ∀ n, (ℓ n).1 = z.1 → (ℓ n).2 < z.2 := by
            intro n hn
            have h1 := (hvis' n hn).2.2
            rw [hn] at h1
            have : ((ℓ n).2 : ℝ) < z.2 := by linarith
            exact_mod_cast this
          exact ⟨lineWinding_eq_zero_of_col fun n hn => (hb n hn).le,
            fun ⟨n, hn⟩ => by have := hb n (by rw [hn]); rw [hn] at this; omega⟩
  rw [isLeftOf_iff_lineWinding hℓ hc hW.2, hW.1, hlv]

/-! ### End order and sides -/

/-- End order and sides. For a line both of whose ends go to `s = +∞`, its backward end below
its forward end, a rightward walk eventually off the line is eventually on its right exactly when
it lies between the two ends in end order. -/
theorem eventually_isRightOf_iff (hℓ : IsLine squareLattice ℓ)
    (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop)
    (hord : EventuallyBelow (fun n : ℕ => ℓ (-(n : ℤ))) (fun n : ℕ => ℓ n))
    {h : ℕ → ℤ × ℤ} (hh : ∀ n, squareLattice.Adj (h n) (h (n + 1)))
    (hhs : Tendsto (fun n => (h n).1) atTop atTop) (hdisj : ∀ᶠ n in atTop, h n ∉ Set.range ℓ) :
    (∀ᶠ n in atTop, IsRightOf ℓ (h n)) ↔
      EventuallyBelow (fun n : ℕ => ℓ (-(n : ℤ))) h ∧ EventuallyBelow h (fun n : ℕ => ℓ n) := by
  have hc := columnFinite_of_tendsto hlo hhi
  have hlv := leftValue_eq_zero_of_eventuallyBelow hℓ hlo hhi hord
  obtain ⟨nh, hnh⟩ := hdisj.exists_forall_of_atTop
  obtain ⟨Bh, hBh⟩ := exists_bound_range (fun k => (h k).1) nh
  set N : ℤ := max (max ((ℓ 0).1) Bh) ((h 0).1) with hN
  obtain ⟨lh, -, hlh, hlh'⟩ := exists_lastVisit hh hhs (N := N) (i := 0) (le_max_right _ _)
  have hlnh : nh ≤ lh := by
    by_contra hlt; simp only [not_le] at hlt
    have := hBh lh hlt.le; omega
  set y₀ := h lh with hy₀
  have hy₀ℓ : y₀ ∉ Set.range ℓ := hnh lh hlnh
  -- the tail of `h` after `lh` stays on the side of `y₀`
  have hwalk : ∀ n ≥ lh, ∃ p : squareLattice.Walk y₀ (h n),
      ∀ v ∈ p.support, v ∉ Set.range ℓ := by
    intro n hn
    refine ⟨(seqWalk h hh lh (n - lh)).copy rfl (by rw [Nat.add_sub_cancel' hn]), ?_⟩
    intro v hv
    rw [Walk.support_copy, mem_support_seqWalk_iff] at hv
    obtain ⟨j, -, rfl⟩ := hv
    exact hnh _ (by omega)
  -- the winding number at `y₀`, read off at any distant column
  obtain ⟨m₀, hm₀⟩ := exists_le_fst_of_tendsto hlo hhi
  obtain ⟨Ah, hAh⟩ := exists_bound_range (fun k => (h k).1) lh
  have core : ∀ᶠ M in atTop, lineWinding ℓ y₀ =
      if (firstHit (fun n : ℕ => ℓ (-(n : ℤ))) M).2 < (firstHit h M).2 ∧
        (firstHit h M).2 < (firstHit (fun n : ℕ => ℓ n) M).2 then -1 else 0 := by
    filter_upwards [hord, eventually_straighten_data hℓ hlo hhi (N := N) (le_max_left _ _ |>.trans
      (le_max_left _ _)), eventually_ge_atTop (max Ah (N + 1))] with M hMord hMdata hMge
    obtain ⟨μa, μc, hμa, hμc, hfa, hfc, ha, hcM, hmid, htc, hta⟩ := hMdata
    obtain ⟨μh, hfh, hμh1, hμh2⟩ := firstHit_spec hh hhs (M := M) (by omega)
    have hμlh : lh < μh := by
      by_contra hlt; simp only [not_lt] at hlt; have := hAh μh hlt; omega
    rw [hfa, hfc] at hMord
    rw [hfa, hfc, hfh]
    set α := (ℓ (-(μa : ℤ))).2
    set γ := (ℓ μc).2
    set τ := (h μh).2
    have hL' := straighten_isLine hℓ ha hcM hmid hμa hMord.ne
    have hC' := straighten_columnFinite hcM hμa
    -- `h μh` is off both lines
    have hhμ : h μh ∉ Set.range ℓ := hnh μh (by omega)
    have hτα : τ ≠ α := fun e => hhμ ⟨-(μa : ℤ), Prod.ext (by rw [ha, hμh1]) e.symm⟩
    have hτγ : τ ≠ γ := fun e => hhμ ⟨μc, Prod.ext (by rw [hcM, hμh1]) e.symm⟩
    have hoff' : ∀ k, lh ≤ k → k ≤ μh → h k ∉ Set.range (straighten ℓ M μa μc) := by
      rintro k hk1 hk2 ⟨m, hm⟩
      have hkℓ : h k ∉ Set.range ℓ := hnh k (by omega)
      rcases lt_or_ge m (-(μa : ℤ)) with h1 | h1
      · rw [straighten_low h1.le] at hm
        have := congrArg Prod.fst hm; simp only at this
        rcases eq_or_lt_of_le hk2 with rfl | hk2'
        · omega
        · have := hμh2 k hk2'; omega
      · rcases le_or_gt m μc with h2 | h2
        · rw [straighten_mid ha h1 h2] at hm; exact hkℓ ⟨m, hm⟩
        · rw [straighten_high hcM h2.le hμa] at hm
          have := congrArg Prod.fst hm; simp only at this
          rcases eq_or_lt_of_le hk2 with rfl | hk2'
          · omega
          · have := hμh2 k hk2'; omega
    -- step 1: `ℓ` and its straightening have the same winding number at `y₀`
    have hD := (isWindingPair_line hℓ.adj hc).sub (isWindingPair_line hL'.adj hC')
    have huntouched : ∀ v : ℤ × ℤ, v.1 ≤ N → ∀ i,
        lineNet ℓ v (v + unitVec i) - lineNet (straighten ℓ M μa μc) v (v + unitVec i) = 0 := by
      intro v hv i
      by_cases hvℓ : v ∈ Set.range ℓ
      · obtain ⟨m, rfl⟩ := hvℓ
        have hm1 : -(μa : ℤ) < m := by
          by_contra hlt; simp only [not_lt] at hlt; have := hta m hlt; omega
        have hm2 : m < μc := by
          by_contra hlt; simp only [not_lt] at hlt; have := htc m hlt; omega
        have e0 : straighten ℓ M μa μc m = ℓ m := straighten_mid ha hm1.le hm2.le
        have e1 : straighten ℓ M μa μc (m + 1) = ℓ (m + 1) := straighten_mid ha (by omega) hm2
        have e2 : straighten ℓ M μa μc (m - 1) = ℓ (m - 1) :=
          straighten_mid ha (by omega) (by omega)
        rw [lineNet_unitVec hℓ m, ← e0, lineNet_unitVec hL' m, e0, e1, e2]
        ring
      · have hvℓ' : v ∉ Set.range (straighten ℓ M μa μc) := by
          rintro ⟨m, hm⟩
          rcases lt_or_ge m (-(μa : ℤ)) with h1 | h1
          · rw [straighten_low h1.le] at hm
            have := congrArg Prod.fst hm; simp only at this; omega
          · rcases le_or_gt m μc with h2 | h2
            · rw [straighten_mid ha h1 h2] at hm; exact hvℓ ⟨m, hm⟩
            · rw [straighten_high hcM h2.le hμa] at hm
              have := congrArg Prod.fst hm; simp only at this; omega
        rw [lineNet_eq_zero_of_notMem hvℓ, lineNet_eq_zero_of_notMem hvℓ', sub_zero]
    set m₁ := min m₀ N - 1 with hm₁
    have hy₀1 : y₀.1 = N := hlh
    let pw : squareLattice.Walk y₀ (m₁, y₀.2) :=
      (hWalk y₀.2 N m₁).copy (Prod.ext hy₀1.symm rfl) rfl
    have hpw : ∀ v ∈ pw.support, v.1 ≤ N := by
      intro v hv
      rw [Walk.support_copy] at hv
      have := mem_support_hWalk hv
      omega
    have hstep1 := hD.eq_of_walk pw fun v hv i => huntouched v (hpw v hv) i
    have hfar : lineWinding ℓ (m₁, y₀.2) = 0 ∧
        lineWinding (straighten ℓ M μa μc) (m₁, y₀.2) = 0 := by
      constructor
      · exact lineWinding_eq_zero_of_col fun n hn => by have := hm₀ n; simp only at hn; omega
      · refine lineWinding_eq_zero_of_col fun n hn => ?_
        simp only at hn
        exfalso
        rcases lt_or_ge n (-(μa : ℤ)) with h1 | h1
        · rw [straighten_low h1.le] at hn; simp only at hn; omega
        · rcases le_or_gt n μc with h2 | h2
          · rw [straighten_mid ha h1 h2] at hn; have := hm₀ n; omega
          · rw [straighten_high hcM h2.le hμa] at hn; simp only at hn; omega
    simp only [hfar.1, hfar.2, sub_zero] at hstep1
    have hs1 : lineWinding ℓ y₀ = lineWinding (straighten ℓ M μa μc) y₀ := by linarith
    -- step 2: along `h` to its first hit of the column `M`
    let ph : squareLattice.Walk y₀ (h μh) :=
      (seqWalk h hh lh (μh - lh)).copy rfl (by rw [Nat.add_sub_cancel' hμlh.le])
    have hs2 : lineWinding (straighten ℓ M μa μc) y₀ =
        lineWinding (straighten ℓ M μa μc) (h μh) := by
      refine (isWindingPair_line hL'.adj hC').eq_of_walk ph fun v hv i => ?_
      rw [Walk.support_copy, mem_support_seqWalk_iff] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      exact lineNet_eq_zero_of_notMem (hoff' _ (by omega) (by omega)) _
    -- step 3: the straightened line at the column `M`
    have hs3 : lineWinding (straighten ℓ M μa μc) (h μh) =
        (if τ < α then 1 else 0) - (if τ < γ then 1 else 0) := by
      have : h μh = (M, τ) := Prod.ext hμh1 rfl
      rw [this, lineWinding_straighten ha hcM hmid hμa hμc le_rfl]
    rw [hs1, hs2, hs3]
    split_ifs <;> omega
  constructor
  · intro hR
    obtain ⟨n, hn⟩ := (hR.and (eventually_ge_atTop lh)).exists
    obtain ⟨p, hp⟩ := hwalk n hn.2
    have hy₀R : IsRightOf ℓ y₀ := by
      have := hn.1.of_walk p.reverse (fun v hv => hp v (by
        rw [Walk.support_reverse, List.mem_reverse] at hv; exact hv))
      exact this
    have hW := IsRightOf.lineWinding_eq hℓ hc hy₀R
    rw [hlv] at hW
    have key : ∀ᶠ M in atTop, (firstHit (fun n : ℕ => ℓ (-(n : ℤ))) M).2 < (firstHit h M).2 ∧
        (firstHit h M).2 < (firstHit (fun n : ℕ => ℓ n) M).2 := by
      filter_upwards [core] with M hM
      rw [hW] at hM
      by_contra hcon
      rw [ite_eq_right hcon] at hM
      omega
    exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨M, ⟨hM1, hM2⟩, hM3⟩ := ((h1.and h2).and core).exists
    rw [ite_eq_left ⟨hM1, hM2⟩] at hM3
    have hy₀R : IsRightOf ℓ y₀ := by
      rw [isRightOf_iff_lineWinding hℓ hc hy₀ℓ, hM3, hlv]; norm_num
    filter_upwards [eventually_ge_atTop lh] with n hn
    obtain ⟨p, hp⟩ := hwalk n hn
    exact hy₀R.of_walk p hp

end AhlbergHoffman.Planar
