/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Translation
public import Mathlib.Data.Finset.Prod

/-! # Growth in the approximate-group development -/

@[expose] public section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)
include h

/-- Replace the first two letters using A² ⊆ XA. The reassociation
needs only 3 + (1 + n) letters in the original local domain. -/
theorem cover_step {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cover : L.pair A A ⊆ L.pair X A) {n : ℕ} (len : n + 4 ≤ 200) :
    L.power A (n + 2) ⊆ L.pair X (L.power A (n + 1)) := by
  rintro z ⟨w, ⟨l, mem⟩, p⟩
  match w with
  | [] => simp at l
  | [_] => simp at l
  | a::b::w =>
    have ha := mem a (by simp)
    have hb := mem b (by simp)
    obtain ⟨t, v, pt, pv, m⟩ := p.cut L [a, b] w rfl
    obtain ⟨u, r, pu, pr, d⟩ := pt.cut L [a] [b] rfl
    rw [pu.single L, pr.single L] at d
    obtain ⟨x, hx, c, hc, f⟩ := cover (show t ∈ L.pair A A from ⟨a, ha, b, hb, d⟩)
    have hv : v ∈ L.power A n := by
      refine ⟨w, ⟨?_, fun i hi => mem i (by simp [hi])⟩, pv⟩
      simp only [List.length_cons] at l
      omega
    obtain ⟨y, hy, g⟩ := join h (letter hc h) hv (by omega)
    obtain ⟨k, _, q⟩ := join h (cube hx) hy (by omega)
    rw [Nat.add_comm] at hy
    exact ⟨x, hx, y, hy, (L.assoc f g m q).symm ▸ q⟩

theorem cover_growth {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cover : L.pair A A ⊆ L.pair X A) (n : ℕ) (len : n + 3 ≤ 200) :
    ∃ B : Finset G, L.power A (n + 1) ⊆ (B : Set G) ∧
      (B.card : ℝ) ≤ (X.card : ℝ) ^ n * A.card := by
  classical
  induction n with
  | zero =>
    refine ⟨A,?_, by simp⟩
    rintro x ⟨w, ⟨l, mem⟩, p⟩
    match w with
    | [] => simp at l
    | [a] => rw [p.single L]; exact mem a (by simp)
    | _::_::_ => simp at l
  | succ n ih =>
    obtain ⟨B, sub, bound⟩ := ih (by omega)
    let f : G × G → G := fun q => L.total q.1 q.2
    refine ⟨(X ×ˢ B).image f,?_,?_⟩
    · intro z hz
      obtain ⟨x, hx, y, hy, m⟩ := cover_step h cube cover (n := n) (by omega) hz
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, sub hy⟩, L.total_eq m⟩
    · have b : ((X ×ˢ B).image f).card ≤ X.card * B.card := by
        rw [← Finset.card_product]; exact Finset.card_image_le
      have bc := (Nat.cast_le (α := ℝ)).mpr b
      rw [Nat.cast_mul] at bc
      rw [pow_succ', mul_assoc]
      exact bc.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))

omit h in
theorem diagonal_le {k : ℕ} (p : 0 < k) (i : ℕ) :
    k ^ i ≤ multiplier k k i := by
  unfold multiplier
  split
  · subst i; simp
  split
  · subst i; simp
  split
  · rw [← pow_add]; exact Nat.pow_le_pow_right p (by omega)
  split
  · rw [← pow_add]; exact Nat.pow_le_pow_right p (by omega)
  split
  · rw [← pow_add, show 6 + (i - 6)=i by omega]
  exact le_rfl

theorem growth : L.Profile K A := by
  rcases h.2.2 with ⟨eq, X, cube, size, cover⟩ | bound
  · intro i hi
    obtain ⟨B, sub, bd⟩ := cover_growth h cube cover i hi
    refine ⟨B, sub, bd.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    rw [eq]
    have le : (X.card : ℝ) ≤ param K :=
      size.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) le i).trans
    exact_mod_cast diagonal_le (param_pos K) i
  exact bound

theorem sixty :
    ∃ B : Finset G, L.power A 60 ⊆ (B : Set G) ∧
      (B.card : ℝ) ≤ (param K : ℝ) ^ 59 * A.card := by
  simpa [multiplier] using growth h 59 (by decide)

end BGT.Local
