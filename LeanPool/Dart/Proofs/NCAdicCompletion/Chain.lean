/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.NCAdicCompletion.Engines

/-! # `I`-adic completions of (noncommutative) left chain and left serial rings

Let `R` be any ring, `I` a two-sided ideal, and `e₀ ∈ R` an idempotent whose left ideal `R e₀` is
uniserial (any two left ideals inside `R e₀` are comparable).  Then any two elements `x, y` of
`R̂ = NCAdicCompletion I R` with `x ê₀ = x`, `y ê₀ = y` are comparable under left divisibility:
`y ∈ R̂ x` or `x ∈ R̂ y` (`comparable`).  No finiteness of `I` is needed.

*Proof.*  Choose lifts `Xₙ, Yₙ ∈ R e₀` of the levels, with `Xₙ ≡ Xₘ (mod Iᵐ)` for `m ≤ n`.  In `R`,
`Yₙ ∈ R Xₙ` or `Xₙ ∈ R Yₙ`; if "`Yₙ ∈ R Xₙ + Iⁿ`" holds at every level we show `y ∈ R̂ x`
(`exists_eq_mul`), and if it fails at some level then "`Xₙ ∈ R Yₙ + Iⁿ`" holds at every level
(pass to a common higher level and push down).  For `exists_eq_mul`: if every `Xₙ ∈ Iⁿ` then
`x = 0 = y`.  Otherwise some `X_N ∉ I^N`, hence `Xₙ ∉ I^N` for `n ≥ N`, and `R e₀` being uniserial,
`I^N e₀ ⊆ R Xₙ`.  Solutions `C_k` of `Y_{k+N} ≡ C_k X_{k+N} (mod I^{k+N})` can be chosen with
`C_{k+1} ≡ C_k (mod I^k)`: if `d` solves the next level, then `(d - C_k) X' ∈ I^{k+N} e₀ =
I^k I^N e₀ ⊆ I^k X'` (the only place two-sidedness of `I` is used), so `d` may be replaced by
`C_k + z` with `z ∈ I^k`.  The limit `c = lim C_k` satisfies `y = c x`.

It proves `MP13` for `P76` (left uniserial ring, `e₀ = 1`) and `P77` (left serial ring). -/

@[expose] public section

universe u

namespace NCAdicCompletion

namespace Chain

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

theorem mk_eq_mk_iff {n : ℕ} {a b : R} :
    Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) a = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) b ↔
      a - b ∈ I ^ n := by
  rw [Ideal.Quotient.eq, smul_top_eq_pow]

/-- A sequence of `R` that is Cauchy for the `I`-adic filtration defines an element of `R̂`. -/
def ofCauchy (C : ℕ → R) (hC : ∀ m n, m ≤ n → C n - C m ∈ I ^ m) : NCAdicCompletion I R :=
  ⟨fun n ↦ Ideal.Quotient.mk _ (C n), fun {m n} hmn ↦
    (mk_eq_mk_iff I).mpr (hC m n hmn)⟩

omit [I.IsTwoSided] in
theorem cauchy_of_succ {C : ℕ → R} (hC : ∀ k, C (k + 1) - C k ∈ I ^ k) :
    ∀ m n, m ≤ n → C n - C m ∈ I ^ m := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => rw [sub_self]; exact Submodule.zero_mem _
  | succ n hmn ih =>
    rw [show C (n + 1) - C m = (C (n + 1) - C n) + (C n - C m) by abel]
    exact Submodule.add_mem _ (Ideal.pow_le_pow_right hmn (hC n)) ih

/-- Lifts `X n ∈ R e₀` of the levels of an `x ∈ R̂` with `x ê₀ = x`. -/
theorem exists_lift {e₀ : R} (he₀ : IsIdempotentElem e₀) (x : NCAdicCompletion I R)
    (hx : x * ofRingHom I e₀ = x) :
    ∃ X : ℕ → R, (∀ n, x.val n = Ideal.Quotient.mk _ (X n)) ∧
      (∀ m n, m ≤ n → X n - X m ∈ I ^ m) ∧ ∀ n, X n * e₀ = X n := by
  choose X hX using fun n ↦ Ideal.Quotient.mk_surjective (x.val n)
  have hval : ∀ n, x.val n = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) (X n * e₀) := fun n ↦ by
    rw [map_mul, hX]
    exact (congrArg (fun z : NCAdicCompletion I R ↦ z.val n) hx).symm
  refine ⟨fun n ↦ X n * e₀, hval, fun m n hmn ↦ ?_, fun n ↦ by rw [mul_assoc, he₀.eq]⟩
  refine (mk_eq_mk_iff I).mp ?_
  rw [← hval m, ← x.property hmn, hval n]
  rfl

variable {I}

/-- **Divisibility at every level lifts to `R̂`.**  With `x, y` presented by compatible lifts
`X, Y` lying in the uniserial left ideal `R e₀`, if `Yₙ ∈ R Xₙ + Iⁿ` for every `n` then `y ∈ R̂
    x`. -/
theorem exists_eq_mul {e₀ : R}
    (hchain : ∀ J K : Ideal R, J ≤ Ideal.span {e₀} → K ≤ Ideal.span {e₀} → J ≤ K ∨ K ≤ J)
    {x y : NCAdicCompletion I R} {X Y : ℕ → R}
    (hX : ∀ n, x.val n = Ideal.Quotient.mk _ (X n)) (hY : ∀ n, y.val n = Ideal.Quotient.mk _ (Y n))
    (hXc : ∀ m n, m ≤ n → X n - X m ∈ I ^ m) (hYc : ∀ m n, m ≤ n → Y n - Y m ∈ I ^ m)
    (hXe : ∀ n, X n * e₀ = X n) (hA : ∀ n, ∃ c, Y n - c * X n ∈ I ^ n) :
    ∃ c, y = c * x := by
  by_cases h0 : ∀ n, X n ∈ I ^ n
  · refine ⟨0, ext fun n ↦ ?_⟩
    rw [zero_mul, hY]
    change _ = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) 0
    obtain ⟨c, hc⟩ := hA n
    refine (mk_eq_mk_iff I).mpr ?_
    rw [sub_zero, show Y n = (Y n - c * X n) + c * X n by abel]
    exact Submodule.add_mem _ hc (Ideal.mul_mem_left _ c (h0 n))
  push Not at h0
  obtain ⟨N, hN⟩ := h0
  have hXN : ∀ n, N ≤ n → X n ∉ I ^ N := fun n hn hmem ↦ hN (by
    rw [show X N = X n - (X n - X N) by abel]
    exact Submodule.sub_mem _ hmem (hXc N n hn))
  -- `I^N e₀ ⊆ R Xₙ` for `n ≥ N`
  have hT : ∀ n, N ≤ n → I ^ N * Ideal.span {e₀} ≤ Ideal.span {X n} := by
    intro n hn
    have hXle : Ideal.span {X n} ≤ Ideal.span {e₀} :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨X n, hXe n⟩)
    rcases hchain _ _ hXle Ideal.mul_le_right with h | h
    · exact (hXN n hn (Ideal.mul_le_left (h (Ideal.mem_span_singleton_self (X n))))).elim
    · exact h
  -- `I^k I^N e₀ ⊆ I^k Xₙ`
  have hkey : ∀ k n, N ≤ n → ∀ w ∈ I ^ k * I ^ N, ∃ z ∈ I ^ k, w * e₀ = z * X n := by
    intro k n hn w hw
    refine Submodule.smul_induction_on (p := fun w ↦ ∃ z ∈ I ^ k, w * e₀ = z * X n)
      (show w ∈ I ^ k • I ^ N from hw) (fun a ha b hb ↦ ?_) (fun w₁ w₂ h₁ h₂ ↦ ?_)
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
        (hT n hn (Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self e₀)))
      exact ⟨a * r, Ideal.mul_mem_right _ _ ha, by rw [smul_eq_mul, mul_assoc, ← hr, mul_assoc]⟩
    · obtain ⟨z₁, hz₁, e₁⟩ := h₁
      obtain ⟨z₂, hz₂, e₂⟩ := h₂
      exact ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by rw [add_mul, add_mul, e₁, e₂]⟩
  -- the correction step
  have step : ∀ (k : ℕ) (c : R), Y (k + N) - c * X (k + N) ∈ I ^ (k + N) →
      ∃ c' : R, Y (k + 1 + N) - c' * X (k + 1 + N) ∈ I ^ (k + 1 + N) ∧ c' - c ∈ I ^ k := by
    intro k c hc
    obtain ⟨d, hd⟩ := hA (k + 1 + N)
    have hle : k + N ≤ k + 1 + N := by omega
    have hw : (d - c) * X (k + 1 + N) ∈ I ^ (k + N) := by
      have e : (d - c) * X (k + 1 + N) = -(Y (k + 1 + N) - d * X (k + 1 + N)) +
          (Y (k + 1 + N) - Y (k + N)) + (Y (k + N) - c * X (k + N)) +
          c * -(X (k + 1 + N) - X (k + N)) := by noncomm_ring
      rw [e]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ (Ideal.pow_le_pow_right hle hd)) (hYc _ _ hle)) hc)
        (Ideal.mul_mem_left _ c (Submodule.neg_mem _ (hXc _ _ hle)))
    rw [Ideal.IsTwoSided.pow_add] at hw
    obtain ⟨z, hz, hze⟩ := hkey k (k + 1 + N) (by omega) _ hw
    rw [mul_assoc, hXe] at hze
    refine ⟨c + z, ?_, by rwa [add_sub_cancel_left]⟩
    rw [show Y (k + 1 + N) - (c + z) * X (k + 1 + N) = Y (k + 1 + N) - d * X (k + 1 + N) by
      rw [add_mul, ← hze]; noncomm_ring]
    exact hd
  obtain ⟨c₀, hc₀⟩ := hA (0 + N)
  choose nxt hnxt1 hnxt2 using step
  let seq : (k : ℕ) → {c : R // Y (k + N) - c * X (k + N) ∈ I ^ (k + N)} :=
    fun k ↦ Nat.rec ⟨c₀, hc₀⟩ (fun k c ↦ ⟨nxt k c.val c.property, hnxt1 k c.val c.property⟩) k
  have hC : ∀ k, (seq (k + 1)).val - (seq k).val ∈ I ^ k := fun k ↦ hnxt2 k _ _
  refine ⟨ofCauchy I (fun k ↦ (seq k).val) (cauchy_of_succ I hC), ext fun n ↦ ?_⟩
  rw [val_mul, hY, hX]
  change _ = Ideal.Quotient.mk _ (seq n).val * _
  rw [← map_mul, mk_eq_mk_iff]
  have e : Y n - (seq n).val * X n = -(Y (n + N) - Y n) + (Y (n + N) - (seq n).val * X (n + N)) +
      (seq n).val * (X (n + N) - X n) := by noncomm_ring
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ (hYc _ _ (by omega)))
    (Ideal.pow_le_pow_right (by omega) (seq n).property))
    (Ideal.mul_mem_left _ _ (hXc _ _ (by omega)))

variable (I)

/-- **Comparability in the completion.**  If `e₀` is idempotent with `R e₀` uniserial, then any
`x, y ∈ R̂ ê₀` satisfy `y ∈ R̂ x` or `x ∈ R̂ y`. -/
theorem comparable {e₀ : R} (he₀ : IsIdempotentElem e₀)
    (hchain : ∀ J K : Ideal R, J ≤ Ideal.span {e₀} → K ≤ Ideal.span {e₀} → J ≤ K ∨ K ≤ J)
    (x y : NCAdicCompletion I R) (hx : x * ofRingHom I e₀ = x) (hy : y * ofRingHom I e₀ = y) :
    (∃ c, y = c * x) ∨ ∃ c, x = c * y := by
  obtain ⟨X, hX, hXc, hXe⟩ := exists_lift I he₀ x hx
  obtain ⟨Y, hY, hYc, hYe⟩ := exists_lift I he₀ y hy
  by_cases hA : ∀ n, ∃ c, Y n - c * X n ∈ I ^ n
  · exact Or.inl (exists_eq_mul hchain hX hY hXc hYc hXe hA)
  by_cases hB : ∀ n, ∃ c, X n - c * Y n ∈ I ^ n
  · exact Or.inr (exists_eq_mul hchain hY hX hYc hXc hYe hB)
  exfalso
  push Not at hA hB
  obtain ⟨n₁, hn₁⟩ := hA
  obtain ⟨n₂, hn₂⟩ := hB
  set m := max n₁ n₂
  have hle : ∀ Z : ℕ → R, (∀ n, Z n * e₀ = Z n) → Ideal.span {Z m} ≤ Ideal.span {e₀} :=
    fun Z hZ ↦ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨Z m, hZ m⟩)
  rcases hchain _ _ (hle X hXe) (hle Y hYe) with h | h
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self (X m)))
    refine hn₂ c ?_
    rw [show X n₂ - c * Y n₂ = -(X m - X n₂) + c * (Y m - Y n₂) by rw [← hc]; noncomm_ring]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (hXc _ _ (le_max_right _ _)))
      (Ideal.mul_mem_left _ c (hYc _ _ (le_max_right _ _)))
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self (Y m)))
    refine hn₁ c ?_
    rw [show Y n₁ - c * X n₁ = -(Y m - Y n₁) + c * (X m - X n₁) by rw [← hc]; noncomm_ring]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (hYc _ _ (le_max_left _ _)))
      (Ideal.mul_mem_left _ c (hXc _ _ (le_max_left _ _)))

/-- Comparability of elements of a left ideal `E` under left divisibility gives comparability of
the left ideals inside `E`. -/
theorem chain_of_elements {S : Type*} [Ring S] (E : Ideal S)
    (h : ∀ a ∈ E, ∀ b ∈ E, (∃ c, b = c * a) ∨ ∃ c, a = c * b) :
    ∀ J K : Ideal S, J ≤ E → K ≤ E → J ≤ K ∨ K ≤ J := by
  intro J K hJ hK
  by_contra hc
  push Not at hc
  obtain ⟨a, haJ, haK⟩ := Set.not_subset.mp hc.1
  obtain ⟨b, hbK, hbJ⟩ := Set.not_subset.mp hc.2
  rcases h a (hJ haJ) b (hK hbK) with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact hbJ (J.mul_mem_left c haJ)
  · exact haK (K.mul_mem_left c hbK)

end Chain

end NCAdicCompletion
