/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIMatrixRegev
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.Annihilators.Singular
public import Mathlib.Data.List.ChainOfFn

/-! # Semiprime PI rings are nonsingular, without central polynomials

**Theorem** (`P51.isLeftNonsingular_of_P11_of_P51`).  A semiprime ring satisfying a monic
polynomial identity has zero left singular ideal (and, by symmetry, zero right singular ideal).

The route is L. H. Rowen, *Polynomial Identities in Ring Theory*, Academic Press (1980),
Appendix B (the theory of `∀∃`-elementary conditions, after Drazin), which needs no central
polynomials:

1. **Absolute `(t,t)`-elementarity** (`P51.prod_eq_zero_of_descent`).  Write the identity as a
   multilinear `∑_σ c_σ x_{σ0}⋯x_{σ(d-1)}` with `c_1 = 1` (`P51.Regev.exists_perm_identity`).  If
   `V j * V k = 0` whenever `k < j`, every non-identity permutation has a descent, so its monomial
   vanishes, and the identity forces `V 0 ⋯ V (d-1) = 0`.
2. **Rowen, Prop. B.11 with `V = {a}`** (`P51.mul_pow_eq_zero_of_mul_pow_succ_eq_zero`).  In a
   semiprime ring with such an identity of degree `d`, `l(a^{d+1}) = l(a^d)`: for `y a^{d+1} = 0`
   put `z = y a^d` and `V j = a^{d-j} s_j y a^{j+1}`; step 1 gives `a^d s_0 z s_1 z ⋯ s_{d-1} z =
     0`,
   hence `z s_0 z ⋯ s_{d-1} z = 0` for all `s`, and semiprimeness peels this down to `z = 0`
   (`P11.eq_zero_of_sandwich`).
3. **Rowen, Thm. B.13(ii)** (`P51.pow_eq_zero_of_isEssential`).  If `l(a)` is essential and
   `a^d ≠ 0`, some `r a^d ≠ 0` lies in `l(a)`, i.e. `r a^{d+1} = 0`, contradicting step 2.  So the
   singular ideal is nil of bounded index `d`.
4. **Klein's lemma** (L. H. Rowen, *Ring Theory* I, Academic Press (1988), Prop. 2.6.26(i);
   `P11.eq_zero_of_forall_pow_eq_zero`).  In a semiprime ring a left ideal that is nil of bounded
   index is zero.
-/

@[expose] public section



namespace DartLean

variable {R : Type*} [Ring R]

/-! ### Generic helpers -/

/-- `(a w)^(k+1) = a (w a)^k w`. -/
theorem mul_pow_succ_eq_mul_pow_mul (a w : R) (k : ℕ) :
    (a * w) ^ (k + 1) = a * (w * a) ^ k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

/-- If `b a = 0` then `(a+b)^(n+1) = a (a+b)^n + b^(n+1)`. -/
theorem add_pow_succ_of_mul_eq_zero {a b : R} (hba : b * a = 0) (n : ℕ) :
    (a + b) ^ (n + 1) = a * (a + b) ^ n + b ^ (n + 1) := by
  have hb : ∀ k : ℕ, b * (a + b) ^ k = b ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_add, pow_succ b k, mul_assoc (b ^ k) b a, hba, mul_zero,
        zero_add, ← pow_succ, ← pow_succ]
  rw [pow_succ', add_mul, hb]

/-- A list whose product is nonzero has every adjacent product nonzero. -/
theorem List.isChain_mul_ne_zero_of_prod_ne_zero :
    ∀ {l : List R}, l.prod ≠ 0 → l.IsChain (fun x y => x * y ≠ 0)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons]
    refine ⟨fun hab => h ?_, List.isChain_mul_ne_zero_of_prod_ne_zero fun h' => h ?_⟩
    · rw [List.prod_cons, List.prod_cons, ← mul_assoc, hab, zero_mul]
    · rw [List.prod_cons, h', mul_zero]

/-! ### Semiprime rings -/

namespace P11

/-- **Sandwich lemma.**  In a semiprime ring, if `z s₀ z s₁ z ⋯ s_{n-1} z = 0` for all choices of
the `sᵢ`, then `z = 0`. -/
theorem eq_zero_of_sandwich (hR : P11 R) {z : R} :
    ∀ n : ℕ, (∀ s : ℕ → R, z * (List.ofFn fun j : Fin n => s j * z).prod = 0) → z = 0
  | 0, h => by simpa using h fun _ => 0
  | n + 1, h => by
    refine eq_zero_of_sandwich hR n fun s => hR _ fun r => ?_
    -- `w r w = (z ∏_{j<n} s_j z · r z) ∏_{j<n} s_j z`
    set s' : ℕ → R := fun j => if j < n then s j else r
    have hpre : (List.ofFn fun j : Fin n => s' j * z) = List.ofFn fun j : Fin n => s j * z :=
      List.ofFn_inj.mpr (funext fun j => by simp [s', j.isLt])
    have := h s'
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at this
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ite_false, s'] at this
    rw [show (List.ofFn fun j : Fin n => (if (j : ℕ) < n then s j else r) * z) =
      List.ofFn fun j : Fin n => s j * z from hpre] at this
    calc z * (List.ofFn fun j : Fin n => s j * z).prod * r *
          (z * (List.ofFn fun j : Fin n => s j * z).prod)
        = z * ((List.ofFn fun j : Fin n => s j * z).prod * (r * z)) *
          (List.ofFn fun j : Fin n => s j * z).prod := by simp only [mul_assoc]
      _ = 0 := by rw [this, zero_mul]

/-- **Klein's lemma** (L. H. Rowen, *Ring Theory* I, Prop. 2.6.26(i)).  In a semiprime ring, a
left ideal `L` with `a ^ n = 0` for every `a ∈ L` is zero. -/
theorem eq_zero_of_forall_pow_eq_zero (hR : P11 R) (L : Submodule R R) :
    ∀ n : ℕ, (∀ a ∈ L, a ^ (n + 1) = 0) → ∀ a ∈ L, a = 0
  | 0, h => fun a ha => by simpa using h a ha
  | n + 1, h => by
    refine eq_zero_of_forall_pow_eq_zero hR L n fun a ha => hR _ fun r => ?_
    -- `c = a^(n+1)`, `b = r c ∈ L`, `x = a + b ∈ L`, `b a = 0`.
    set c := a ^ (n + 1) with hc
    set b := r * c with hb
    have hbL : b ∈ L := by
      rw [hb, hc, pow_succ]
      exact L.smul_mem r (by simpa [smul_eq_mul, ← mul_assoc] using L.smul_mem (a ^ n) ha)
    have hba : b * a = 0 := by rw [hb, mul_assoc, hc, ← pow_succ, h a ha, mul_zero]
    have hxL : a + b ∈ L := L.add_mem ha hbL
    -- the key factorization: `a^(n+1-j) x^(j+1) = (1 + a w) (c b)` for `j ≤ n`
    have key : ∀ j ≤ n, ∃ w : R,
        a ^ (n + 1 - j) * (a + b) ^ (j + 1) = (1 + a * w) * (c * b) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨0, ?_⟩
        rw [Nat.sub_zero, zero_add, pow_one, mul_add, ← pow_succ, h a ha, zero_add, mul_zero,
          add_zero, one_mul]
      | succ j ih =>
        intro hj
        obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hj)
        refine ⟨w + a ^ (n - j - 1) * b ^ j * r, ?_⟩
        have e1 : n + 1 - (j + 1) = (n - j - 1) + 1 := by omega
        have e2 : n + 1 - j = (n - j - 1) + 1 + 1 := by omega
        have hb2 : b ^ (j + 1 + 1) = b ^ j * r * (c * b) := by
          rw [pow_succ, pow_succ, hb]
          simp only [mul_assoc]
        rw [add_pow_succ_of_mul_eq_zero hba (j + 1), mul_add, e1, ← mul_assoc, ← pow_succ,
          ← e2, hw, hb2, pow_succ' a (n - j - 1)]
        simp only [mul_add, add_mul, one_mul, mul_assoc]
        abel
    obtain ⟨w, hw⟩ := key n le_rfl
    have hzero : a ^ (n + 1 - n) * (a + b) ^ (n + 1) = 0 := by
      rw [show n + 1 - n = 1 by omega, pow_one]
      have := add_pow_succ_of_mul_eq_zero hba (n + 1)
      rw [h _ hxL, h _ hbL, add_zero] at this
      exact this.symm
    have hunit : IsUnit (1 + a * w) := by
      refine _root_.IsNilpotent.isUnit_one_add ⟨n + 3, ?_⟩
      rw [mul_pow_succ_eq_mul_pow_mul, h (w * a) (L.smul_mem w ha), mul_zero, zero_mul]
    -- `c r c = c b = 0`
    have hcb : c * b = 0 := (hunit.mul_right_eq_zero).mp (hw ▸ hzero)
    rw [hb, ← mul_assoc] at hcb
    exact hcb

end P11

/-! ### PI rings -/

namespace P51

open Regev

/-- **Absolute `(d,d)`-elementarity** (Rowen, *PI*, App. B, remark after Def. B.1).  For a
multilinear identity `∑_σ c_σ x_{σ0}⋯x_{σ(d-1)}` with `c_1 = 1`: if `V j * V k = 0` whenever
`k < j`, then `V 0 ⋯ V (d-1) = 0`. -/
theorem prod_eq_zero_of_descent {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} (hc : c 1 = 1)
    (hid : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {V : Fin d → R} (hV : ∀ j k : Fin d, k < j → V j * V k = 0) :
    (List.ofFn V).prod = 0 := by
  classical
  have hσ : ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 → (List.ofFn fun i => V (σ i)).prod = 0 := by
    intro σ hσ1
    by_contra hne
    have hch := List.isChain_mul_ne_zero_of_prod_ne_zero hne
    apply hσ1
    -- adjacent values increase, so `σ` is strictly monotone, hence the identity
    have hmono : StrictMono σ := by
      rcases d with _ | d
      · exact fun i => i.elim0
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [List.isChain_ofFn] at hch
      have := hch i (by simp)
      rcases lt_or_gt_of_ne (σ.injective.ne (show i.castSucc < i.succ from
        Fin.castSucc_lt_succ).ne) with h' | h'
      · exact h'
      · exact absurd (hV _ _ h') this
    exact Equiv.ext fun i => by simpa using congrFun hmono.eq_id i
  have := hid V
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ h => by rw [hσ σ h, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h), hc, one_smul] at this
  simpa using this

/-- The telescoped product behind Rowen's Prop. B.11: with `V j = a^{d-j} s_j y a^{j+1}` and
`z = y a^d`, `(V 0 ⋯ V (m-1)) a^{d-m} = a^d (s_0 z) ⋯ (s_{m-1} z)` for `m ≤ d`. -/
theorem prod_telescope (a y : R) (s : ℕ → R) (d : ℕ) :
    ∀ m ≤ d, (List.ofFn fun j : Fin m => a ^ (d - j) * s j * y * a ^ ((j : ℕ) + 1)).prod *
      a ^ (d - m) = a ^ d * (List.ofFn fun j : Fin m => s j * (y * a ^ d)).prod
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := prod_telescope a y s d m (Nat.le_of_succ_le hm)
    have e : d - m = (d - (m + 1)) + 1 := by omega
    calc _ = (List.ofFn fun j : Fin m => a ^ (d - j) * s j * y * a ^ ((j : ℕ) + 1)).prod *
          a ^ (d - m) * (s m * (y * (a ^ (m + 1) * a ^ (d - (m + 1))))) := by
          simp only [mul_assoc]
      _ = _ := by rw [ih, ← pow_add, Nat.add_sub_cancel' hm]; simp only [mul_assoc]

/-- **Rowen, *PI*, Prop. B.11 for `V = {a}`.**  In a semiprime ring satisfying a multilinear
identity of degree `d` with coefficient `1`, `y a^{d+1} = 0` forces `y a^d = 0`. -/
theorem mul_pow_eq_zero_of_mul_pow_succ_eq_zero (hR : P11 R) {d : ℕ}
    {c : Equiv.Perm (Fin d) → ℤ} (hc : c 1 = 1)
    (hid : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {a y : R} (hy : y * a ^ (d + 1) = 0) : y * a ^ d = 0 := by
  refine P11.eq_zero_of_sandwich hR d fun s => ?_
  have hV := prod_eq_zero_of_descent hc hid
    (V := fun j : Fin d => a ^ (d - j) * s j * y * a ^ ((j : ℕ) + 1)) fun j k hkj => by
      -- `y a^{j+1} a^{d-k} = y a^{d+1} a^{j-k}`
      have hjk : (j : ℕ) + 1 + (d - k) = (d + 1) + ((j : ℕ) - k) := by
        have := k.isLt; have : (k : ℕ) < j := hkj; omega
      have : y * a ^ ((j : ℕ) + 1) * a ^ (d - (k : ℕ)) = 0 := by
        rw [mul_assoc, ← pow_add, hjk, pow_add, ← mul_assoc, hy, zero_mul]
      calc a ^ (d - (j : ℕ)) * s j * y * a ^ ((j : ℕ) + 1) *
            (a ^ (d - (k : ℕ)) * s k * y * a ^ ((k : ℕ) + 1))
          = a ^ (d - (j : ℕ)) * s j * (y * a ^ ((j : ℕ) + 1) * a ^ (d - (k : ℕ))) *
            (s k * y * a ^ ((k : ℕ) + 1)) := by simp only [mul_assoc]
        _ = 0 := by rw [this, mul_zero, zero_mul]
  have ht := prod_telescope a y s d d le_rfl
  rw [hV, zero_mul] at ht
  -- left-multiply `a^d ∏ (s_j z) = 0` by `y`
  calc y * a ^ d * (List.ofFn fun j : Fin d => s j * (y * a ^ d)).prod
      = y * (a ^ d * (List.ofFn fun j : Fin d => s j * (y * a ^ d)).prod) := mul_assoc _ _ _
    _ = 0 := by rw [← ht, mul_zero]

/-- **Rowen, *PI*, Thm. B.13(ii), first half.**  Under the hypotheses of
`mul_pow_eq_zero_of_mul_pow_succ_eq_zero`, every element with essential left annihilator
satisfies `a ^ d = 0`. -/
theorem pow_eq_zero_of_isEssential (hR : P11 R) {d : ℕ}
    {c : Equiv.Perm (Fin d) → ℤ} (hc : c 1 = 1)
    (hid : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {a : R} (ha : IsEssential (leftAnnihilator {a})) : a ^ d = 0 := by
  by_contra hne
  -- `R a^d ∩ l(a) ≠ 0`
  have hspan : Ideal.span {a ^ d} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ha _ hspan)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hx).2
  have hra : r * a ^ (d + 1) = 0 := by
    have := (Submodule.mem_inf.mp hx).1
    rw [mem_leftAnnihilator_singleton] at this
    rw [pow_succ, ← mul_assoc, this]
  exact hx0 (mul_pow_eq_zero_of_mul_pow_succ_eq_zero hR hc hid hra)

/-- **A semiprime PI ring is left nonsingular** (Rowen, *PI*, Thm. B.13(ii) + Klein's lemma). -/
theorem isLeftNonsingular_of_P11_of_P51 (hR : P11 R) (hPI : P51 R) : IsLeftNonsingular R := by
  obtain ⟨d, c, hc, hid⟩ := exists_perm_identity hPI
  intro z hz
  refine P11.eq_zero_of_forall_pow_eq_zero hR (singularSubmodule R R) d (fun a ha => ?_) z
    (mem_singularSubmodule_self.mpr hz)
  rw [pow_succ, pow_eq_zero_of_isEssential hR hc hid (mem_singularSubmodule_self.mp ha),
    zero_mul]

end P51

end DartLean
