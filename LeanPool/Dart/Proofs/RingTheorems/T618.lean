/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P149.Def
public import LeanPool.Dart.Proofs.Injectivity.FaithMixed
public import LeanPool.Dart.Proofs.Injectivity.PInjectiveArtinian

/-! # `T618` — a countable one-sided self-injective ring is quasi-Frobenius

DART `LOG_000618`: *"ring is countable AND ring is self-injective on the right ===> ring is
quasi-Frobenius"* (`CITE_000215`: Lawrence 1977, Theorem 6, p. 219).

## Source

J. Lawrence, *A countable self-injective ring is quasi-Frobenius*, Proc. Amer. Math. Soc. **65**
(1977), no. 2, 217–220, **Theorem 6** (p. 219, whose proof reduces everything to "a countable
right self-injective ring is quasi-Frobenius"), via **Theorem 1** (Faith: right self-injective +
DCC on left annihilators ⟹ QF, p. 217) and **Theorem 4** (p. 218: in a right self-injective ring
a well-ordered descending chain of left annihilators has cardinality `< |R|`).  Theorem 4 was
corrected in J. Lawrence, *Erratum to "A countable self-injective ring is quasi-Frobenius"*,
Proc. Amer. Math. Soc. **73** (1979), no. 1, 140 (it needs `|R|` to be a *regular* cardinal);
`ℵ₀` is regular, so the countable case used here is unaffected.  This is DaRT's `THM_000010`
("Lawrence's theorem on self-injective rings").

## The proof, mirrored to this repo's left-handed convention

Lawrence works with **right** self-injectivity; the file proves the left-handed mirror
(`P19_of_countable_of_injective`) and transports.

1. **Lawrence's Theorem 4 for `|R| = ℵ₀`** (`Lawrence.P89_left_of_countable_of_injective`): a
   countable left self-injective ring has ACC on left annihilators (equivalently DCC on right
   annihilators — Lawrence's mirrored conclusion).  Given a strictly ascending chain
   `f 0 ⊊ f 1 ⊊ ⋯` of left annihilators and an enumeration `a 0, a 1, …` of `R`, one builds
   indices `k n` and elements `e n`, `b n` with `b n ∈ f (k (n+1))`, `b n e (n+1) ≠ b n a n`, and
   `x e m = x e n` for `x ∈ f (k n)`, `n ≤ m` (`Lawrence.exists_step`: correct `e` by an element of
   the right annihilator of `f k` that is not in the right annihilator of `⋃ f`, which exists by
   strictness).  Then `x ↦ x e n` (for `x ∈ f (k n)`) is a well-defined left-linear map on the
   left ideal `⋃ₙ f (k n)`, and it is right multiplication by no `a m` — against Baer's criterion.
   Because the chain has length `ω`, no limit stage occurs and Lawrence's transfinite induction
   collapses to a plain recursion; self-injectivity is used exactly once, at the end.
2. Instead of Faith's Theorem 1 we finish with results already in the tree: left self-injective ⟹
   left P-injective (`pInjective_of_injective`), Rutter's theorem (left P-injective + ACC on left
   annihilators ⟹ right Artinian, `isArtinianRing_op_of_pInjective`, N&Y Prop. 5.15), and Faith's
   mixed-handed theorem (right Noetherian + left self-injective ⟹ left Noetherian,
   `isNoetherianRing_of_isNoetherianRing_op_of_injective`, Lam (15.1)).  That is `P19`.

## Sharpness

* `P149` and `P19` are both symmetric, so the rule holds with self-injectivity on **either**
  side: `T618` (right, DaRT side code `3`) and `T618_left` (side `2`).
* Not an iff (finite fields are QF; so is every Artinian self-injective ring of any cardinality,
  e.g. `M₂(ℝ)`), and neither hypothesis can be dropped: `∏ₙ 𝔽₂` is self-injective, uncountable and
  not QF; `ℤ` is countable and not self-injective.
* The proof uses self-injectivity only for a **countably generated** left ideal (the left ideal
  `⋃ₙ f (k n)` is countable), so "left ℵ₀-injective" would suffice — not a DaRT property.
* By-product: `Lawrence.P89_left_of_countable_of_injective` is the mixed rule
  "countable ∧ left self-injective ⟹ left ACC on annihilators" (`PROP_000089`); it is implied by
  this rule together with QF ⟹ Noetherian ⟹ ACC on annihilators. -/

@[expose] public section

universe u

namespace DartLean



namespace Lawrence

variable {R : Type u} [Ring R]

/-- One step of Lawrence's construction.  Given a strictly ascending chain `f` of left
annihilators, a stage `k`, the current element `e` and the target `a`, there is a correction `c`
killed on the right by `f k`, and a witness `b` in a later stage `f k'`, with
`b (e + c) ≠ b a`. -/
theorem exists_step (f : ℕ → Set R)
    (hann : ∀ n, ∃ X : Set R, f n = {a : R | ∀ x ∈ X, a * x = 0})
    (hmono : Monotone f) (hstrict : ∀ n, ¬ f (n + 1) ⊆ f n) (k : ℕ) (e a : R) :
    ∃ (c b : R) (k' : ℕ), k ≤ k' ∧ (∀ x ∈ f k, x * c = 0) ∧ b ∈ f k' ∧
      b * (e + c) ≠ b * a := by
  by_cases h : ∃ j, ∃ b ∈ f j, b * (e - a) ≠ 0
  · obtain ⟨j, b, hb, hne⟩ := h
    refine ⟨0, b, max k j, le_max_left _ _, fun x _ => mul_zero x,
      hmono (le_max_right _ _) hb, ?_⟩
    rw [add_zero]
    intro heq
    exact hne (by rw [mul_sub, heq, sub_self])
  · push Not at h
    have hex : ∃ c, (∀ x ∈ f k, x * c = 0) ∧ ∃ j, ∃ b ∈ f j, b * c ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hstrict k
      intro z hz
      obtain ⟨X, hX⟩ := hann k
      have hmem : ∀ x ∈ X, z * x = 0 := by
        intro x hx
        refine hc x (fun w hw => ?_) (k + 1) z hz
        rw [hX] at hw
        exact hw x hx
      rw [hX]
      exact hmem
    obtain ⟨c, hc, j, b, hb, hne⟩ := hex
    refine ⟨c, b, max k j, le_max_left _ _, hc, hmono (le_max_right _ _) hb, ?_⟩
    intro heq
    apply hne
    have h1 := h j b hb
    calc b * c = b * (e + c) - b * a - b * (e - a) := by noncomm_ring
      _ = 0 := by rw [heq, h1, sub_self, sub_zero]

/-- The recursion driving Lawrence's construction. -/
noncomputable def seq (step : ℕ → ℕ × R → ℕ × R) : ℕ → ℕ × R
  | 0 => (0, 0)
  | n + 1 => step n (seq step n)

/-- **Lawrence's Theorem 4 in the countable case**, mirrored: a countable left self-injective
ring has the ACC on left annihilators (`PROP_000089` on the left).  J. Lawrence, *A countable
self-injective ring is quasi-Frobenius*, Proc. AMS 65 (1977), Theorem 4, p. 218 (corrected in the
1979 erratum, Proc. AMS 73, p. 140; the correction — `|R|` regular — is automatic for `ℵ₀`). -/
theorem P89_left_of_countable_of_injective [Countable R] (hinj : Module.Injective R R) :
    P89.left R := by
  intro f hann hsucc
  by_contra hcon
  push Not at hcon
  have hmono : Monotone f := monotone_nat_of_le_succ hsucc
  choose C B K hK hC hB hne using exists_step f hann hmono hcon
  obtain ⟨a, ha⟩ := exists_surjective_nat R
  let st : ℕ → ℕ × R :=
    seq fun n s => (K s.1 s.2 (a n), s.2 + C s.1 s.2 (a n))
  let k : ℕ → ℕ := fun n => (st n).1
  let e : ℕ → R := fun n => (st n).2
  let b : ℕ → R := fun n => B (k n) (e n) (a n)
  have hk : ∀ n, k (n + 1) = K (k n) (e n) (a n) := fun n => rfl
  have he : ∀ n, e (n + 1) = e n + C (k n) (e n) (a n) := fun n => rfl
  have hkmono : Monotone k := monotone_nat_of_le_succ fun n => by
    rw [hk]; exact hK _ _ _
  -- each `f j` is a left ideal
  have hzero : ∀ j, (0 : R) ∈ f j := fun j => by
    obtain ⟨X, hX⟩ := hann j
    rw [hX]; intro x _; exact zero_mul x
  have hadd : ∀ j x y, x ∈ f j → y ∈ f j → x + y ∈ f j := fun j x y hx hy => by
    obtain ⟨X, hX⟩ := hann j
    rw [hX] at hx hy ⊢
    intro z hz
    rw [add_mul, hx z hz, hy z hz, add_zero]
  have hsmul : ∀ j (c x : R), x ∈ f j → c * x ∈ f j := fun j c x hx => by
    obtain ⟨X, hX⟩ := hann j
    rw [hX] at hx ⊢
    intro z hz
    rw [mul_assoc, hx z hz, mul_zero]
  have hmem : ∀ {n m : ℕ} {x : R}, n ≤ m → x ∈ f (k n) → x ∈ f (k m) :=
    fun hnm hx => hmono (hkmono hnm) hx
  -- stability of the `e n` on the earlier stages
  have hstab : ∀ n m, n ≤ m → ∀ x ∈ f (k n), x * e m = x * e n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro x _; rfl
    | succ m hnm ih =>
      intro x hx
      rw [he, mul_add, hC _ _ _ x (hmem hnm hx), add_zero, ih x hx]
  have hstab' : ∀ n m x, x ∈ f (k n) → x ∈ f (k m) → x * e n = x * e m := by
    intro n m x hn hm
    rw [← hstab n (max n m) (le_max_left _ _) x hn,
      hstab m (max n m) (le_max_right _ _) x hm]
  -- the left ideal `⋃ₙ f (k n)`
  let I : Ideal R :=
    { carrier := {x | ∃ n, x ∈ f (k n)}
      zero_mem' := ⟨0, hzero _⟩
      add_mem' := by
        rintro x y ⟨n, hx⟩ ⟨m, hy⟩
        exact ⟨max n m, hadd _ _ _ (hmem (le_max_left _ _) hx) (hmem (le_max_right _ _) hy)⟩
      smul_mem' := by
        rintro c x ⟨n, hx⟩
        exact ⟨n, hsmul _ c x hx⟩ }
  let idx : I → ℕ := fun x => Classical.choose x.property
  have hidx : ∀ x : I, (x : R) ∈ f (k (idx x)) := fun x => Classical.choose_spec x.property
  let φ : I →ₗ[R] R :=
    { toFun := fun x => (x : R) * e (idx x)
      map_add' := by
        intro x y
        set N := max (idx x) (idx y)
        have hx : (x : R) ∈ f (k N) := hmem (le_max_left _ _) (hidx x)
        have hy : (y : R) ∈ f (k N) := hmem (le_max_right _ _) (hidx y)
        have hxy : ((x + y : I) : R) ∈ f (k N) := hadd _ _ _ hx hy
        change ((x + y : I) : R) * e (idx (x + y)) = (x : R) * e (idx x) + (y : R) * e (idx y)
        rw [hstab' _ N _ (hidx (x + y)) hxy, hstab' (idx x) N _ (hidx x) hx,
          hstab' (idx y) N _ (hidx y) hy, Submodule.coe_add, add_mul]
      map_smul' := by
        intro c x
        have hcx : ((c • x : I) : R) ∈ f (k (idx x)) := hsmul _ c _ (hidx x)
        change ((c • x : I) : R) * e (idx (c • x)) = c • ((x : R) * e (idx x))
        rw [hstab' _ (idx x) _ (hidx (c • x)) hcx, Submodule.coe_smul, smul_eq_mul,
          smul_eq_mul, mul_assoc] }
  have hφ : ∀ (n : ℕ) (x : R) (hx : x ∈ f (k n)), φ ⟨x, ⟨n, hx⟩⟩ = x * e n := by
    intro n x hx
    exact hstab' _ n x (hidx ⟨x, ⟨n, hx⟩⟩) hx
  obtain ⟨g, hg⟩ := Module.Baer.of_injective hinj I φ
  obtain ⟨m, hm⟩ := ha (g 1)
  have hbm : b m ∈ f (k (m + 1)) := by rw [hk]; exact hB _ _ _
  have h1 : g (b m) = b m * g 1 := by
    simpa [smul_eq_mul] using g.map_smul (b m) 1
  have h2 : g (b m) = b m * e (m + 1) := by
    rw [hg (b m) ⟨m + 1, hbm⟩, hφ (m + 1) (b m) hbm]
  have h3 : b m * e (m + 1) = b m * a m := by rw [hm]; exact h2.symm.trans h1
  exact hne (k m) (e m) (a m) (by rw [← he]; exact h3)

/-- **A countable left self-injective ring is quasi-Frobenius** — Lawrence's theorem mirrored to
the left.  ACC on left annihilators (`P89_left_of_countable_of_injective`) + left P-injectivity
give right Artinian (Rutter), and Faith's mixed-handed theorem upgrades right Noetherian + left
self-injective to left Noetherian. -/
theorem P19_of_countable_of_injective [Countable R] (hinj : P80.left R) : P19 R := by
  have hacc : P89.left R := P89_left_of_countable_of_injective hinj
  have : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_op_of_pInjective hacc (pInjective_of_injective hinj)
  exact ⟨isNoetherianRing_of_isNoetherianRing_op_of_injective inferInstance hinj, hinj⟩

end Lawrence

variable {R : Type u} [Ring R]

/-- DART `LOG_000618` (side code `3`): *countable ∧ right self-injective ⟹ quasi-Frobenius*.
J. Lawrence, Proc. AMS 65 (1977), Theorem 6, p. 219.  See the module docstring. -/
@[dart_ring_theorem]
theorem T618 : P149 R ∧ P80.right R → P19 R := by
  rintro ⟨hc, hinj⟩
  have : Countable Rᵐᵒᵖ := P149.symmetric hc
  exact (SymmetricRingProperty.symmetric_iff' R P19).mpr
    (Lawrence.P19_of_countable_of_injective hinj)

/-- The side-`2` mirror of `T618`: *countable ∧ left self-injective ⟹ quasi-Frobenius*. -/
theorem T618_left : P149 R ∧ P80.left R → P19 R := by
  rintro ⟨hc, hinj⟩
  have : Countable R := hc
  exact Lawrence.P19_of_countable_of_injective hinj

end DartLean
