/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.Distributive.ChainRing

/-! # Database of Ring Theory logic entry 000414 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000414`: *"ring is Bezout on the right AND ring is local `<==>` ring is uniserial
ring on the right."*

**Handedness.** `P67` (Bezout) and `P76` (uniserial, i.e. the ideals are linearly ordered) are
plain `RingProperty`s carrying DART side code `3` ("on the right"); per this repo's left-handed
convention they appear as `.left`, so `P76.left R` is the statement that the *left* ideals of `R`
form a chain and `P67.left R` is `IsBezout R` for left ideals. `P23` (local) is symmetric.

**Extra hypothesis (discrepancy with DART).** `[Nontrivial R]` is required. The zero ring
vacuously satisfies `P76` (all ideals are equal) and is Bezout, but it is *not* local
(`IsLocalRing` includes `Nontrivial`), so the `←` direction of DART's equivalence is false for
`R = 0` as literally stated. With `Nontrivial` both directions hold.

**Proof (`→`).** Let `a, b : R`. `span {a, b}` is finitely generated, hence `= span {d}` with
`a = x * d`, `b = y * d` and `d = u * a + v * b`. Then `(1 - (u*x + v*y)) * d = 0`. Locality
splits `1 = (u*x + v*y) + (1 - (u*x + v*y))`: if the second summand is a unit then `d = 0` and
`span {a} = ⊥`; otherwise `u*x + v*y` is a unit, and in a local ring a unit sum has a unit
summand. If `u*x` is a unit with `s * (u*x) = 1` then `d = (s*u) * a`, so `span {b} ≤ span {a}`;
symmetrically for `v*y`. Comparability of principal ideals upgrades to comparability of arbitrary
ideals: if `I ≰ J`, pick `a ∈ I \ J`; for every `b ∈ J`, `span {a} ≤ span {b}` would put
`a ∈ J`, so `span {b} ≤ span {a} ≤ I`.

**Proof (`←`).** Ideals form a chain, so idempotents are trivial (`Re` vs `R(1-e)`), hence a
left inverse is two-sided. Given `a + b = 1`, comparability of `span {a}`, `span {b}` puts `1` in
the larger one, making that generator left-invertible, hence a unit: `R` is local. For Bezout,
induct on a finitely generated ideal with `Submodule.fg_induction`: singleton spans are
principal, and a sup of two comparable ideals is one of them. -/
@[dart_ring_theorem]
theorem T414 [Nontrivial R] : (P67.left R ∧ P23 R) ↔ P76.left R := by
  dsimp [P67, P23, P76]
  constructor
  · rintro ⟨hbez, hloc⟩
    have := hloc
    -- principal ideals are comparable
    have key : ∀ a b : R, Ideal.span {a} ≤ Ideal.span {b} ∨ Ideal.span {b} ≤ Ideal.span {a} := by
      intro a b
      have hfg : (Ideal.span ({a, b} : Set R)).FG :=
        Submodule.fg_span (Set.toFinite _)
      obtain ⟨d, hd⟩ := hbez.isPrincipal_of_FG (Ideal.span ({a, b} : Set R)) hfg
      have hda : a ∈ Submodule.span R ({d} : Set R) := by
        rw [← hd]; exact Ideal.subset_span (by simp)
      have hdb : b ∈ Submodule.span R ({d} : Set R) := by
        rw [← hd]; exact Ideal.subset_span (by simp)
      have hdmem : d ∈ Ideal.span ({a, b} : Set R) := by
        rw [hd]; exact Submodule.mem_span_singleton_self d
      obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hda
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hdb
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hdmem
      rw [smul_eq_mul] at hx hy
      rw [smul_eq_mul, smul_eq_mul] at huv
      have hkey : (1 - (u * x + v * y)) * d = 0 := by
        rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, hx, hy, huv, sub_self]
      have hsum : (u * x + v * y) + (1 - (u * x + v * y)) = 1 := by abel
      rcases hloc.isUnit_or_isUnit_of_add_one hsum with hu | hu
      · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hu' | hu'
        · right
          obtain ⟨s, hs⟩ := hu'.exists_left_inv
          have hda' : d = (s * u) * a := by
            rw [← hx, ← mul_assoc, mul_assoc s u x, hs, one_mul]
          rw [Ideal.span_le, Set.singleton_subset_iff, ← hy, hda']
          exact Submodule.mem_span_singleton.mpr ⟨y * (s * u), by rw [smul_eq_mul, mul_assoc]⟩
        · left
          obtain ⟨s, hs⟩ := hu'.exists_left_inv
          have hdb' : d = (s * v) * b := by
            rw [← hy, ← mul_assoc, mul_assoc s v y, hs, one_mul]
          rw [Ideal.span_le, Set.singleton_subset_iff, ← hx, hdb']
          exact Submodule.mem_span_singleton.mpr ⟨x * (s * v), by rw [smul_eq_mul, mul_assoc]⟩
      · left
        obtain ⟨s, hs⟩ := hu.exists_left_inv
        have hd0 : d = 0 := by
          calc d = (s * (1 - (u * x + v * y))) * d := by rw [hs, one_mul]
            _ = s * ((1 - (u * x + v * y)) * d) := by rw [mul_assoc]
            _ = 0 := by rw [hkey, mul_zero]
        have ha0 : a = 0 := by rw [hx.symm, hd0, mul_zero]
        rw [ha0]
        simp
    intro I J
    by_cases hIJ : I ≤ J
    · exact Or.inl hIJ
    · right
      obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hIJ
      intro b hb
      rcases key a b with hle | hle
      · exfalso
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hle (Submodule.mem_span_singleton_self a))
        exact haJ (hc ▸ J.smul_mem c hb)
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hle (Submodule.mem_span_singleton_self b))
        exact hc ▸ I.smul_mem c haI
  · intro h
    refine ⟨⟨?_⟩, ?_⟩
    · intro I hI
      refine Submodule.fg_induction (motive := fun N _ ↦ N.IsPrincipal)
        (fun x ↦ ⟨x, rfl⟩) ?_ I hI
      intro M₁ M₂ _ _ h₁ h₂
      rcases h M₁ M₂ with hle | hle
      · rwa [sup_eq_right.mpr hle]
      · rwa [sup_eq_left.mpr hle]
    · refine ⟨fun {a b} hab ↦ ?_⟩
      have hmem : ∀ {x y : R}, x + y = 1 → Ideal.span ({x} : Set R) ≤ Ideal.span {y} →
          IsUnit y := by
        intro x y hxy hle
        have h1 : (1 : R) ∈ Ideal.span ({y} : Set R) := by
          rw [← hxy]
          exact Ideal.add_mem _ (hle (Submodule.mem_span_singleton_self x))
            (Submodule.mem_span_singleton_self y)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
        rw [smul_eq_mul] at hc
        exact isUnit_of_mul_eq_one_of_chain (hchain := h) hc
      rcases h (Ideal.span {a}) (Ideal.span {b}) with hle | hle
      · exact Or.inr (hmem hab hle)
      · exact Or.inl (hmem (by rw [add_comm]; exact hab) hle)

end DartLean
