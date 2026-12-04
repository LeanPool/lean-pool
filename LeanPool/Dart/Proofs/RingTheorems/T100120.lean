/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.Proofs.RingProperties.P67.Meta
public import LeanPool.Dart.Proofs.Distributive.DistributiveCorner

/-! # `T100120` — a distributive exchange ring is Bezout and Abelian

**Citation** (`T100120/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Proposition 32.7 (1)⟹(2), p. 274: a right distributive exchange ring is a normal (all
idempotents central) right Bezout exchange ring.

**Scope.**  Side `0 ∧ 3 ⟹ 3 ∧ 0`; the left-handed core gives the mirror too.  The proof here avoids
Tuganbaev's passage to `R ⧸ J(R)` and Nakayama.

Proof (left-handed).  *Abelian*: for an idempotent `e` and `y = e x (1 - e)`, distributivity of
`R(e + y) ⊓ (Re ⊔ R(1 - e))` puts `e = (e + y) e` in `R(e + y)`, say `e = t (e + y)`; then
`t e = e` and `t y = 0`, so `y = e y = t e y = t y = 0`.  So `e x = e x e`, and likewise
`x e = e x e`.  *Bezout*: Stephenson's criterion gives `c` with `c y ∈ R x` and
`(1 - c) x ∈ R y`; the left exchange property gives an idempotent `e = r c` with
`1 - e = s (1 - c)`, central, and then `R x + R y = R (e x + (1 - e) y)`. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- In a left distributive ring, `e x (1 - e) = 0` for every idempotent `e`. -/
theorem idem_mul_mul_one_sub_eq_zero_of_distrib (hd : P104.left R) {e : R}
    (he : IsIdempotentElem e) (x : R) : e * x * (1 - e) = 0 := by
  dsimp [P104, RingProperty.left] at hd
  obtain ⟨y, hy⟩ : ∃ y, y = e * x * (1 - e) := ⟨_, rfl⟩
  rw [← hy]
  have hef : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hfe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have hff : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
  have hey : e * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, he.eq]
  have hye : y * e = 0 := by rw [hy, mul_assoc, hfe, mul_zero]
  have hyf : y * (1 - e) = y := by rw [hy, mul_assoc, hff]
  have htop : Ideal.span {e} ⊔ Ideal.span {1 - e} = (⊤ : Ideal R) := by
    rw [Ideal.eq_top_iff_one]
    have h := Submodule.add_mem_sup (Ideal.mem_span_singleton_self e)
      (Ideal.mem_span_singleton_self (1 - e))
    rwa [add_sub_cancel] at h
  have hmem : e + y ∈ Ideal.span {e + y} ⊓ (Ideal.span {e} ⊔ Ideal.span {1 - e}) :=
    ⟨Ideal.mem_span_singleton_self _, htop ▸ Submodule.mem_top⟩
  rw [hd] at hmem
  obtain ⟨c₁, ⟨-, hc₁⟩, c₂, ⟨hc₂C, hc₂⟩, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a₁, rfl⟩ := Ideal.mem_span_singleton'.mp hc₁
  obtain ⟨a₂, rfl⟩ := Ideal.mem_span_singleton'.mp hc₂
  -- multiplying `hsum` on the right by `e` gives `a₁ e = e`
  have h1 : a₁ * e = e := by
    have := congrArg (· * e) hsum
    simp only [add_mul, mul_assoc, he.eq, hfe, mul_zero, add_zero, hye] at this
    exact this
  have heC : e ∈ Ideal.span {e + y} := by
    have : e = (e + y) - a₂ * (1 - e) := by rw [← hsum, h1]; abel
    have h := Ideal.sub_mem _ (Ideal.mem_span_singleton_self (e + y)) hc₂C
    rwa [← this] at h
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp heC
  have hte : t * e = e := by
    have := congrArg (· * e) ht
    simp only [add_mul, mul_assoc, he.eq, hye, add_zero] at this
    exact this
  have hty : t * y = 0 := by
    have := congrArg (· * (1 - e)) ht
    simp only [add_mul, mul_assoc, hef, hyf, zero_add] at this
    exact this
  calc y = e * y := hey.symm
    _ = t * e * y := by rw [hte]
    _ = t * (e * y) := mul_assoc _ _ _
    _ = 0 := by rw [hey, hty]

/-- A left distributive ring is Abelian. -/
theorem P40_of_distrib (hd : P104.left R) : P40 R := by
  intro e he x
  have h1 := idem_mul_mul_one_sub_eq_zero_of_distrib hd he x
  have h2 := idem_mul_mul_one_sub_eq_zero_of_distrib hd he.one_sub x
  have e1 : e * x = e * x * e := by
    have : e * x * (1 - e) = e * x - e * x * e := by noncomm_ring
    rw [this, sub_eq_zero] at h1; exact h1
  have e2 : x * e = e * x * e := by
    have : (1 - e) * x * (1 - (1 - e)) = x * e - e * x * e := by
      rw [sub_sub_cancel, ← he.eq]; noncomm_ring
    rw [this, sub_eq_zero] at h2; exact h2
  rw [e1, e2]

/-- Left-handed core of `T100120`: a left distributive exchange ring is left Bezout. -/
theorem P67_left_of_exchange_of_distrib (hex : P47 R) (hd : P104.left R) : P67.left R := by
  have hab := P40_of_distrib hd
  dsimp [P104, RingProperty.left] at hd
  change IsBezout R
  refine IsBezout.of_span_pair_isPrincipal fun x y => ?_
  obtain ⟨c, hcy, hcx⟩ := exists_mul_mem_span_of_distrib hd x y
  have hsum : c + (1 - c) = 1 := by abel
  obtain ⟨r, s, he, -, hrs⟩ := P47.left_exchange_of_right hsum (hex _ _ hsum)
  obtain ⟨e, hedef⟩ : ∃ e, e = r * c := ⟨_, rfl⟩
  rw [← hedef] at he hrs
  have h1e : 1 - e = s * (1 - c) := (eq_sub_of_add_eq' hrs).symm
  have hc : ∀ z, e * z = z * e := hab e he
  have hf := he.one_sub
  have hcf : ∀ z, (1 - e) * z = z * (1 - e) := hab _ hf
  have hef : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hfe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  obtain ⟨g, hg⟩ : ∃ g, g = e * x + (1 - e) * y := ⟨_, rfl⟩
  have heg : e * g = e * x := by
    rw [hg, mul_add, ← mul_assoc, he.eq, ← mul_assoc, hef, zero_mul, add_zero]
  have hfg : (1 - e) * g = (1 - e) * y := by
    rw [hg, mul_add, ← mul_assoc, hfe, zero_mul, zero_add, ← mul_assoc, hf.eq]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hcy
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hcx
  -- `e y = (r u) x` and `(1 - e) x = (s v) y`
  have hey : e * y = r * u * x := by rw [hedef, mul_assoc, ← hu, mul_assoc]
  have hfx : (1 - e) * x = s * v * y := by rw [h1e, mul_assoc, ← hv, mul_assoc]
  have k1 : s * v * ((1 - e) * y) = (1 - e) * (s * v * y) := by
    rw [← mul_assoc, ← hcf (s * v), mul_assoc]
  have k2 : r * u * (e * x) = e * (r * u * x) := by
    rw [← mul_assoc, ← hc (r * u), mul_assoc]
  have hx : x ∈ Ideal.span {g} := by
    refine Ideal.mem_span_singleton'.mpr ⟨e + s * v * (1 - e), ?_⟩
    calc (e + s * v * (1 - e)) * g = e * g + s * v * ((1 - e) * g) := by noncomm_ring
      _ = e * x + (1 - e) * ((1 - e) * x) := by rw [heg, hfg, k1, ← hfx]
      _ = x := by rw [← mul_assoc, hf.eq, ← add_mul, add_sub_cancel, one_mul]
  have hy : y ∈ Ideal.span {g} := by
    refine Ideal.mem_span_singleton'.mpr ⟨r * u * e + (1 - e), ?_⟩
    calc (r * u * e + (1 - e)) * g = r * u * (e * g) + (1 - e) * g := by noncomm_ring
      _ = e * (e * y) + (1 - e) * y := by rw [heg, hfg, k2, ← hey]
      _ = y := by rw [← mul_assoc, he.eq, ← add_mul, add_sub_cancel, one_mul]
  refine ⟨⟨g, le_antisymm ?_ ?_⟩⟩
  · exact Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hg]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- **T100120** (DaRT side codes `0 ∧ 3 ⟹ 3 ∧ 0`): *exchange ∧ right distributive ⟹ right Bezout ∧
Abelian*. -/
@[dart_ring_theorem]
theorem T100120 : P47 R ∧ P104.right R → P67.right R ∧ P40 R := by
  rintro ⟨hex, hd⟩
  exact ⟨P67_left_of_exchange_of_distrib (R := Rᵐᵒᵖ) (P47.symmetric hex) hd,
    (P40.symmetric_iff R).mpr (P40_of_distrib (R := Rᵐᵒᵖ) hd)⟩

end DartLean
