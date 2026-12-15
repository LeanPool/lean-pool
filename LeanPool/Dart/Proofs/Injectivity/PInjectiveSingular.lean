/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.ACCAnnihilator
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # `J(R) = Z(_R R)` for a P-injective ring

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Mathematics 158 (CUP 2003),
**Theorem 5.14, p. 100**: *"If `R` is a right P-injective ring then `J = Z_r`."*  Everything here
is the left-handed mirror (this repo's `P95` is *left* P-injectivity and `singularIdeal R` is the
*left* singular ideal `Z(_R R)`), so the statement proved is `J(R) = Z(_R R)` for a left
P-injective ring.

`DartLean/Slop/Annihilators/Singular.lean` already proves this identity — Utumi's theorem — under
    the much
stronger hypothesis that `R` is left *self*-injective.  Only two of the four ingredients of that
proof actually use Baer's criterion, and both survive the weakening:

* `l(z)` essential ⟹ `1 - z` is a unit: needs only that `l(1 - z) = 0` forces `(1 - z)R = R`,
  which is `P95_iff` at `b := 1`;
* `a ∈ J(R)` ⟹ `l(a)` essential: the self-injective proof extends the inverse of `k ↦ k * a` off
  an arbitrary left ideal, which P-injectivity cannot do.  It is replaced here by
  Nicholson–Yousif **Lemma 5.1 (4)**, `r(Rb ∩ l(a)) = r(b) + aR`, which needs only the principal
  case (`exists_sub_mul_mem_rightAnnihilator`).

The pay-off is `isNilpotent_jacobson_of_pInjective`: combined with the Mewborn–Winton lemma
(`isNilpotent_of_wellFoundedGT_leftAnnihilator`, Lemma 3.29 of the same book) it makes `J(R)`
nilpotent for a left P-injective ring with ACC on left annihilators — the first step of Rutter's
theorem (Proposition 5.15), which is DART's `LOG_000417`.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

/-! ### Nicholson–Yousif Lemma 5.1 (3) ⟹ (4) -/

/-- **Nicholson–Yousif, Lemma 5.1 (4), p. 96**, mirrored: in a left P-injective ring
`r(Rb ∩ l(a)) ⊆ r(b) + aR`.

The hypothesis `hx` spells out `x ∈ r(Rb ∩ l(a))`: every element of `Rb` — i.e. every `z * b` —
that kills `a` on the right also kills `x`.  The conclusion produces the decomposition
`x = (x - a*t) + a*t` with `x - a*t ∈ r(b)`.

Proof (the book's (3) ⟹ (4), read in the mirror): `hx` says exactly `l(b*a) ⊆ l(b*x)`, so left
P-injectivity gives `b*x ∈ (b*a)R`. -/
theorem exists_sub_mul_mem_rightAnnihilator (hpi : P95.left R) (a b x : R)
    (hx : ∀ z : R, z * b * a = 0 → z * b * x = 0) :
    ∃ t : R, b * (x - a * t) = 0 := by
  obtain ⟨t, ht⟩ := (P95_iff R).mp hpi (b * a) (b * x) fun z hz => by
    have := hx z (by rw [mul_assoc]; exact hz)
    rwa [mul_assoc] at this
  exact ⟨t, by rw [mul_sub, ← mul_assoc, ← ht, sub_self]⟩

/-! ### `J(R) ⊆ Z(_R R)` -/

/-- **Nicholson–Yousif, Theorem 5.14, first half**, mirrored: in a left P-injective ring every
element of `J(R)` has essential left annihilator.

If `l(a) ⊓ K = 0` for a nonzero left ideal `K`, pick `0 ≠ b ∈ K`.  Then `Rb ∩ l(a) = 0`, so
Lemma 5.1 (4) at `x := 1` gives `t` with `b * (1 - a*t) = 0`; but `a*t ∈ J(R)` makes `1 - a*t` a
unit, so `b = 0`. -/
theorem isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective (hpi : P95.left R) {a : R}
    (ha : a ∈ Ring.jacobson R) : IsEssential (leftAnnihilator {a}) := by
  intro K hK hcon
  refine hK (eq_bot_iff.mpr fun b hb => ?_)
  -- `Rb ∩ l(a) = 0`, spelled elementwise.
  have hx : ∀ z : R, z * b * a = 0 → z * b * (1 : R) = 0 := by
    intro z hz
    have hmem : z * b ∈ leftAnnihilator {a} ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hz, K.smul_mem z hb⟩
    rw [hcon] at hmem
    rw [mul_one]
    simpa using hmem
  obtain ⟨t, ht⟩ := exists_sub_mul_mem_rightAnnihilator hpi a b 1 hx
  obtain ⟨u, hu⟩ := (isUnit_one_sub_of_mem_jacobson
    (Ideal.mul_mem_right t _ ha)).exists_right_inv
  have hb0 : b = 0 := by
    calc b = b * ((1 - a * t) * u) := by rw [hu, mul_one]
      _ = b * (1 - a * t) * u := (mul_assoc _ _ _).symm
      _ = 0 := by rw [ht, zero_mul]
  simpa using hb0

/-! ### `Z(_R R) ⊆ J(R)` -/

/-- In a left P-injective ring `1 - z` is right invertible whenever `l(z)` is essential:
`l(1 - z) ⊓ l(z) = 0` and `l(z)` is essential, so `l(1 - z) = 0`, and `P95_iff` at `b := 1` turns
that into `1 ∈ (1 - z)R`. -/
theorem exists_one_sub_mul_eq_one_of_isEssential_pInjective (hpi : P95.left R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : ∃ u : R, (1 - z) * u = 1 := by
  have hann : ∀ y : R, y * (1 - z) = 0 → y = 0 := by
    intro y hy
    by_contra hyne
    have hK : Ideal.span {y} ≠ ⊥ := fun h => hyne (Ideal.span_singleton_eq_bot.mp h)
    obtain ⟨w, ⟨hw1, hw2⟩, hwne⟩ := (Submodule.ne_bot_iff _).mp (hz _ hK)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hw2
    have h1 : s * y * z = 0 := mem_leftAnnihilator_singleton.mp hw1
    have h2 : s * y * (1 - z) = 0 := by rw [mul_assoc, hy, mul_zero]
    rw [mul_sub, mul_one, h1, sub_zero] at h2
    exact hwne h2
  obtain ⟨u, hu⟩ := (P95_iff R).mp hpi (1 - z) 1 fun x hx => by rw [hann x hx, zero_mul]
  exact ⟨u, hu.symm⟩

/-- In a left P-injective ring `1 - z` is a *unit* whenever `l(z)` is essential.  Same bootstrap as
`DartLean.isUnit_one_sub_of_isEssential`: the right inverse `u` satisfies `u = 1 - (-(z*u))` and
`-(z*u)` again has essential left annihilator, so `u` is right invertible too. -/
theorem isUnit_one_sub_of_isEssential_pInjective (hpi : P95.left R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : IsUnit (1 - z) := by
  obtain ⟨u, hu⟩ := exists_one_sub_mul_eq_one_of_isEssential_pInjective hpi hz
  have hz' : IsEssential (leftAnnihilator {-(z * u)}) := by
    rw [leftAnnihilator_singleton_neg]
    exact isEssential_leftAnnihilator_mul_right hz u
  obtain ⟨v, hv⟩ := exists_one_sub_mul_eq_one_of_isEssential_pInjective hpi hz'
  have htu : (1 : R) - -(z * u) = u := by
    have h' : u - z * u = 1 := by rw [← hu, sub_mul, one_mul]
    rw [sub_neg_eq_add]
    calc (1 : R) + z * u = (u - z * u) + z * u := by rw [h']
      _ = u := by abel
  rw [htu] at hv
  have hvz : v = 1 - z := by
    calc v = 1 * v := (one_mul v).symm
      _ = ((1 - z) * u) * v := by rw [hu]
      _ = (1 - z) * (u * v) := mul_assoc _ _ _
      _ = 1 - z := by rw [hv, mul_one]
  exact ⟨⟨1 - z, u, hu, by rw [← hvz]; exact hv⟩, rfl⟩

/-- **Nicholson–Yousif, Theorem 5.14, second half**, mirrored: in a left P-injective ring an
element with essential left annihilator lies in `J(R)`. -/
theorem mem_jacobson_of_isEssential_leftAnnihilator_pInjective (hpi : P95.left R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : z ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun m hm => ?_
  by_contra hzm
  have hlt : m < m ⊔ Ideal.span {z} :=
    lt_of_le_of_ne le_sup_left fun heq =>
      hzm (by rw [heq]; exact Submodule.mem_sup_right (Ideal.subset_span rfl))
  have htop : m ⊔ Ideal.span {z} = ⊤ := (Ideal.isMaximal_def.mp hm).2 _ hlt
  have h1 : (1 : R) ∈ m ⊔ Ideal.span {z} := by rw [htop]; trivial
  obtain ⟨x, hxm, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hunit : IsUnit x := by
    rw [eq_sub_of_add_eq hxy]
    exact isUnit_one_sub_of_isEssential_pInjective hpi (isEssential_leftAnnihilator_mul hz s)
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hxm hunit)

/-- With left P-injectivity, an element killed by `L` and by a maximal `K` disjoint from `L` has an
essential left annihilator (it contains `L ⊕ K`), so lies in `J(R)`. -/
theorem mem_jacobson_of_kills (hpi : P95.left R) {L K : Ideal R}
    (hmax : Maximal (fun K' : Ideal R => Disjoint L K') K) {x : R}
    (hL : ∀ b ∈ L, b * x = 0) (hK : ∀ k ∈ K, k * x = 0) : x ∈ Ring.jacobson R := by
  refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi ?_
  refine IsEssential.mono ?_ (isEssential_sup_of_maximal_disjoint hmax)
  intro y hy
  obtain ⟨b, hb, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
  exact mem_leftAnnihilator_singleton.mpr (by simp [add_mul, hL b hb, hK k hk])

/-- **Nicholson–Yousif, Theorem 5.14, p. 100**, mirrored: the left singular ideal of a left
P-injective ring is its Jacobson radical, `Z(_R R) = J(R)`.

This strictly generalizes `DartLean.singularIdeal_eq_jacobson` (Utumi's theorem), which assumes
left self-injectivity. -/
theorem singularIdeal_eq_jacobson_of_pInjective (hpi : P95.left R) :
    (singularIdeal R : Set R) = (Ring.jacobson R : Set R) := by
  ext z
  exact ⟨fun hz => mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi
      (mem_singularIdeal.mp hz),
    fun hz => mem_singularIdeal.mpr
      (isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective hpi hz)⟩

/-! ### The radical is nilpotent -/

/-- **First step of Rutter's theorem** (Nicholson–Yousif, Proposition 5.15, p. 100: *"`J` is
nilpotent by Theorem 5.14 and the Mewborn–Winton lemma"*), mirrored: a left P-injective ring with
ACC on left annihilators has nilpotent Jacobson radical. -/
theorem isNilpotent_jacobson_of_pInjective (hacc : P89.left R) (hpi : P95.left R) :
    IsNilpotent (Ring.jacobson R) :=
  isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset hacc)
    (fun _ ha r => Ideal.mul_mem_right r _ ha)
    (fun _ ha => isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective hpi ha)

end DartLean
