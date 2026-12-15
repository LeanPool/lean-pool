/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.OsofskyCounting
public import LeanPool.Dart.Proofs.Injectivity.SelfInjectiveSocle
public import LeanPool.Dart.Proofs.CSContinuous.CSHalving

/-! # Utumi's join of orthogonal idempotents, as an annihilator splitting

The remaining input to the `P80.left` (i.e. `Module.Injective R R`, "left self-injective")
disjunct of `T553`.  The crux `socle_eq_top_of_natInterpolation`
(`DartLean/Slop/Injectivity/SelfInjectiveSocle.lean`) consumes

```
HasNatInterpolation S :
  ∀ g : ℕ → S, OrthogonalIdempotents g → ∀ T : Set ℕ,
    ∃ p : S, (∀ k ∈ T, p * g k = g k) ∧ (∀ k ∉ T, p * g k = 0)
```

— a **left** multiplier realising a prescribed `0/1` pattern on an orthogonal family.  Baer's
criterion for a *left* self-injective ring extends maps out of *left* ideals and so only ever
produces the **right**-handed form `g k * q = [k ∈ T] * g k`
(`exists_mul_eq_ite_of_orthogonalIdempotents`), which the crux cannot use.

This file isolates what does produce the left-handed form.  The observation is that the whole of
Utumi's join theory is only needed through one *splitting of left annihilators*:

```
HasAnnihilatorSplitting S :
  ∀ g : ℕ → S, OrthogonalIdempotents g → ∀ T : Set ℕ,
    leftAnnihilator (g '' T) ⊔ leftAnnihilator (g '' Tᶜ) = ⊤
```

Indeed if `1 = x + y` with `x * g t = 0` for `t ∈ T` and `y * g k = 0` for `k ∉ T`, then `p := y`
is already the interpolator: `p * g t = (1 - x) * g t = g t` and `p * g k = 0`
(`hasNatInterpolation_of_hasAnnihilatorSplitting`).  Note the asymmetry: the *hypothesis* is
about right multiplication (annihilators), the *conclusion* about left multiplication.  That is
exactly the trade Utumi's join performs.

## Contents

* `HasAnnihilatorSplitting`, `hasNatInterpolation_of_hasAnnihilatorSplitting` — the reduction
  just described (unconditional, three lines).
* `exists_isIdempotentElem_orthogonal_leftAnnihilator` — in a left nonsingular left CS ring each
  half of the splitting *is* a direct summand `S e = {r | r * e = r}` with `e * g t = 0` for
  `t ∈ T` and `g k * e = g k` for `k ∉ T` (`exists_isIdempotentElem_leftAnnihilator`,
  `DartLean/Slop/Annihilators/CentralCover.lean`).  So the splitting is the single statement `S e
    ⊔ S e' = ⊤`
  for those two idempotents, i.e. **Utumi (1965), Theorem 6.4**.
* `exists_mul_eq_ite_of_orthogonalIdempotents_of_faithful` — the *faithful* case:
  over a family with zero right annihilator a right-handed interpolator is automatically
  left-handed, so Baer's criterion alone suffices.  (`⊕ᵢ S gᵢ` essential ⟹ splitting.)
* `hasAnnihilatorSplitting_of_forall_eq_zero` — in a regular left nonsingular left CS
  ring the splitting is *equivalent* to `r(l(g '' T)) ⊓ r(l(g '' Tᶜ)) = 0` (both halves are
  summands, so their sum is a finitely generated left ideal, hence `S d`, and `S d = S` iff
  `(1 - d) = 0`).
* `mul_eq_zero_of_isEssentialIn_span` — the *right*-annihilator mirror of the CS closure: in a
  left nonsingular ring `A ≤ₑ S e` forces `r(A) = (1 - e) S`.
* `exists_mul_eq_ite_of_forall_mul_mul_eq_zero` — **new**: the interpolator exists,
  and equals `1 - c` for `S c = l(g '' T)`, whenever the two halves of the family annihilate each
  other *through the ring* (`g k * S * g t = 0` for `k ∉ T`, `t ∈ T`).  Specialises to
  `hasNatInterpolation_of_isAbelianRing` (all idempotents central) and to families spread over
  pairwise different homogeneous components of the socle.
* `socle_eq_top_of_isCSRing_of_semiArtinian` — **the theorem that closes `T553`**: a
  von Neumann regular, left CS, (left) semi-Artinian ring with essential socle is semisimple.  The
  proof uses *no* interpolator and no structure theory; it produces, for every idempotent
  `e ∉ soc S`, a strictly intermediate left ideal `soc S ⊊ soc S + S (f e) ⊊ soc S + S e`, where
  `S f` is the CS closure of half of an orthogonal family of socle idempotents in the corner
  `e S e` (`exists_orthogonalIdempotents_mem_socle_corner`).  Equivalently: **a regular left CS
  ring with essential socle has `soc₂ = soc`.**
* `hasNatInterpolation_of_socle_eq_top` and
  `hasNatInterpolation_of_isVonNeumannRegular_of_isCSRing_of_semiArtinian` — Utumi 6.4 in the form
  `T553` needs, now a corollary of semisimplicity.  Note that this is *stronger* than the
  literature statement it replaces (Clark–Smith Lemma 1(2) / Baccella Cor. 4.6 assume
  self-injectivity, not CS); the *bare* regular + left CS form without the semi-Artinian and
  essential-socle hypotheses remains out of reach and should not be attempted — it would settle a
  special case of Goodearl's open problem 14.
* `hasNatInterpolation_quotient_of_injective` — the consequence for `R ⧸ J(R)` with `R` left
  self-injective, which is what `T553` consumes.

## Reference

Y. Utumi, *On continuous rings and self injective rings*, Trans. Amer. Math. Soc. **118** (1965)
158–173, §6:  an idempotent `e`
is a *join* of an orthogonal system `(eₜ)` when `S e` is essential over `∑ S eₜ` **and** `e S` is
essential over `∑ eₜ S`; Theorem 6.1 then gives `l((eₜ)) = S (1 - e)` and `r((eₜ)) = (1 - e) S`,
and Theorem 6.4 constructs the join in a continuous ring.
-/

@[expose] public section

universe u v

namespace DartLean



section Reduction

variable {S : Type u} [Ring S]

/-- **The left-annihilator splitting of an orthogonal family** (Utumi 6.4, packaged).

For every countable orthogonal family of idempotents `g` and every set `T` of indices, the two
left annihilators `l({g t | t ∈ T})` and `l({g k | k ∉ T})` span `S`.

Both are always proper left ideals containing the *other* half of the family (`g k ∈ l(g '' T)`
for `k ∉ T` by orthogonality), and both are direct summands as soon as `S` is left nonsingular
and left CS (`exists_isIdempotentElem_orthogonal_leftAnnihilator`); the content is that they are
*complementary* summands.  In Utumi's language: the join `e` of `(g t)_{t ∈ T}` exists, and then
`l((g t)_{t ∈ T}) = S (1 - e)` while `l((g k)_{k ∉ T}) ⊇ S e`. -/
def HasAnnihilatorSplitting (S : Type u) [Ring S] : Prop :=
  ∀ g : ℕ → S, OrthogonalIdempotents g → ∀ T : Set ℕ,
    leftAnnihilator (g '' T) ⊔ leftAnnihilator (g '' Tᶜ) = ⊤

/-- **The splitting gives the left-handed interpolator.**

Writing `1 = x + y` with `x` annihilating `g '' T` and `y` annihilating `g '' Tᶜ`, the element
`p := y` satisfies `p * g t = (1 - x) * g t = g t` for `t ∈ T` and `p * g k = 0` for `k ∉ T`.

This is the only way `T553`'s crux uses self-injectivity, so it reduces the `P80.left` disjunct
to `HasAnnihilatorSplitting (R ⧸ J(R))`. -/
theorem hasNatInterpolation_of_hasAnnihilatorSplitting (h : HasAnnihilatorSplitting S) :
    HasNatInterpolation S := by
  intro g hg T
  have h1 : (1 : S) ∈ leftAnnihilator (g '' T) ⊔ leftAnnihilator (g '' Tᶜ) := by
    rw [h g hg T]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  refine ⟨y, fun k hk => ?_, fun k hk => ?_⟩
  · have hxk : x * g k = 0 := hx _ ⟨k, hk, rfl⟩
    have : (x + y) * g k = g k := by rw [hxy, one_mul]
    rw [add_mul, hxk, zero_add] at this
    exact this
  · exact hy _ ⟨k, hk, rfl⟩

end Reduction

section Halves

variable {S : Type u} [Ring S]

/-- **Each half of the splitting is a direct summand.**

In a left nonsingular left CS ring the left annihilator of *any* subset is `S e = {r | r * e = r}`
for an idempotent `e` (`exists_isIdempotentElem_leftAnnihilator`; Lam (7.6)(2) plus CS).  Applied
to the subfamily `g '' T` of an orthogonal family this produces an idempotent `e` with

* `e * g t = 0` for `t ∈ T` — because `e` itself lies in `l(g '' T)`;
* `g k * e = g k` for `k ∉ T` — because `g k` annihilates every `g t`, `t ∈ T`, by orthogonality.

So `e` is a *right*-handed half-interpolator, and `1 - e` a left-handed one on the complement of
`T` only through the splitting `S e ⊔ S e' = ⊤`.  This lemma is the exact point at which the
`P80.left` branch stalls: both halves exist unconditionally, their sum does not. -/
theorem exists_isIdempotentElem_orthogonal_leftAnnihilator (hns : IsLeftNonsingular S)
    (hcs : IsCSRing S) {g : ℕ → S} (hg : OrthogonalIdempotents g) (T : Set ℕ) :
    ∃ e : S, IsIdempotentElem e ∧ (∀ k ∈ T, e * g k = 0) ∧ (∀ k ∉ T, g k * e = g k) ∧
      ∀ r : S, r ∈ leftAnnihilator (g '' T) ↔ r * e = r := by
  obtain ⟨e, he, hmem⟩ := exists_isIdempotentElem_leftAnnihilator hns hcs (g '' T)
  have heL : e ∈ leftAnnihilator (g '' T) := (hmem e).mpr he.eq
  refine ⟨e, he, fun k hk => heL _ ⟨k, hk, rfl⟩, fun k hk => (hmem (g k)).mp ?_, hmem⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hg.ortho (fun hkt => hk (hkt ▸ ht))

/-- **Over a faithful family a right-handed interpolator is automatically left-handed.**

If the orthogonal family `g` has zero right annihilator (`g i * y = 0` for all `i` forces
`y = 0`) then any `q` with `g i * q = [T i] * g i` also satisfies `q * g j = [T j] * g j`: the
difference `z := q * g j - [T j] * g j` has `g i * z = 0` for every `i`.

Combined with Baer's criterion (`exists_mul_eq_ite_of_orthogonalIdempotents`, valid for an
arbitrary index type) this closes the interpolation problem for *faithful* families, i.e. for
orthogonal families whose left ideals `S gᵢ` have essential sum.  The families produced by
`exists_orthogonalIdempotents_mem_socle` live inside `e S ⊓ socle S` and are not faithful, and
extending one to a faithful orthogonal family is precisely Utumi's join again. -/
theorem exists_mul_eq_ite_of_orthogonalIdempotents_of_faithful (hbaer : Module.Baer S S)
    {ι : Type v} {g : ι → S} (hg : OrthogonalIdempotents g)
    (hfaith : ∀ y : S, (∀ i, g i * y = 0) → y = 0)
    (T : ι → Prop) [DecidablePred T] :
    ∃ p : S, ∀ i, p * g i = if T i then g i else 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_mul_eq_ite_of_orthogonalIdempotents hbaer hg T
  refine ⟨q, fun j => sub_eq_zero.mp (hfaith _ fun i => ?_)⟩
  have h1 : g i * q = if T i then g i else 0 := hq i
  by_cases hij : i = j
  · subst hij
    by_cases hT : T i <;> simp [mul_sub, ← mul_assoc, h1, hT, (hg.idem i).eq]
  · have h2 : g i * g j = 0 := hg.ortho hij
    by_cases hT : T j <;> by_cases hT' : T i <;>
      simp [mul_sub, ← mul_assoc, h1, hT, hT', h2]

end Halves

section Separated

variable {S : Type u} [Ring S]

/-- **Key lemma (the right-annihilator mirror of `exists_isIdempotentElem_leftAnnihilator`).**

In a *left nonsingular* ring, if a left ideal `A` is essential in `S e` then everything that `A`
annihilates on the right is annihilated by `e` as well — i.e. `r(A) = r(S e) = (1 - e) S`, the
inclusion `⊇` being trivial.

*Proof.*  Put `z := e * y` and show that `l(z)` is an essential left ideal; left nonsingularity
then gives `z = 0`.  Let `K ≠ 0` be a left ideal and `0 ≠ x ∈ K`.  If `x * e = 0` then `x * z = 0`
already.  Otherwise `S (x e)` is a nonzero left ideal inside `S e`, so it meets `A`: some
`0 ≠ a = s * (x * e)` lies in `A`, and then `s * x` is a nonzero element of `K` with
`(s * x) * z = a * y = 0`. ∎

This is the tool that converts the *left* CS condition into information about *right*
multiplication, and it is what gives `f * g k = 0` for the members of a family outside the
closed-up half; see `exists_mul_eq_ite_of_forall_mul_mul_eq_zero`. -/
theorem mul_eq_zero_of_isEssentialIn_span (hns : IsLeftNonsingular S) {A : Ideal S} {e : S}
    (hess : IsEssentialIn A (Ideal.span ({e} : Set S)))
    {y : S} (hy : ∀ a ∈ A, a * y = 0) : e * y = 0 := by
  refine hns _ fun K hK hcon => ?_
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff _).mp hK
  by_cases hxe : x * e = 0
  · refine hx0 ?_
    have hmem : x ∈ leftAnnihilator ({e * y} : Set S) ⊓ K := by
      refine ⟨?_, hxK⟩
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [← mul_assoc, hxe, zero_mul]
    rw [hcon] at hmem
    simpa using hmem
  · have hle : (Ideal.span ({x * e} : Set S)) ≤ Ideal.span ({e} : Set S) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩
    have hne : (Ideal.span ({x * e} : Set S)) ≠ ⊥ := fun h =>
      hxe (by simpa [h] using (Ideal.subset_span (Set.mem_singleton (x * e)) :
        x * e ∈ Ideal.span ({x * e} : Set S)))
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp (hess.2 _ hle hne)
    obtain ⟨haA, hasp⟩ := ha
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hasp
    have hmem : s * x ∈ leftAnnihilator ({e * y} : Set S) ⊓ K := by
      refine ⟨?_, Ideal.mul_mem_left _ _ hxK⟩
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have : s * x * (e * y) = a * y := by rw [← hs]; noncomm_ring
      rw [this]
      exact hy a haA
    have hsx : s * x = 0 := by rw [hcon] at hmem; simpa using hmem
    exact ha0 (by rw [← hs, ← mul_assoc, hsx, zero_mul])

/-- **Interpolation over a family whose two halves annihilate each other through the ring.**

Let `S` be semiprime, left nonsingular and left CS, let `g : ι → S` be *any* family and `T` a set
of indices such that

```
∀ k ∉ T, ∀ t ∈ T, ∀ s : S,  g k * s * g t = 0                                   (∗)
```

Then the left-handed interpolator exists: some `p` has `p * g t = g t` for `t ∈ T` and
`p * g k = 0` for `k ∉ T`.

*Proof.*  Left nonsingular + left CS makes `l(g '' T)` a summand `S c` with
`r ∈ l(g '' T) ↔ r * c = r` (`exists_isIdempotentElem_leftAnnihilator`).  Then `c * g t = 0` for
`t ∈ T` because `c ∈ l(g '' T)`, so `p := 1 - c` already satisfies `p * g t = g t`.  For `k ∉ T`
put `w := (1 - c) * g k`.  Hypothesis (∗) says `g k * s ∈ l(g '' T) = S c` for *every* `s`, hence
`g k * s * (1 - c) = 0`, hence

```
w * s * w = (1 - c) * (g k * s * (1 - c)) * g k = 0
```

for every `s`; semiprimeness gives `w = 0`, i.e. `p * g k = 0`. ∎

Note what (∗) buys: the general obstruction to `p := 1 - c` is exactly `w = (1 - c) * g k`, an
element of `l(g '' T) ⊓ r(l(g '' T))`, whose square vanishes but which need not vanish (in
`M₂(k)` with `c := e₁₁ + e₂₁`, `w = -e₂₁ ≠ 0`).  (∗) upgrades `w * w = 0` to `w * S * w = 0`,
which semiprimeness *can* kill.

Instances of (∗):

* `g` a family of orthogonal **central** idempotents — `g k * s * g t = s * (g k * g t) = 0`; see
  `hasNatInterpolation_of_isAbelianRing`.
* `g` a family of orthogonal idempotents lying in **pairwise different homogeneous components**
  of the socle, since distinct homogeneous components annihilate each other.

The families that `T553` feeds in are *not* known to satisfy (∗): two members may be equivalent
minimal idempotents of the same homogeneous component, and then `g k * S * g t ≠ 0`.  That single
case is what is left of Utumi's join here. -/
theorem exists_mul_eq_ite_of_forall_mul_mul_eq_zero
    (hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0)
    (hns : IsLeftNonsingular S) (hcs : IsCSRing S) {ι : Type v} (g : ι → S) (T : Set ι)
    (hann : ∀ k ∉ T, ∀ t ∈ T, ∀ s : S, g k * s * g t = 0) :
    ∃ p : S, (∀ t ∈ T, p * g t = g t) ∧ (∀ k ∉ T, p * g k = 0) := by
  obtain ⟨c, hc, hmem⟩ := exists_isIdempotentElem_leftAnnihilator hns hcs (g '' T)
  have hcmem : c ∈ leftAnnihilator (g '' T) := (hmem c).mpr hc.eq
  have hcT : ∀ t ∈ T, c * g t = 0 := fun t ht => hcmem _ ⟨t, ht, rfl⟩
  refine ⟨1 - c, fun t ht => ?_, fun k hk => ?_⟩
  · rw [sub_mul, one_mul, hcT t ht, sub_zero]
  · refine hsp _ fun s => ?_
    have h1 : g k * s * c = g k * s := (hmem _).mp (by
      rintro _ ⟨t, ht, rfl⟩
      exact hann k hk t ht s)
    have h2 : g k * s * (1 - c) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
    calc (1 - c) * g k * s * ((1 - c) * g k)
        = (1 - c) * (g k * s * (1 - c)) * g k := by noncomm_ring
      _ = 0 := by rw [h2, mul_zero, zero_mul]

/-- **The abelian case of Utumi's join.**

In a semiprime, left nonsingular, left CS ring all of whose idempotents are central
(`IsAbelianRing`, DART `PROP_000040`) the countable interpolation property holds: (∗) of
`exists_mul_eq_ite_of_forall_mul_mul_eq_zero` is automatic for an orthogonal family of
idempotents, because `g k * s * g t = s * g k * g t = 0`.

By Goodearl, *Von Neumann Regular Rings*, Theorem 13.17, a right continuous regular ring is a
direct product of an **abelian** continuous regular ring and a regular right self-injective ring.
So this lemma settles exactly one of the two factors of the general problem; the other factor is
where the residue lives. -/
theorem hasNatInterpolation_of_isAbelianRing (hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0)
    (hns : IsLeftNonsingular S) (hcs : IsCSRing S) (hab : IsAbelianRing S) :
    HasNatInterpolation S := by
  intro g hg T
  refine exists_mul_eq_ite_of_forall_mul_mul_eq_zero hsp hns hcs g T fun k hk t ht s => ?_
  have hkt : g k * g t = 0 := hg.ortho (fun h => hk (h ▸ ht))
  rw [hab (g k) (hg.idem k) s, mul_assoc, hkt, mul_zero]

end Separated

section Utumi

variable {S : Type u} [Ring S]

/-- **The splitting is exactly the vanishing of the two halves' common right annihilator.**

In a von Neumann regular, left nonsingular, left CS ring both halves are direct summands
`l(g '' T) = S e`, `l(g '' Tᶜ) = S e'` (`exists_isIdempotentElem_orthogonal_leftAnnihilator`), so
their sum is a *finitely generated* left ideal, hence again `S d` for an idempotent `d`
(`exists_isIdempotentElem_span_eq_of_fg`).  A finitely generated left ideal `S d` is everything
as soon as its right annihilator `(1 - d) S` vanishes — and `1 - d` is annihilated on the left by
both halves.  So

`l(g '' T) ⊔ l(g '' Tᶜ) = ⊤` ↔ `r(l(g '' T)) ⊓ r(l(g '' Tᶜ)) = 0`,

which is Utumi's form of Theorem 6.4: the joins `⋁ (g t) S` (`t ∈ T`) and `⋁ (g k) S` (`k ∉ T`)
of the two halves of the family are still independent, even though only the *sums*
`∑ (g t) S` and `∑ (g k) S` are visibly so. -/
theorem hasAnnihilatorSplitting_of_forall_eq_zero (hreg : IsVonNeumannRegular S)
    (hns : IsLeftNonsingular S) (hcs : IsCSRing S)
    (h : ∀ g : ℕ → S, OrthogonalIdempotents g → ∀ T : Set ℕ, ∀ y : S,
      (∀ x ∈ leftAnnihilator (g '' T), x * y = 0) →
      (∀ x ∈ leftAnnihilator (g '' Tᶜ), x * y = 0) → y = 0) :
    HasAnnihilatorSplitting S := by
  intro g hg T
  -- each half is `Ideal.span {e}` for an idempotent `e`
  have hspan : ∀ X : Set S, ∃ e : S, IsIdempotentElem e ∧ leftAnnihilator X = Ideal.span {e} := by
    intro X
    obtain ⟨e, he, hmem⟩ := exists_isIdempotentElem_leftAnnihilator hns hcs X
    refine ⟨e, he, le_antisymm (fun r hr => ?_) (fun r hr => ?_)⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨r, (hmem r).mp hr⟩
    · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact (hmem _).mpr (by rw [mul_assoc, he.eq])
  obtain ⟨e, _, heq⟩ := hspan (g '' T)
  obtain ⟨e', _, heq'⟩ := hspan (g '' Tᶜ)
  -- so their sum is finitely generated, hence generated by an idempotent `d`
  have hfg : (leftAnnihilator (g '' T) ⊔ leftAnnihilator (g '' Tᶜ)).FG := by
    rw [heq, heq', ← Ideal.span_union, Set.singleton_union]
    exact Submodule.fg_span (Set.toFinite _)
  obtain ⟨d, hd, hdeq⟩ := exists_isIdempotentElem_span_eq_of_fg hreg _ hfg
  -- `1 - d` is annihilated on the left by both halves
  have hkill : ∀ x ∈ leftAnnihilator (g '' T) ⊔ leftAnnihilator (g '' Tᶜ), x * (1 - d) = 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hdeq ▸ hx)
    rw [mul_sub, mul_one, mul_assoc, hd.eq, sub_self]
  have hd1 : (1 : S) - d = 0 :=
    h g hg T _ (fun x hx => hkill x (Submodule.mem_sup_left hx))
      (fun x hx => hkill x (Submodule.mem_sup_right hx))
  have : d = 1 := by linear_combination (norm := noncomm_ring) -hd1
  rw [hdeq, this, Ideal.span_singleton_one]

/-! ### The socle route: the CS closure of half a family splits the second socle layer

This is what closes the `P80.left` disjunct, and it needs **no interpolator at all**.  The point
is that in the crux (`socle_eq_top_of_natInterpolation`) the orthogonal family lives *inside* the
corner `e S`, so it can be pushed into `e S e`; and then the CS closure `S f` of one half of the
family satisfies both halves of the `0/1` pattern, on *opposite* sides:

* `h i * f = h i` for `i` in the closed-up half (membership in `S f`);
* `f * h j = 0` for `j` in the other half (`mul_eq_zero_of_isEssentialIn_span`).

The mixed sides do not clash, because `e * h j = h j` lets the `e` in `z := f * e` be deleted
before `f` meets `h j`:  `z` is a *left*-ideal element of `S e` which is a right identity on the
first half and is killed by the second.  That is exactly the strict intermediate left ideal
`soc S ⊊ soc S + S z ⊊ soc S + S e` which semi-Artinianity forbids. -/

/-- **Pushing an orthogonal family of `e S` into the corner `e S e`.**

If `g` is an orthogonal family of idempotents with `e * g k = g k`, then `h k := g k * e` is again
an orthogonal family of idempotents, now with `e * h k = h k` *and* `h k * e = h k`, and `h k = 0`
only if `g k = 0`.  (Idempotence: `(g e)(g e) = g (e g) e = g g e = g e`.) -/
theorem orthogonalIdempotents_mul_right {e : S} {g : ℕ → S}
    (hg : OrthogonalIdempotents g) (heg : ∀ k, e * g k = g k) :
    OrthogonalIdempotents (fun k => g k * e) := by
  refine ⟨fun k => ?_, fun i j hij => ?_⟩
  · change g k * e * (g k * e) = g k * e
    have hre : g k * e * (g k * e) = g k * (e * g k) * e := by noncomm_ring
    rw [hre, heg k, (hg.idem k).eq]
  · change g i * e * (g j * e) = 0
    have hre : g i * e * (g j * e) = g i * (e * g j) * e := by noncomm_ring
    rw [hre, heg j, hg.ortho hij, zero_mul]

/-- **The corner form of `exists_orthogonalIdempotents_mem_socle`.**

An idempotent `e` outside the socle of a von Neumann regular ring with right-essential socle
carries an infinite orthogonal family of nonzero socle idempotents inside the corner `e S e` —
i.e. with `e * h k = h k` *and* `h k * e = h k`.  Two-sidedness is what makes the CS closure
argument below work. -/
theorem exists_orthogonalIdempotents_mem_socle_corner (hreg : IsVonNeumannRegular S)
    (hress : ∀ k : S, k ≠ 0 → ∃ s : S, k * s ∈ Ring.socle S ∧ k * s ≠ 0)
    {e : S} (he : IsIdempotentElem e) (heN : e ∉ Ring.socle S) :
    ∃ h : ℕ → S, OrthogonalIdempotents h ∧ (∀ k, h k ≠ 0) ∧ (∀ k, h k ∈ Ring.socle S) ∧
      (∀ k, e * h k = h k) ∧ (∀ k, h k * e = h k) := by
  obtain ⟨g, hg, hgne, hgmem, hegg⟩ :=
    exists_orthogonalIdempotents_mem_socle hreg hress he heN
  refine ⟨fun k => g k * e, orthogonalIdempotents_mul_right hg hegg, fun k hk => ?_,
    fun k => Ideal.mul_mem_right e _ (hgmem k), fun k => ?_, fun k => ?_⟩
  · refine hgne k ?_
    calc g k = g k * g k := (hg.idem k).eq.symm
      _ = g k * e * g k := by rw [mul_assoc, hegg k]
      _ = 0 := by rw [show g k * e = 0 from hk, zero_mul]
  · change e * (g k * e) = g k * e
    rw [← mul_assoc, hegg k]
  · change g k * e * e = g k * e
    rw [mul_assoc, he.eq]

/-- **The second socle layer of a regular left CS ring with essential socle is trivial.**

*A von Neumann regular, left CS, (left) semi-Artinian ring with essential socle is semisimple.*

This is the `P80.left` residue of `T553`, **proved**.  It is the "socle route",
carried out intrinsically — no structure theorem, no Utumi join, no interpolation, and in
particular no appeal to the one-sided form of Utumi 6.4 (which is *not* known to be a theorem).

*Proof.*  Suppose `soc S ≠ ⊤`.  Semi-Artinianity gives a left ideal `M ⊋ soc S` with `M / soc S`
simple, and regularity normalises a generator to an idempotent `e ∈ M ∖ soc S`.  The socle is
right essential (`exists_mul_mem_socle_ne_zero`), so `e` carries an infinite orthogonal family of
nonzero socle idempotents `h k` in the corner `e S e`
(`exists_orthogonalIdempotents_mem_socle_corner`).

Let `S f` be the CS closure of the *even* half `A := ∑ₖ S h (2k)`.  Then

* `h (2k) * f = h (2k)`, because `h (2k) ∈ A ≤ S f`;
* `f * h (2k+1) = 0`, because `A * h (2k+1) = 0` and `A ≤ₑ S f`
  (`mul_eq_zero_of_isEssentialIn_span`, using left nonsingularity).

Put `z := f * e ∈ S e ⊆ M`, so `soc S ≤ soc S + S z ≤ M` and the minimality of `M` leaves two
cases:

* `soc S + S z = soc S`.  Then `z ∈ soc S` and `h (2k) * z = h (2k) * f * e = h (2k) * e = h (2k)`
  for every `k`: a socle element acting as a *right* identity on an infinite orthogonal family,
  which `not_forall_mul_eq_of_mem_socle'` forbids.
* `soc S + S z = M`.  Then `e = n₀ + a * f * e` with `n₀ ∈ soc S`, and multiplying on the right by
  an *odd*-index `h (2k+1)` kills the second term — `a * f * (e * h (2k+1)) = a * (f * h (2k+1))
  = 0` — leaving `n₀ * h (2k+1) = e * h (2k+1) = h (2k+1)`, which
  `not_forall_mul_eq_of_mem_socle` forbids.

The two-sidedness `e * h k = h k = h k * e` is exactly what lets the mixed-handed data about `f`
be used together. ∎ -/
theorem socle_eq_top_of_isCSRing_of_semiArtinian (hreg : IsVonNeumannRegular S)
    (hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0) (hns : IsLeftNonsingular S)
    (hcs : IsCSRing S) (hsa : P177.left S)
    (hess : ∀ K : Ideal S, K ≠ ⊥ → Ring.socle S ⊓ K ≠ ⊥) : Ring.socle S = ⊤ := by
  classical
  by_contra hne
  obtain ⟨M, hNM, hMne, hmin⟩ := hsa (Ring.socle S) hne
  obtain ⟨x, hxM, hxN⟩ : ∃ x, x ∈ M ∧ x ∉ Ring.socle S := by
    by_contra hcon
    push Not at hcon
    exact hMne (le_antisymm (fun z hz => hcon z hz) hNM)
  obtain ⟨e, heidem, ⟨t, het⟩, hxe⟩ := exists_isIdempotentElem_left hreg x
  have heM : e ∈ M := by rw [het]; exact Ideal.mul_mem_left _ t hxM
  have heN : e ∉ Ring.socle S := fun hcon => hxN (by rw [← hxe]; exact Ideal.mul_mem_left _ x hcon)
  obtain ⟨h, hho, hhne, hhmem, hehh, hhhe⟩ := exists_orthogonalIdempotents_mem_socle_corner
    hreg (exists_mul_mem_socle_ne_zero hreg hsp hess) heidem heN
  -- the CS closure `S f` of the even half of the family
  set A : Ideal S := Ideal.span (Set.range fun k => h (2 * k)) with hA
  obtain ⟨f, hf, hAess⟩ := DartLean.exists_idem_isEssentialIn hcs A
  have hevenf : ∀ k, h (2 * k) * f = h (2 * k) := by
    intro k
    obtain ⟨s, hs⟩ :=
      Ideal.mem_span_singleton'.mp (hAess.le (Ideal.subset_span ⟨k, rfl⟩ : h (2 * k) ∈ A))
    rw [← hs, mul_assoc, hf.eq]
  have hfodd : ∀ k, f * h (2 * k + 1) = 0 := by
    intro k
    refine mul_eq_zero_of_isEssentialIn_span hns hAess ?_
    have hle : A ≤ LinearMap.ker (LinearMap.mulRight S (h (2 * k + 1))) := by
      rw [hA, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply]
      exact hho.ortho (by omega)
    intro a ha
    simpa using hle ha
  -- the strict intermediate left ideal
  have hle1 : Ring.socle S ≤ Ring.socle S ⊔ Ideal.span ({f * e} : Set S) := le_sup_left
  have hle2 : Ring.socle S ⊔ Ideal.span ({f * e} : Set S) ≤ M :=
    sup_le hNM (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mul_mem_left _ f heM)
  have heven : OrthogonalIdempotents (fun k => h (2 * k)) :=
    hho.embedding ⟨fun k => 2 * k, fun a b hab => by dsimp only at hab; omega⟩
  have hodd : OrthogonalIdempotents (fun k => h (2 * k + 1)) :=
    hho.embedding ⟨fun k => 2 * k + 1, fun a b hab => by dsimp only at hab; omega⟩
  rcases hmin _ hle1 hle2 with hcase | hcase
  · -- `f e` lies in the socle and is a right identity on the even half
    have hzN : f * e ∈ Ring.socle S := by
      have hmem : f * e ∈ Ring.socle S ⊔ Ideal.span ({f * e} : Set S) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rwa [hcase] at hmem
    refine not_forall_mul_eq_of_mem_socle' hzN heven (fun k => hhne _) fun k => ?_
    rw [show h (2 * k) * (f * e) = h (2 * k) * f * e from (mul_assoc _ _ _).symm,
      hevenf k, hhhe]
  · -- `e ∈ soc S + S (f e)`, and the socle part is a left identity on the odd half
    have hemem : e ∈ Ring.socle S ⊔ Ideal.span ({f * e} : Set S) := by rw [hcase]; exact heM
    obtain ⟨n₀, hn₀, w, hw, hsum⟩ := Submodule.mem_sup.mp hemem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    refine not_forall_mul_eq_of_mem_socle hn₀ hodd (fun k => hhne _) fun k => ?_
    have hkill : w * h (2 * k + 1) = 0 := by
      rw [← ha, smul_eq_mul, mul_assoc, mul_assoc, hehh, hfodd, mul_zero]
    change n₀ * h (2 * k + 1) = h (2 * k + 1)
    calc n₀ * h (2 * k + 1)
        = (n₀ + w) * h (2 * k + 1) - w * h (2 * k + 1) := by noncomm_ring
      _ = e * h (2 * k + 1) := by rw [hsum, hkill, sub_zero]
      _ = h (2 * k + 1) := hehh _

/-- **A semisimple ring interpolates every countable orthogonal family.**

If `soc S = ⊤` then no infinite orthogonal family of *nonzero* idempotents exists (`1` would be a
socle element acting as the identity on it, contradicting `not_forall_mul_eq_of_mem_socle`), so
`{k | g k ≠ 0}` is finite and the interpolator is the finite sum `∑_{k ∈ T, g k ≠ 0} g k`. -/
theorem hasNatInterpolation_of_socle_eq_top (htop : Ring.socle S = ⊤) : HasNatInterpolation S := by
  classical
  intro g hg T
  have hone : (1 : S) ∈ Ring.socle S := by rw [htop]; trivial
  have hfin : {k : ℕ | g k ≠ 0}.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    have hemb : Function.Injective
        (fun n : ℕ => ((Set.Infinite.natEmbedding _ hinf) n : ℕ)) := fun a b hab =>
      (Set.Infinite.natEmbedding _ hinf).injective (Subtype.ext hab)
    exact not_forall_mul_eq_of_mem_socle hone (hg.embedding ⟨_, hemb⟩)
      (fun n => ((Set.Infinite.natEmbedding _ hinf) n).property) fun n => one_mul _
  refine ⟨∑ k ∈ hfin.toFinset.filter (fun k => k ∈ T), g k, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hgk : g k = 0
    · rw [hgk, mul_zero]
    · rw [Finset.sum_mul, Finset.sum_eq_single k]
      · exact (hg.idem k).eq
      · exact fun b _ hbk => hg.ortho hbk
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hgk, hk⟩) hnot
  · rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b hb => hg.ortho ?_
    rintro rfl
    exact hk (Finset.mem_filter.mp hb).2

/-- **Utumi's join for the rings `T553` produces — the former residue of the `P80.left` branch,
now proved.**

*A von Neumann regular, left CS, (left) semi-Artinian ring with essential socle admits countable
left interpolation over orthogonal families of idempotents.*

It is a corollary of `socle_eq_top_of_isCSRing_of_semiArtinian`: under these hypotheses `S` is
already **semisimple**, and in a semisimple ring an orthogonal family of idempotents has only
finitely many nonzero members, so the interpolator is a finite sum
(`hasNatInterpolation_of_socle_eq_top`).

**Do not weaken the hypotheses to bare "regular + left CS".**  That form is *not* known to be a
theorem:

* Utumi's 6.4(1) — the regular case — argues on **both** lattices at once: after
  `(⋁ S eₜ) ⊓ (⋂ S(1 - eₜ)) = 0` he writes "*Similarly* `(⋁ eₜS) ⊓ (⋂ (1 - eₜ)S) = 0`" and then
  takes left annihilators.  The "similarly" needs `⋂ (1 - eₜ)S` to be principal and `⋁ eₜS` to be
  essential over `∑ eₜS` — i.e. the *right*-hand lattice must be as good as the left one.  6.4 is
  stated for a two-sided continuous ring, and that is used.
* In Goodearl's language (*Von Neumann Regular Rings*, ch. 13) `R` regular is right continuous iff
  `L(R_R)` is **upper** continuous and left continuous iff `L(R_R)` is **lower** continuous, and
  Theorem 13.17 / Corollary 13.20 say that an *indecomposable* regular ring is right continuous
  iff right self-injective.  So "regular + left continuous ⟹ right continuous" would in
  particular say that an indecomposable regular left self-injective ring is right self-injective —
  which is Goodearl's open problem 14 (Roos) in the directly finite case, *open even for simple
  regular rings*.  Goodearl's open problem 54 (Handelman) rules out the shortcut through mere
  completeness of `L(R_R)`.

The semi-Artinian and essential-socle hypotheses are what `T553` supplies anyway, and with them
the statement is a (strict) strengthening of the literature result DART cites:

> **Clark–Smith**, *On semi-Artinian modules and injectivity conditions*, Proc. Edinburgh Math.
> Soc. **39** (1996) 263–270, Lemma 1(2) (the source DART cites for `LOG_000553`, via
> Proposition 2 on p. 264): *a right semi-Artinian, right or left self-injective von Neumann
> regular ring is semiprime Artinian.*
>
> Clark–Smith attribute Lemma 1(2) to Camillo–Fuller, *On Loewy length of rings*, Pacific J. Math.
> **53** (1974) 347–354, Remarks (2),(3), and to Baccella, *Semiartinian V-rings and semiartinian
> von Neumann regular rings*, J. Algebra **173** (1995) 587–612, Cor. 4.6 (numbered 4.5 in the
> preprint they cite).  Both proofs route through the **Chase–Faith** structure theorem (`R`
    semiprime,
> one-sided self-injective, essential socle ⟹ `R ≅ ∏ᵢ End(Vᵢ)`) plus "`∏` semi-Artinian ⟹ finitely
> many factors" and "`End(V)` semi-Artinian ⟹ `dim V < ∞`".  **None of that is needed here**: the
> proof of `socle_eq_top_of_isCSRing_of_semiArtinian` is intrinsic, replaces self-injectivity by
> CS, and is four dozen lines. -/
theorem hasNatInterpolation_of_isVonNeumannRegular_of_isCSRing_of_semiArtinian
    (hreg : IsVonNeumannRegular S) (hcs : IsCSRing S) (hsa : P177.left S)
    (hess : ∀ K : Ideal S, K ≠ ⊥ → Ring.socle S ⊓ K ≠ ⊥) : HasNatInterpolation S :=
  hasNatInterpolation_of_socle_eq_top
    (socle_eq_top_of_isCSRing_of_semiArtinian hreg (isSemiprime_of_isVonNeumannRegular hreg)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hcs hsa hess)

end Utumi

section Bridge

variable {R : Type u} [Ring R]

/-- **Countable left interpolation for `R ⧸ J(R)` from *left* self-injectivity of `R`.**

The left-handed companion of `hasNatInterpolation_quotient_of_injective_op`
(`DartLean/Slop/Injectivity/SelfInjectiveSocle.lean`).  Where the right-handed one goes through
    Baer's
criterion for `Rᵐᵒᵖ` (which directly yields left multipliers) after lifting the family to `R`,
this one stays downstairs: `R ⧸ J(R)` is von Neumann regular
(`isVonNeumannRegular_quotient_jacobson_of_injective`, Utumi) and left CS
(`isCSRing_quotient_jacobson_of_injective`), and
`hasNatInterpolation_of_isVonNeumannRegular_of_isCSRing_of_semiArtinian` converts that, together
with the semi-Artinian data `T553` has anyway, into the interpolator. -/
theorem hasNatInterpolation_quotient_of_injective (hinj : Module.Injective R R)
    (hsa : P177.left (R ⧸ Ring.jacobson R))
    (hess : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      Ring.socle (R ⧸ Ring.jacobson R) ⊓ K ≠ ⊥) :
    HasNatInterpolation (R ⧸ Ring.jacobson R) :=
  hasNatInterpolation_of_isVonNeumannRegular_of_isCSRing_of_semiArtinian
    (isVonNeumannRegular_quotient_jacobson_of_injective hinj)
    (isCSRing_quotient_jacobson_of_injective hinj) hsa hess

end Bridge

end DartLean
