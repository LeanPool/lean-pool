/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.NakayamaPermutation
public import LeanPool.Dart.Proofs.Injectivity.SelfInjective
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # One-sided quasi-Frobenius rings are two-sided

A left Noetherian, left self-injective ring is right Noetherian and right self-injective. This is
the `symmetric` field of DART's `PROP_000019` (`P19`, quasi-Frobenius). Along the way: Faith's
theorem (left Noetherian + left self-injective ⟹ semiprimary), the left Kasch condition, Baer
patching over the double-annihilator conditions (`P19.injective_of_dual`), and the equality of the
two socles. -/

@[expose] public section



namespace DartLean

universe u

namespace P19

variable {R : Type u} [Ring R]

/-! ### `P19.symmetric` (left QF ⟹ right QF)

The classical proof (Lam, *Lectures on Modules and Rings*, §15) runs: (1) left QF ⟹ left
Artinian (Faith), then (2) the double-annihilator correspondence between left and right ideals of
an Artinian self-injective ring, then (3) transporting Noetherian-ness/self-injectivity to the
right side, the input for which is the left Kasch condition (the Nakayama permutation, proved in
`DartLean/Slop/Injectivity/NakayamaPermutation.lean`). All of it is formalized; nothing here is
    conditional
any more:

* `isArtinianRing_of_isSemiprimaryRing` — the Hopkins–Levitzki half of step (1): a left QF ring
  is left Artinian as soon as it is semiprimary. **Faith's theorem itself is now proved below**
  (`isSemiprimaryRing_of_injective`, see the `Faith` section), so step (1) is complete: a left
  Noetherian, left self-injective ring is semiprimary, hence left Artinian.
* `exists_eq_mul_of_leftAnn_le` / `leftAnn_le_iff_exists_eq_mul` — the elementwise core of
  step (2): in a left self-injective ring, `r(l(a)) = aR` for every `a` (the principal-right-
  ideal double-annihilator identity). These live in `DartLean/Slop/Injectivity/PInjective.lean`,
    where they
  are the annihilator form of `P95`; self-injectivity enters only through
  `pInjective_of_injective`.
* `exists_add_of_inf_rightAnn` — the Ikeda–Nakayama identity `r(A ⊓ B) = r(A) + r(B)` for left
  ideals of a left self-injective ring, elementwise. It, and everything it feeds
  (`exists_sum_of_leftAnn_le`, `exists_fin_leftAnn_eq`,
  `exists_sum_of_leftAnn_le_of_isArtinianRing`), now live in
    `DartLean/Slop/Injectivity/SelfInjective.lean`;
  this is the identity that extends the
  double annihilator from principal to finitely generated right ideals in the classical
  development.
* `exists_sum_of_leftAnn_le` / `leftAnn_le_iff_exists_sum` — that extension carried out:
  `r(l(T)) = T` for every *finitely generated* right ideal `T` (Nicholson–Yousif, Lemma 1.1),
  by induction from the two identities above.
* `leftAnnihilator` / `exists_fin_leftAnn_eq` / `exists_sum_of_leftAnn_le_of_isArtinianRing` — the
    rest
  of step (2), **conditional on `IsArtinianRing R`** (i.e. on the missing Faith's theorem): DCC
  on left ideals makes every left annihilator finitely determined, whence `r(l(T)) = T` for
  *all* right ideals `T`.
* `isNoetherianRing_op_of_isArtinianRing` — the `IsNoetherianRing Rᵐᵒᵖ` half of step (3),
  **conditional on `IsArtinianRing R`**: `T ↦ l(T)` is strictly antitone by the double
  annihilator, so DCC on left ideals transports to ACC on right ideals.
* `exists_mul_ne_zero_of_notMem` / `exists_eq_mul_of_rightAnn_le` — the *other* annihilator
  condition `l(r(L)) = L` for **arbitrary** left ideals `L` (elementwise), and its principal case
  `l(r(a)) = Ra` (right P-injectivity), **conditional on the left Kasch condition** (every maximal
  left ideal has nonzero right annihilator): the classical "`_R R` is a cogenerator" argument,
  via Baer's criterion applied to `n + s b ↦ s c₀` on `N ⊔ Rb` for `N ⊇ L` maximal avoiding `b`.
* `mem_of_forall_mul_eq_zero` / `exists_add_of_forall_mul_eq_zero` /
  `exists_mul_eq_of_forall_sum_eq_zero` / `injective_op_of_kasch` — step (3) proper: the
  right-hand Ikeda–Nakayama identity `l(aR ⊓ T) = l(a) + l(T)` (a formal consequence of the two
  double-annihilator conditions, which make `l`/`r` mutually inverse anti-isomorphisms between
  the two ideal lattices) patches an induction over a finite generating family of a right ideal
  into Baer's criterion for `Rᵐᵒᵖ`. **This closes right self-injectivity outright, given the left
  Kasch condition.** Since that argument uses *only* the two double-annihilator conditions, it is
  proved once and for all in the `Dual` section below (`exists_add_of_dual` /
  `exists_mul_eq_of_dual` / `injective_of_dual`), with the conditions as hypotheses; the two
  lemmas named here are its `inj`/`kasch` instances, and `T79`/`T80` are the other consumer.
* `exists_ne_zero_mul_self_of_isIdempotentElem` / `kasch_of_forall_jacobson_mul_eq_zero` — the
  left Kasch condition itself, reduced to the socle inclusion `Soc(R_R) ⊆ Soc(_R R)`
  (`xJ = 0 → Jx = 0`) — an alternative route, superseded by the Nakayama permutation below, but
  kept because the reduction is of independent interest: lift the idempotent splitting off `m/J`
  in the semisimple ring `R ⧸ J` along the nilpotent ideal `J`, and take the last nonzero term of
  `eR ⊇ eJ ⊇ eJ² ⊇ ⋯`.
* `exists_ne_zero_forall_mul_eq_zero` — the left Kasch condition itself, delegated to
  `exists_ne_zero_forall_mul_eq_zero_of_injective` in
    `DartLean/Slop/Injectivity/NakayamaPermutation.lean`:
  the principal indecomposables `R e` of the semiprimary ring `R` have simple tops, and (being
  injective and indecomposable, hence uniform) simple essential socles, so `Re ↦ Soc(Re)` is an
  injective — hence, the index set being finite, surjective — map on isomorphism classes of
  simple modules. This is the one place where self-injectivity is used in an essential way for
  the socle bookkeeping: the statement fails for general left Artinian rings (for upper
  triangular `2 × 2` matrices over a field the two socles are incomparable).
* `isMaximal_leftAnnihilator_of_isSimpleModule` / `jacobson_mul_eq_zero_of_mul_jacobson_eq_zero`
  — the classical socle identity `Soc(R_R) ⊆ Soc(_R R)` (`xJ = 0 → Jx = 0`), a consequence of
  the Kasch condition rather than an input to it: the left annihilator of a minimal right ideal
  is a *maximal* left ideal, and the right socle is the sum of the minimal right ideals. -/

/-- Hopkins–Levitzki reduction of step (1): a left Noetherian semiprimary ring is left Artinian.
Combined with Faith's theorem (`IsNoetherianRing R → Module.Injective R R → IsSemiprimaryRing
R`) this would give "left QF ⟹ left Artinian". -/
theorem isArtinianRing_of_isSemiprimaryRing (h : IsNoetherianRing R) [IsSemiprimaryRing R] :
    IsArtinianRing R :=
  isArtinianRing_iff.mpr (IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp h)

/-- **Right-Noetherian-ness, conditional on left-Artinian-ness**: a left Artinian, left
self-injective ring is right Noetherian. The map `T ↦ l(T)` from right ideals (`Ideal Rᵐᵒᵖ`) to
left ideals is antitone, and *strictly* so because the double-annihilator identity
`exists_sum_of_leftAnn_le_of_isArtinianRing` recovers `T` from `l(T)` (`r(l(T)) = T`); DCC on
left ideals therefore transports to ACC on right ideals along it. Combined with Faith's theorem
(`isSemiprimaryRing_of_injective` below) and `isArtinianRing_of_isSemiprimaryRing`, this closes
the `IsNoetherianRing Rᵐᵒᵖ` half of `P19.symmetric`. -/
theorem isNoetherianRing_op_of_isArtinianRing [IsArtinianRing R] (inj : Module.Injective R R) :
    IsNoetherianRing Rᵐᵒᵖ := by
  rw [isNoetherianRing_iff]
  refine isNoetherian_mk ?_
  have hanti : StrictAnti fun T : Ideal Rᵐᵒᵖ => leftAnnihilator {x : R | MulOpposite.op x ∈ T} := by
    intro T₁ T₂ hT
    refine lt_of_le_of_ne (fun w hw x hx => hw x (hT.le hx)) fun heq => ?_
    obtain ⟨b', hb'₂, hb'₁⟩ := IsConcreteLE.exists_of_lt hT
    -- `b'.unop ∈ r(l(T₂)) = r(l(T₁))`, so by the double annihilator `b'` lies in `T₁` after all.
    have hb : ∀ x : R, (∀ s ∈ {y : R | MulOpposite.op y ∈ T₁}, x * s = 0) →
        x * b'.unop = 0 := by
      intro x hx
      have hx₁ : x ∈ leftAnnihilator {y : R | MulOpposite.op y ∈ T₁} := hx
      have hx₂ : x ∈ leftAnnihilator {y : R | MulOpposite.op y ∈ T₂} := heq.ge hx₁
      exact mem_leftAnnihilator.mp hx₂ b'.unop (by simpa using hb'₂)
    obtain ⟨n, a, c, haS, hbc⟩ := exists_sum_of_leftAnn_le_of_isArtinianRing inj hb
    refine hb'₁ ?_
    have hrepr : b' = ∑ i, MulOpposite.op (c i) * MulOpposite.op (a i) := by
      rw [← MulOpposite.op_unop b', hbc]
      simp [MulOpposite.op_mul]
    rw [hrepr]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (haS i)
  exact hanti.wellFoundedGT

/-! ### The two double-annihilator conditions, taken as hypotheses

Everything above derives, from left self-injectivity plus the left Kasch condition, the two
double-annihilator conditions

* `l(r(L)) = L` for every left ideal `L` (`mem_of_forall_mul_eq_zero`), and
* `r(l(T)) = T` for every finitely generated right ideal `T` (`exists_sum_of_leftAnn_le`),

and from there on *only those two facts are used*. The section below isolates that second half:
taking the two conditions as hypotheses `hlr`/`hrl`, it derives Baer's criterion elementwise —
no injectivity, no Kasch condition and no chain condition anywhere in the argument. This is Lam,
*Lectures on Modules and Rings*, (15.3) and the (3) ⟹ (1) half of (15.1).

It has two consumers: `injective_op_of_kasch` below, which supplies `hlr`/`hrl` from
`inj`/`kasch`, and `DartLean.T79`/`DartLean.T80`, whose *hypothesis* is exactly the pair of
double-annihilator conditions (DART's `PROP_000091` on both sides), via `injective_of_dual`. -/

section Dual

/-- `l(r(a)) ⊆ Ra`, the principal case of `hlr`: if everything that `a` kills on the right is
also killed by `b` on the right, then `b` is a left multiple of `a`. -/
theorem exists_eq_mul_left_of_dual
    (hlr : ∀ (L : Ideal R) (b : R), (∀ c : R, (∀ x ∈ L, x * c = 0) → b * c = 0) → b ∈ L)
    {a b : R} (hab : ∀ t : R, a * t = 0 → b * t = 0) : ∃ c : R, b = c * a := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (hlr (Ideal.span {a}) b fun c hc => hab c (hc a (Ideal.subset_span (Set.mem_singleton a))))
  exact ⟨c, hc.symm⟩

/-- `r(l(a)) ⊆ aR`, the principal case of `hrl`. -/
theorem exists_eq_mul_right_of_dual
    (hrl : ∀ {n : ℕ} (a : Fin n → R) (b : R),
      (∀ x : R, (∀ i, x * a i = 0) → x * b = 0) → ∃ c : Fin n → R, b = ∑ i, a i * c i)
    {a b : R} (hab : ∀ x : R, x * a = 0 → x * b = 0) : ∃ c : R, b = a * c := by
  obtain ⟨c, hc⟩ := hrl (fun _ : Fin 1 => a) b fun x hx => hab x (hx 0)
  exact ⟨c 0, by simpa using hc⟩

/-- **The right-hand Ikeda–Nakayama identity** `l(aR ⊓ T) = l(a) + l(T)` for a principal right
ideal `aR` and a finitely generated right ideal `T = a₁R + ⋯ + aₙR`, elementwise (the inclusion
`⊇` is trivial). This is Lam (15.3), mirrored: `r(l(a) + l(T)) = r(l(a)) ⊓ r(l(T)) = aR ⊓ T` by
`hrl`, so anything killing `aR ⊓ T` lies in `l(r(l(a) + l(T))) = l(a) + l(T)` by `hlr`.

This is the identity that patches the two halves of the induction in `exists_mul_eq_of_dual`. -/
theorem exists_add_of_dual
    (hlr : ∀ (L : Ideal R) (b : R), (∀ c : R, (∀ x ∈ L, x * c = 0) → b * c = 0) → b ∈ L)
    (hrl : ∀ {n : ℕ} (a : Fin n → R) (b : R),
      (∀ x : R, (∀ i, x * a i = 0) → x * b = 0) → ∃ c : Fin n → R, b = ∑ i, a i * c i)
    {n : ℕ} (a : R) (as : Fin n → R) {c : R}
    (hc : ∀ (t : R) (s : Fin n → R), a * t = ∑ i, as i * s i → c * (a * t) = 0) :
    ∃ p q : R, c = p + q ∧ p * a = 0 ∧ ∀ i, q * as i = 0 := by
  have hmem : c ∈ leftAnnihilator ({a} : Set R) ⊔ leftAnnihilator (Set.range as) := by
    refine hlr _ _ fun y hy => ?_
    obtain ⟨t, ht⟩ : ∃ t, y = a * t :=
      exists_eq_mul_right_of_dual hrl fun x hx =>
        hy x (Submodule.mem_sup_left (mem_leftAnnihilator_singleton.mpr hx))
    obtain ⟨s, hs⟩ : ∃ s : Fin n → R, y = ∑ i, as i * s i :=
      hrl as y fun x hx =>
        hy x (Submodule.mem_sup_right (fun z hz => by obtain ⟨i, rfl⟩ := hz; exact hx i))
    rw [ht]
    exact hc t s (by rw [← ht, hs])
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hmem
  exact ⟨p, q, hpq.symm, mem_leftAnnihilator_singleton.mp hp, fun i => hq _ ⟨i, rfl⟩⟩

/-- **Baer's criterion on the right, elementwise**: if `(aᵢ), (bᵢ)` are finite families with
`∑ aᵢtᵢ = 0 → ∑ bᵢtᵢ = 0` (i.e. `aᵢ ↦ bᵢ` is a well-defined right-linear map on the right ideal
`a₁R + ⋯ + aₙR`), then that map is left multiplication by a single `c`.

The tail `a₂R + ⋯ + aₙR` is handled by the induction hypothesis, giving `c'`; the discrepancy
`d = b₁ - c'a₁` satisfies `r(a₁) ⊆ r(d)`, so `exists_eq_mul_left_of_dual` writes `d = c₀a₁`; and
`c₀` kills `a₁R ⊓ (a₂R + ⋯ + aₙR)`, so the right-hand Ikeda–Nakayama identity `exists_add_of_dual`
splits `c₀ = p + q` with `pa₁ = 0` and `q` killing the tail — whence `c' + q` works. -/
theorem exists_mul_eq_of_dual
    (hlr : ∀ (L : Ideal R) (b : R), (∀ c : R, (∀ x ∈ L, x * c = 0) → b * c = 0) → b ∈ L)
    (hrl : ∀ {n : ℕ} (a : Fin n → R) (b : R),
      (∀ x : R, (∀ i, x * a i = 0) → x * b = 0) → ∃ c : Fin n → R, b = ∑ i, a i * c i) :
    ∀ {n : ℕ} {a b : Fin n → R},
      (∀ t : Fin n → R, ∑ i, a i * t i = 0 → ∑ i, b i * t i = 0) →
      ∃ c : R, ∀ i, b i = c * a i := by
  intro n
  induction n with
  | zero => intro a b _; exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    intro a b hab
    -- The induction hypothesis on the tail `a₂R + ⋯ + aₙR`.
    have htail : ∀ t : Fin n → R, (∑ i, a i.succ * t i = 0) → ∑ i, b i.succ * t i = 0 := by
      intro t ht
      have h := hab (Fin.cons 0 t) (by rw [Fin.sum_univ_succ]; simpa using ht)
      rw [Fin.sum_univ_succ] at h
      simpa using h
    obtain ⟨c', hc'⟩ := ih htail
    -- `d = b₁ - c'a₁` has `r(a₁) ⊆ r(d)`, so `d = c₀a₁`.
    have hA : ∀ t : R, a 0 * t = 0 → (b 0 - c' * a 0) * t = 0 := by
      intro t ht
      have h := hab (Fin.cons t 0) (by rw [Fin.sum_univ_succ]; simp [ht])
      rw [Fin.sum_univ_succ] at h
      rw [sub_mul, mul_assoc, ht, mul_zero, sub_zero]
      simpa using h
    obtain ⟨c₀, hc₀⟩ := exists_eq_mul_left_of_dual hlr hA
    -- `c₀` kills `a₁R ⊓ (a₂R + ⋯ + aₙR)`.
    have hB : ∀ (t : R) (s : Fin n → R), a 0 * t = ∑ i, a i.succ * s i →
        c₀ * (a 0 * t) = 0 := by
      intro t s hts
      have h := hab (Fin.cons t (fun i => -s i)) ?_
      · rw [Fin.sum_univ_succ] at h
        simp only [Fin.cons_zero, Fin.cons_succ, mul_neg] at h
        rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at h
        have hb0 : b 0 * t = c' * (a 0 * t) := by
          rw [h, hts, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hc' i, mul_assoc]
        rw [← mul_assoc, ← hc₀, sub_mul, mul_assoc, ← hb0, sub_self]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_neg]
        rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
        exact hts
    obtain ⟨p, q, hpq, hpa, hq⟩ := exists_add_of_dual hlr hrl (a 0) (fun i => a i.succ) hB
    refine ⟨c' + q, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      have hqa : c₀ * a 0 = q * a 0 := by rw [hpq, add_mul, hpa, zero_add]
      have hd : b 0 - c' * a 0 = q * a 0 := by rw [hc₀, hqa]
      have : b 0 = c' * a 0 + q * a 0 := by rw [← hd]; abel
      rw [add_mul]
      exact this
    | succ j => rw [add_mul, hq j, add_zero]; exact hc' j

/-- **Baer's criterion for `_R R`, from its elementwise form.** Over a left Noetherian ring every
left ideal is `Ra₁ + ⋯ + Raₙ`, so an `R`-linear `g : L →ₗ[R] R` is determined by the values
`bᵢ = g aᵢ`, and `g` is right multiplication by `c` as soon as the elementwise statement `H`
produces such a `c` from the compatibility relations satisfied by `(aᵢ), (bᵢ)`. -/
theorem injective_of_forall_exists_mul_eq [IsNoetherianRing R]
    (H : ∀ {n : ℕ} (a b : Fin n → R),
      (∀ t : Fin n → R, ∑ i, t i * a i = 0 → ∑ i, t i * b i = 0) → ∃ c : R, ∀ i, b i = a i * c) :
    Module.Injective R R := by
  have : IsNoetherian R R := ‹IsNoetherianRing R›
  refine Module.Baer.injective ?_
  intro I g
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have hmem : ∀ i, s i ∈ I := fun i => hs ▸ Submodule.subset_span (Set.mem_range_self i)
  set b : Fin n → R := fun i => (g ⟨s i, hmem i⟩ : R) with hb
  -- Well-definedness of `sᵢ ↦ bᵢ`, read off from linearity of `g`.
  have hcompat : ∀ t : Fin n → R, ∑ i, t i * s i = 0 → ∑ i, t i * b i = 0 := by
    intro t ht
    have hz : (∑ i, t i • (⟨s i, hmem i⟩ : I)) = 0 := by
      refine Submodule.coe_eq_zero.mp ?_
      push_cast
      simpa using ht
    have hgz := congrArg g hz
    rw [map_sum, map_zero] at hgz
    simp only [map_smul] at hgz
    simpa [hb, smul_eq_mul] using hgz
  obtain ⟨c, hc⟩ := H s b hcompat
  refine ⟨LinearMap.toSpanSingleton R R c, ?_⟩
  have key : ∀ x ∈ Submodule.span R (Set.range s), ∀ hx' : x ∈ I,
      LinearMap.toSpanSingleton R R c x = g ⟨x, hx'⟩ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hxm =>
      obtain ⟨i, rfl⟩ := hxm
      intro hx'
      have hsub : (⟨s i, hx'⟩ : I) = ⟨s i, hmem i⟩ := rfl
      rw [hsub, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact (hc i).symm
    | zero =>
      intro hx'
      rw [show (⟨(0 : R), hx'⟩ : I) = 0 from rfl, map_zero, map_zero]
    | add x y hx hy hxg hyg =>
      intro hxy
      have hxI : x ∈ I := hs ▸ hx
      have hyI : y ∈ I := hs ▸ hy
      have hsub : (⟨x + y, hxy⟩ : I) = ⟨x, hxI⟩ + ⟨y, hyI⟩ := rfl
      rw [hsub]
      simp only [map_add]
      rw [hxg hxI, hyg hyI]
    | smul r x hx hxg =>
      intro hrx
      have hxI : x ∈ I := hs ▸ hx
      have hsub : (⟨r • x, hrx⟩ : I) = r • (⟨x, hxI⟩ : I) := rfl
      rw [hsub]
      simp only [map_smul]
      rw [hxg hxI]
  intro x hx
  exact key x (hs ▸ hx) hx

/-- **Lam (15.1), (3) ⟹ (1)**, mirrored to the left-handed convention of this repo: a left
Noetherian ring satisfying both double-annihilator conditions

* `hlr` : `l(r(L)) ⊆ L` for every left ideal `L` (DART's `PROP_000091` on the left), and
* `hrl` : `r(l(T)) ⊆ T` for every right ideal `T`, phrased as `l(r(T)) ⊆ T` for left ideals of
  `Rᵐᵒᵖ` (DART's `PROP_000091` on the right),

is left self-injective. No self-injectivity, Kasch condition or Artinian hypothesis is used: the
whole argument is `exists_mul_eq_of_dual` applied to `Rᵐᵒᵖ` (where the two conditions swap roles)
fed into Baer's criterion for `_R R`. -/
theorem injective_of_dual [IsNoetherianRing R]
    (hlr : ∀ (L : Ideal R) (b : R), (∀ c : R, (∀ x ∈ L, x * c = 0) → b * c = 0) → b ∈ L)
    (hrl : ∀ (T : Ideal Rᵐᵒᵖ) (b : Rᵐᵒᵖ),
      (∀ c : Rᵐᵒᵖ, (∀ x ∈ T, x * c = 0) → b * c = 0) → b ∈ T) :
    Module.Injective R R := by
  -- `hlr`, transported to `Rᵐᵒᵖ`: `r(l(T)) ⊆ T` for finitely generated right ideals of `Rᵐᵒᵖ`,
  -- i.e. `l(r(L)) ⊆ L` for finitely generated *left* ideals of `R`.
  have hrl' : ∀ {n : ℕ} (a : Fin n → Rᵐᵒᵖ) (bb : Rᵐᵒᵖ),
      (∀ x : Rᵐᵒᵖ, (∀ i, x * a i = 0) → x * bb = 0) →
      ∃ c : Fin n → Rᵐᵒᵖ, bb = ∑ i, a i * c i := by
    intro n a bb hab
    have hmemspan : bb.unop ∈ Ideal.span (Set.range fun i => (a i).unop) := by
      refine hlr _ _ fun y hy => ?_
      have h := hab (MulOpposite.op y) fun i => ?_
      · have h0 : MulOpposite.op (bb.unop * y) = 0 := by
          rw [MulOpposite.op_mul, MulOpposite.op_unop]; exact h
        exact (MulOpposite.op_eq_zero_iff _).mp h0
      · have hz : (a i).unop * y = 0 := hy _ (Ideal.subset_span (Set.mem_range_self i))
        have h0 : MulOpposite.op ((a i).unop * y) = 0 := (MulOpposite.op_eq_zero_iff _).mpr hz
        rw [MulOpposite.op_mul, MulOpposite.op_unop] at h0
        exact h0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmemspan
    refine ⟨fun i => MulOpposite.op (c i), ?_⟩
    rw [← MulOpposite.op_unop bb, ← hc]
    simp [MulOpposite.op_mul, Finset.op_sum]
  refine injective_of_forall_exists_mul_eq fun a b hab => ?_
  have habop : ∀ t : Fin _ → Rᵐᵒᵖ, ∑ i, MulOpposite.op (a i) * t i = 0 →
      ∑ i, MulOpposite.op (b i) * t i = 0 := by
    intro t ht
    have ht' : ∑ i, (t i).unop * a i = 0 := by
      have h := congrArg MulOpposite.unop ht
      simpa [Finset.unop_sum] using h
    have h := congrArg MulOpposite.op (hab (fun i => (t i).unop) ht')
    simpa [Finset.op_sum, MulOpposite.op_mul] using h
  obtain ⟨c, hc⟩ := exists_mul_eq_of_dual (R := Rᵐᵒᵖ) hrl hrl' habop
  refine ⟨c.unop, fun i => ?_⟩
  have h := hc i
  rw [show c * MulOpposite.op (a i) = MulOpposite.op (a i * c.unop) by
    simp [MulOpposite.op_mul]] at h
  exact MulOpposite.op_injective h

end Dual

/-- **A left ideal maximal among those containing `L` and avoiding `b`**, by Zorn's lemma.

The supremum of a chain of left ideals avoiding `b` is their union, so it again avoids `b`; Zorn
therefore applies with **no chain condition on `R`**.  This replaces the appeal to ACC in the
classical form of `exists_mul_ne_zero_of_notMem` below. -/
theorem exists_le_maximal_notMem {L : Ideal R} {b : R} (hb : b ∉ L) :
    ∃ N : Ideal R, L ≤ N ∧ b ∉ N ∧ ∀ I : Ideal R, L ≤ I → b ∉ I → ¬ N < I := by
  have hchains : ∀ c ⊆ {N : Ideal R | L ≤ N ∧ b ∉ N}, IsChain (· ≤ ·) c →
      ∃ ub ∈ {N : Ideal R | L ≤ N ∧ b ∉ N}, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hchain
    rcases c.eq_empty_or_nonempty with rfl | ⟨y, hyc⟩
    · exact ⟨L, ⟨le_rfl, hb⟩, by simp⟩
    · refine ⟨sSup c, ⟨(hcs hyc).1.trans (le_sSup hyc), fun hmem => ?_⟩, fun z hz => le_sSup hz⟩
      obtain ⟨w, hwc, hbw⟩ := (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hchain.directedOn).1 hmem
      exact (hcs hwc).2 hbw
  obtain ⟨N, hN⟩ := zorn_le₀ {N : Ideal R | L ≤ N ∧ b ∉ N} hchains
  exact ⟨N, hN.1.1, hN.1.2, fun I hLI hbI hlt => absurd (hN.2 ⟨hLI, hbI⟩ hlt.le) (not_le_of_gt hlt)⟩

/-- **The cogenerator lemma: `l(r(L)) = L` for all left ideals, conditional on the left Kasch
condition.** If a left Noetherian, left self-injective ring satisfies the *left Kasch condition*
(`kasch`: every maximal left ideal has a nonzero right annihilator, equivalently every simple left
module embeds in `R`), then for every left ideal `L` and every `b ∉ L` there is a `c`
right-annihilating `L` with `b * c ≠ 0` — elementwise, this is exactly the second
double-annihilator condition `l(r(L)) = L` for **arbitrary** left ideals `L` (the containment
`L ⊆ l(r(L))` being trivial), the missing half of the annihilator correspondence needed for
`P19.symmetric` (Lam, *Lectures on Modules and Rings*, §15; Nicholson–Yousif, *Quasi-Frobenius
Rings*, §1.5 — this is the classical "`_R R` is a cogenerator" argument).

**No chain condition is used.**  The classical statement asks for `R` left Noetherian, but the
only thing ACC ever did here was produce a left ideal maximal among those containing `L` and
avoiding `b`, and Zorn's lemma produces that in any ring (`exists_le_maximal_notMem`).  Dropping
the hypothesis is what makes this lemma usable in `DartLean/Slop/Injectivity/FaithMixed.lean`,
    where left
Noetherian-ness is the *conclusion* being proved.

Proof: pick `N ⊇ L` maximal with `b ∉ N` (Zorn), so `m := (N : b)` is a *maximal* left ideal
(if `x ∉ m` then `N ⊊ N + R(xb)` forces `b ∈ N + R(xb)`, whence `1 - sx ∈ m`). The Kasch
condition gives `c₀ ≠ 0` with `m c₀ = 0`. Then `n + s b ↦ s c₀` is a well-defined left-linear
map `N ⊔ Rb → R` (well-defined exactly because `s b ∈ N → s ∈ m → s c₀ = 0`), which Baer's
criterion extends to right multiplication by some `c`: then `L c ⊆ N c = 0` and
`b c = c₀ ≠ 0`. -/
theorem exists_mul_ne_zero_of_notMem (inj : Module.Injective R R)
    (kasch : ∀ m : Ideal R, m.IsMaximal → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0)
    {L : Ideal R} {b : R} (hb : b ∉ L) :
    ∃ c : R, (∀ x ∈ L, x * c = 0) ∧ b * c ≠ 0 := by
  -- A maximal `N ⊇ L` with `b ∉ N`, by Zorn.
  obtain ⟨N, hLN, hbN, hNmax⟩ := exists_le_maximal_notMem hb
  -- `m := (N : b)` is a maximal left ideal.
  let m : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R b) N
  have hmemm : ∀ x : R, x ∈ m ↔ x * b ∈ N := fun x => by
    simp [m, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hbN (by simpa using (hmemm 1).mp h1), fun J x hmJ hxm hxJ => ?_⟩
    have hxbN : x * b ∉ N := fun h => hxm ((hmemm x).mpr h)
    have hlt : N < N ⊔ Ideal.span {x * b} :=
      lt_of_le_of_ne le_sup_left fun heq =>
        hxbN (heq ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have hbmem : b ∈ N ⊔ Ideal.span {x * b} := by
      by_contra hcon
      exact hNmax _ (hLN.trans le_sup_left) hcon hlt
    obtain ⟨n, hn, y, hy, hnyb⟩ := Submodule.mem_sup.mp hbmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hy
    have h1sx : (1 - s * x) ∈ m := by
      rw [hmemm]
      have heq : (1 - s * x) * b = n := by
        rw [sub_mul, one_mul, mul_assoc, hs, ← hnyb]
        abel
      rw [heq]
      exact hn
    have hone : (1 : R) = (1 - s * x) + s * x := by abel
    rw [hone]
    exact J.add_mem (hmJ h1sx) (J.mul_mem_left s hxJ)
  obtain ⟨c₀, hc₀ne, hc₀⟩ := kasch m hm
  -- The map `n + s b ↦ s c₀` on `N ⊔ Rb`, extended to `R` by Baer's criterion.
  have baer : Module.Baer R R := Module.Baer.iff_injective.mpr inj
  let π : ↥N × R →ₗ[R] R := LinearMap.coprod N.subtype (LinearMap.toSpanSingleton R R b)
  let f₀ : ↥N × R →ₗ[R] R := (LinearMap.toSpanSingleton R R c₀).comp (LinearMap.snd R ↥N R)
  have hker : LinearMap.ker π ≤ LinearMap.ker f₀ := by
    rintro ⟨n, s⟩ h
    rw [LinearMap.mem_ker] at h ⊢
    have hsum : (n : R) + s * b = 0 := by
      simpa [π, LinearMap.toSpanSingleton_apply, smul_eq_mul] using h
    have hsb : s * b ∈ N := by
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact N.neg_mem n.property
    simpa [f₀, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hc₀ s ((hmemm s).mpr hsb)
  let g₁ : ↥(LinearMap.range π) →ₗ[R] R :=
    (Submodule.liftQ (LinearMap.ker π) f₀ hker).comp
      (LinearMap.quotKerEquivRange π).symm.toLinearMap
  have hg₁ : ∀ p : ↥N × R, g₁ ⟨π p, LinearMap.mem_range_self π p⟩ = f₀ p := by
    intro p
    change (Submodule.liftQ (LinearMap.ker π) f₀ hker)
      ((LinearMap.quotKerEquivRange π).symm ⟨π p, LinearMap.mem_range_self π p⟩) = f₀ p
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  obtain ⟨G, hG⟩ := baer (LinearMap.range π) g₁
  set c := G 1 with hcdef
  have hlin : ∀ w : R, G w = w * c := by
    intro w
    conv_lhs => rw [show w = w • (1 : R) by simp]
    rw [map_smul, smul_eq_mul]
  refine ⟨c, fun x hxL => ?_, ?_⟩
  · have hxN : x ∈ N := hLN hxL
    have hmem : x ∈ LinearMap.range π := ⟨(⟨x, hxN⟩, 0), by simp [π]⟩
    have h1 : G x = g₁ ⟨x, hmem⟩ := hG x hmem
    have h2 : g₁ ⟨x, hmem⟩ = 0 := by
      have heq : (⟨x, hmem⟩ : LinearMap.range π)
          = ⟨π (⟨x, hxN⟩, 0), LinearMap.mem_range_self π _⟩ := by
        ext; simp [π]
      rw [heq, hg₁]
      simp [f₀]
    rw [← hlin, h1, h2]
  · have hmem : b ∈ LinearMap.range π := ⟨(0, 1), by
      simp [π, LinearMap.toSpanSingleton_apply]⟩
    have h1 : G b = g₁ ⟨b, hmem⟩ := hG b hmem
    have h2 : g₁ ⟨b, hmem⟩ = c₀ := by
      have heq : (⟨b, hmem⟩ : LinearMap.range π)
          = ⟨π ((0 : ↥N), (1 : R)), LinearMap.mem_range_self π _⟩ := by
        ext; simp [π, LinearMap.toSpanSingleton_apply]
      rw [heq, hg₁]
      simp [f₀, LinearMap.toSpanSingleton_apply]
    rw [← hlin, h1, h2]
    exact hc₀ne

/-- **Right P-injectivity, conditional on the left Kasch condition**: in a left Noetherian, left
self-injective ring satisfying the left Kasch condition, `r(a) ⊆ r(b)` forces `b ∈ Ra` — the
elementwise principal case `l(r(a)) = Ra` of the second double-annihilator condition, mirroring
`exists_eq_mul_of_leftAnn_le`. This is the base case that right Baer's criterion for principal
right ideals needs (Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 1.1 dualized).

The same statement with the double-annihilator condition taken as a hypothesis instead of being
derived from `inj`/`kasch` is `exists_eq_mul_left_of_dual`, which is what the induction below
actually calls. -/
theorem exists_eq_mul_of_rightAnn_le (inj : Module.Injective R R)
    (kasch : ∀ m : Ideal R, m.IsMaximal → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0)
    {a b : R} (hab : ∀ t : R, a * t = 0 → b * t = 0) : ∃ c : R, b = c * a := by
  by_contra hcon
  push Not at hcon
  have hb : b ∉ Ideal.span {a} := fun h => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
    exact hcon c hc.symm
  obtain ⟨c, hLc, hbc⟩ := exists_mul_ne_zero_of_notMem inj kasch hb
  refine hbc (hab c (hLc a (Ideal.subset_span (Set.mem_singleton a))))

/-! ### Faith's theorem: a left Noetherian, left self-injective ring is semiprimary

The classical proof (Lam, *Lectures on Modules and Rings*, 15.1, via 13.2 and 7.15) formalized
below. **Note**: an earlier plan ("prove `R` itself is nonsingular, then apply `T219`") is
mathematically wrong — `ℤ/4` is quasi-Frobenius with *nonzero* singular ideal `(2)`. The correct
route works modulo the Jacobson radical:

The singular-ideal half of the argument now lives in `DartLean/Slop/Annihilators/Singular.lean`,
    which this
file uses:

* `exists_isEssential_leftAnnihilator_sub` — the Utumi core, i.e. `T219`'s proof with the final
  nonsingularity step deleted: in a left self-injective ring, for every `a` there is `x` with
  `a - a*x*a` in the *singular ideal* `Z(_R R) = {z | l.ann(z) essential}` (rather than `= 0`).
* `mem_jacobson_of_isEssential_leftAnnihilator` / `isEssential_leftAnnihilator_of_mem_jacobson`
  — Utumi's theorem `Z(_R R) = J(R)` for left self-injective `R` (Lam 13.2), elementwise, both
  directions via Baer's criterion plus quasi-regularity.
* `isNilpotent_of_forall_isEssential_leftAnnihilator` — Mewborn–Winton (Lam 7.15, left-handed):
  with ACC, a right-absorbing ideal all of whose elements have essential left annihilator is
  nilpotent.

The two pieces that remain here are:
* `isSemiprimaryRing_of_injective` — **Faith's theorem**, assembling the above:
  `R/J` is von Neumann regular (Utumi core + `Z ⊆ J`) and Noetherian, hence semisimple, and `J`
  is nilpotent (Mewborn–Winton applied through `J ⊆ Z`). -/

section Faith

/-- **Faith's theorem** (Lam, *Lectures on Modules and Rings*, 15.1): a left Noetherian, left
self-injective ring is semiprimary. `R/J` is von Neumann regular (the Utumi core produces
`a - a*x*a` in the singular ideal, which is contained in `J`), Noetherian, hence semisimple; and
`J` is nilpotent by Mewborn–Winton, since `J` is contained in the singular ideal. Combined with
`isArtinianRing_of_isSemiprimaryRing` this yields "left QF ⟹ left Artinian", step (1) of the
left-right symmetry proof for quasi-Frobenius rings. -/
theorem isSemiprimaryRing_of_injective (hnoeth : IsNoetherianRing R)
    (inj : Module.Injective R R) : IsSemiprimaryRing R := by
  have := hnoeth
  constructor
  · have : IsNoetherianRing (R ⧸ Ring.jacobson R) :=
      isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk (Ring.jacobson R))
        Ideal.Quotient.mk_surjective
    refine isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular fun ā => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ā
    obtain ⟨x, hx⟩ := exists_isEssential_leftAnnihilator_sub inj a
    have hmem : a - a * x * a ∈ Ring.jacobson R :=
      mem_jacobson_of_isEssential_leftAnnihilator inj hx
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    have h0 : Ideal.Quotient.mk (Ring.jacobson R) (a - a * x * a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
    exact h0
  · exact isNilpotent_of_forall_isEssential_leftAnnihilator
      (fun a ha r => Ideal.mul_mem_right r _ ha)
      fun a ha => isEssential_leftAnnihilator_of_mem_jacobson inj ha

end Faith

/-! ### The left Kasch condition

`exists_ne_zero_forall_mul_eq_zero` below is the statement itself, proved by the Nakayama
permutation in `DartLean/Slop/Injectivity/NakayamaPermutation.lean`.
    `kasch_of_forall_jacobson_mul_eq_zero`
is an alternative, self-contained reduction of it to the socle identity
`Soc(R_R) ⊆ Soc(_R R)`, i.e. `l(J) ⊆ r(J)` — the converse implication (Kasch ⟹ that socle
identity) is proved in the `Socles` section at the end of this file. -/

section Kasch

variable [IsArtinianRing R]

/-- In a ring with nilpotent Jacobson radical `J`, every nonzero idempotent `e` supports a
nonzero element of the *right* socle: take `x` in the last nonzero term of the descending chain
`eR ⊇ eJ ⊇ eJ² ⊇ ⋯ ⊇ eJᵏ = 0`. Then `x = ex` and `xJ = 0`. -/
theorem exists_ne_zero_mul_self_of_isIdempotentElem {e : R} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) :
    ∃ x : R, x ≠ 0 ∧ e * x = x ∧ ∀ j ∈ Ring.jacobson R, x * j = 0 := by
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have aux : ∀ (n : ℕ) (z : R), (∀ w ∈ (Ring.jacobson R) ^ n, e * z * w = 0) → e * z ≠ 0 →
      ∃ x : R, x ≠ 0 ∧ e * x = x ∧ ∀ j ∈ Ring.jacobson R, x * j = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz hne
      exact absurd (by simpa using hz 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)) hne
    | succ n ih =>
      intro z hz hne
      by_cases hj : ∀ j ∈ Ring.jacobson R, e * z * j = 0
      · exact ⟨e * z, hne, by rw [← mul_assoc, he.eq], hj⟩
      · push Not at hj
        obtain ⟨j, hjJ, hjne⟩ := hj
        refine ih (z * j) (fun w hw => ?_) (by rwa [← mul_assoc])
        have hjw : j * w ∈ (Ring.jacobson R) ^ (n + 1) := by
          rw [Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul hjJ hw
        rw [← mul_assoc e z j, mul_assoc (e * z) j w]
        exact hz _ hjw
  refine aux k 1 (fun w hw => ?_) (by simpa using he0)
  rw [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at hw
  simp [hw]

/-- **Reduction of the left Kasch condition to `Soc(R_R) ⊆ Soc(_R R)`.** For a left Artinian
ring, if every element killed by the Jacobson radical on the right is killed by it on the left
(`l(J) ⊆ r(J)`, i.e. the right socle is contained in the left socle — an identity that holds in
any quasi-Frobenius ring and fails for, say, upper triangular matrices), then every maximal left
ideal has nonzero right annihilator.

Proof: `J ≤ m` and `R ⧸ J` is semisimple, so `m/J` has a complement, generated by an idempotent
`1 - ε`; lifting idempotents along the nilpotent ideal `J` gives an idempotent `f ∈ R` with
`m ⊆ Rf + J`, and `e = 1 - f` is a nonzero idempotent. Pick `x ≠ 0` with `x = ex`, `xJ = 0`
(`exists_ne_zero_mul_self_of_isIdempotentElem`); the hypothesis upgrades this to `Jx = 0`, and
then `m x ⊆ Rfx + Jx = 0` because `fx = (1 - e)x = 0`. -/
theorem kasch_of_forall_jacobson_mul_eq_zero
    (hsoc : ∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) → ∀ j ∈ Ring.jacobson R, j * x = 0)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0 := by
  have hmax := hm
  have hJm : Ring.jacobson R ≤ m := Ring.jacobson_le_of_isMaximal m
  have hpsurj : Function.Surjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    Ideal.Quotient.mk_surjective
  -- The image `m/J` of `m` in the semisimple ring `R ⧸ J`.
  let M : Ideal (R ⧸ Ring.jacobson R) :=
    { carrier := {y | ∃ x ∈ m, Ideal.Quotient.mk _ x = y}
      zero_mem' := ⟨0, m.zero_mem, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, m.add_mem hx hy, map_add _ x y⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨d, rfl⟩ := hpsurj c
        exact ⟨d * x, m.mul_mem_left d hx, map_mul _ d x⟩ }
  have hmemM : ∀ z ∈ m, (Ideal.Quotient.mk (Ring.jacobson R) z) ∈ M := fun z hz => ⟨z, hz, rfl⟩
  -- Split `m/J` off as a direct summand and read off the complementary idempotent.
  obtain ⟨B, hB⟩ := exists_isCompl M
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hB.sup_eq_top.ge Submodule.mem_top)
  have hfix : ∀ z ∈ M, z * a = z := by
    intro z hz
    have hzb : z * b = z - z * a := by rw [eq_sub_of_add_eq' hab, mul_sub, mul_one]
    have h1 : z * b ∈ M := by
      rw [hzb]
      exact Submodule.sub_mem _ hz (Ideal.mul_mem_left _ _ ha)
    have h2 : z * b ∈ B := Ideal.mul_mem_left _ _ hb
    have h3 : z * b = 0 := by
      have hbot := hB.inf_eq_bot
      rw [Submodule.eq_bot_iff] at hbot
      exact hbot _ ⟨h1, h2⟩
    have h4 : z = z * a + z * b := by rw [← mul_add, hab, mul_one]
    rw [h3, add_zero] at h4
    exact h4.symm
  have haidem : IsIdempotentElem a := hfix a ha
  -- Lift `a` to an idempotent `f ∈ R` along the nilpotent ideal `J`.
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have hnil : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x := by
    intro x hx
    refine ⟨k, ?_⟩
    have hxJ : x ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hxk : x ^ k ∈ (Ring.jacobson R) ^ k := Ideal.pow_mem_pow hxJ k
    rw [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at hxk
    exact hxk
  obtain ⟨f, hfidem, hfa⟩ :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk (Ring.jacobson R)) hnil a
      (RingHom.mem_range.mpr (hpsurj a)) haidem
  have heidem : IsIdempotentElem (1 - f) := hfidem.one_sub
  have he0 : (1 : R) - f ≠ 0 := by
    intro h
    have hf1 : f = 1 := by rw [sub_eq_zero] at h; exact h.symm
    have ha1 : a = 1 := by rw [← hfa, hf1, map_one]
    obtain ⟨y, hy, hy1⟩ : ∃ x ∈ m, Ideal.Quotient.mk (Ring.jacobson R) x = (1 : _) := ha1 ▸ ha
    have h1y : (1 : R) - y ∈ Ring.jacobson R :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hy1, sub_self])
    exact hmax.ne_top (m.eq_top_of_isUnit_mem (by simpa using m.add_mem (hJm h1y) hy) isUnit_one)
  -- A nonzero `x ∈ (1-f)R` killed by `J` on the right, hence (by hypothesis) on the left too.
  obtain ⟨x, hx0, hex, hxJ⟩ := exists_ne_zero_mul_self_of_isIdempotentElem heidem he0
  refine ⟨x, hx0, fun z hz => ?_⟩
  have hzq : Ideal.Quotient.mk (Ring.jacobson R) z * a = Ideal.Quotient.mk _ z :=
    hfix _ (hmemM z hz)
  have hzf : z - z * f ∈ Ring.jacobson R :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, hfa, hzq, sub_self])
  have hfx : f * x = 0 := by
    have h := hex
    rw [sub_mul, one_mul] at h
    exact sub_eq_self.mp h
  have hsplit : z * x = (z - z * f) * x + z * (f * x) := by
    rw [sub_mul, mul_assoc]
    abel
  rw [hsplit, hfx, mul_zero, add_zero, hsoc x hxJ _ hzf]

end Kasch

/-- **The left Kasch condition for a left Artinian, left self-injective ring**: every maximal
left ideal `m` has a nonzero right annihilator, i.e. the simple module `R ⧸ m` embeds in `_R R`.

This is the **Nakayama permutation**, proved in
    `DartLean/Slop/Injectivity/NakayamaPermutation.lean`: the
principal indecomposables `R e` of a semiprimary ring have simple tops, and — for a left
self-injective ring — are injective hulls of their simple socles, so "socle of" is an injective,
hence surjective, self-map of the finite set of isomorphism classes of simple modules. -/
theorem exists_ne_zero_forall_mul_eq_zero [IsArtinianRing R] (inj : Module.Injective R R)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0 :=
  exists_ne_zero_forall_mul_eq_zero_of_injective inj m hm

/-! ### From the left Kasch condition to right self-injectivity

The Baer patching argument that turns the two double-annihilator conditions into right
self-injectivity. Everything in this section is conditional on the same `kasch` hypothesis as
`exists_mul_ne_zero_of_notMem`; `injective_op_of_kasch` is the assembled statement. -/

section RightInjective

/-- `l(r(L)) ⊆ L` for an arbitrary left ideal `L` (the reverse inclusion is trivial), conditional
on the left Kasch condition: the contrapositive of `exists_mul_ne_zero_of_notMem`. -/
theorem mem_of_forall_mul_eq_zero (inj : Module.Injective R R)
    (kasch : ∀ m : Ideal R, m.IsMaximal → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0)
    {L : Ideal R} {b : R} (hb : ∀ c : R, (∀ x ∈ L, x * c = 0) → b * c = 0) : b ∈ L := by
  by_contra h
  obtain ⟨c, hLc, hbc⟩ := exists_mul_ne_zero_of_notMem inj kasch h
  exact hbc (hb c hLc)

/-- **The right-hand Ikeda–Nakayama identity** `l(aR ⊓ T) = l(a) + l(T)` for a principal right
ideal `aR` and a finitely generated right ideal `T = a₁R + ⋯ + aₙR`, elementwise (the inclusion
`⊇` is trivial). Conditional on the left Kasch condition, since it is deduced from
`l(r(L)) = L` applied to `L = l(a) + l(T)`: indeed `r(L) = r(l(a)) ⊓ r(l(T)) = aR ⊓ T` by the
*left-hand* double annihilator (`exists_eq_mul_of_leftAnn_le` and `exists_sum_of_leftAnn_le`),
so any `c` killing `aR ⊓ T` lies in `l(r(L)) = L`.

This is the `inj`/`kasch` instance of `exists_add_of_dual`: the two double-annihilator conditions
that the general lemma takes as hypotheses are `mem_of_forall_mul_eq_zero` (the cogenerator
lemma) and `exists_sum_of_leftAnn_le` (Nicholson–Yousif Lemma 1.1). -/
theorem exists_add_of_forall_mul_eq_zero (inj : Module.Injective R R)
    (kasch : ∀ m : Ideal R, m.IsMaximal → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0)
    {n : ℕ} (a : R) (as : Fin n → R) {c : R}
    (hc : ∀ (t : R) (s : Fin n → R), a * t = ∑ i, as i * s i → c * (a * t) = 0) :
    ∃ p q : R, c = p + q ∧ p * a = 0 ∧ ∀ i, q * as i = 0 :=
  exists_add_of_dual (fun _ _ h => mem_of_forall_mul_eq_zero inj kasch h)
    (fun _ _ h => exists_sum_of_leftAnn_le inj h) a as hc


/-- **Baer's criterion on the right, elementwise**: if `(aᵢ), (bᵢ)` are finite families with
`∑ aᵢtᵢ = 0 → ∑ bᵢtᵢ = 0` (i.e. `aᵢ ↦ bᵢ` is a well-defined right-linear map on the right ideal
`a₁R + ⋯ + aₙR`), then that map is left multiplication by a single `c`.

This is the `inj`/`kasch` instance of `exists_mul_eq_of_dual`, whose proof is the induction
described there; self-injectivity and the Kasch condition enter only through the two
double-annihilator conditions `mem_of_forall_mul_eq_zero` and `exists_sum_of_leftAnn_le`. -/
theorem exists_mul_eq_of_forall_sum_eq_zero (inj : Module.Injective R R)
    (kasch : ∀ m : Ideal R, m.IsMaximal → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0) :
    ∀ {n : ℕ} {a b : Fin n → R},
      (∀ t : Fin n → R, ∑ i, a i * t i = 0 → ∑ i, b i * t i = 0) →
      ∃ c : R, ∀ i, b i = c * a i :=
  exists_mul_eq_of_dual (fun _ _ h => mem_of_forall_mul_eq_zero inj kasch h)
    (fun _ _ h => exists_sum_of_leftAnn_le inj h)

/-- **Right self-injectivity, conditional on the left Kasch condition**: a left Artinian, left
Noetherian, left self-injective ring satisfying the left Kasch condition is right self-injective.

Right Noetherian-ness (`isNoetherianRing_op_of_isArtinianRing`) makes every right ideal finitely
generated, so Baer's criterion for `Rᵐᵒᵖ` reduces to the elementwise statement
`exists_mul_eq_of_forall_sum_eq_zero`. -/
theorem injective_op_of_kasch [IsArtinianRing R] (inj : Module.Injective R R)
    (kasch : ∀ m : Ideal R, m.IsMaximal → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0) :
    Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := by
  have : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ :=
    isNoetherianRing_iff.mp (isNoetherianRing_op_of_isArtinianRing inj)
  refine Module.Baer.injective ?_
  intro I g
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have hmem : ∀ i, s i ∈ I := fun i => hs ▸ Submodule.subset_span (Set.mem_range_self i)
  set a : Fin n → R := fun i => (s i).unop with ha
  set b : Fin n → R := fun i => (g ⟨s i, hmem i⟩).unop with hb
  -- Well-definedness of `aᵢ ↦ bᵢ`, read off from linearity of `g`.
  have hcompat : ∀ t : Fin n → R, ∑ i, a i * t i = 0 → ∑ i, b i * t i = 0 := by
    intro t ht
    have hz : (∑ i, MulOpposite.op (t i) • (⟨s i, hmem i⟩ : I)) = 0 := by
      refine Submodule.coe_eq_zero.mp ?_
      push_cast
      rw [← MulOpposite.op_zero, ← ht, Finset.op_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [ha]
    have hgz := congrArg g hz
    rw [map_sum, map_zero] at hgz
    simp only [map_smul] at hgz
    have h2 : MulOpposite.op (∑ i, b i * t i) = 0 := by
      rw [Finset.op_sum, ← hgz]
      exact Finset.sum_congr rfl fun i _ => by simp [hb]
    exact MulOpposite.op_injective (h2.trans (MulOpposite.op_zero (α := R)).symm)
  obtain ⟨c, hc⟩ := exists_mul_eq_of_forall_sum_eq_zero inj kasch hcompat
  refine ⟨LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op c), ?_⟩
  have key : ∀ x ∈ Submodule.span Rᵐᵒᵖ (Set.range s), ∀ hx' : x ∈ I,
      LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op c) x = g ⟨x, hx'⟩ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hxm =>
      obtain ⟨i, rfl⟩ := hxm
      intro hx'
      have hsub : (⟨s i, hx'⟩ : I) = ⟨s i, hmem i⟩ := rfl
      rw [hsub, LinearMap.toSpanSingleton_apply, smul_eq_mul,
        show g ⟨s i, hmem i⟩ = MulOpposite.op (b i) by simp [hb]]
      rw [← MulOpposite.op_unop (s i), ← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (hc i).symm
    | zero =>
      intro hx'
      rw [show (⟨(0 : Rᵐᵒᵖ), hx'⟩ : I) = 0 from rfl, map_zero, map_zero]
    | add x y hx hy hxg hyg =>
      intro hxy
      have hxI : x ∈ I := hs ▸ hx
      have hyI : y ∈ I := hs ▸ hy
      have hsub : (⟨x + y, hxy⟩ : I) = ⟨x, hxI⟩ + ⟨y, hyI⟩ := rfl
      rw [hsub]
      simp only [map_add]
      rw [hxg hxI, hyg hyI]
    | smul r x hx hxg =>
      intro hrx
      have hxI : x ∈ I := hs ▸ hx
      have hsub : (⟨r • x, hrx⟩ : I) = r • (⟨x, hxI⟩ : I) := rfl
      rw [hsub]
      simp only [map_smul]
      rw [hxg hxI]
  intro x hx
  exact key x (hs ▸ hx) hx

end RightInjective

/-! ### The two socles of a quasi-Frobenius ring coincide

With the left Kasch condition in hand, both double-annihilator conditions hold, and the classical
socle identity `Soc(R_R) ⊆ Soc(_R R)` follows: an element killed by `J` on the right lies in the
*right* socle, which is a sum of minimal right ideals, and each minimal right ideal is killed by
`J` on the left because its left annihilator is a *maximal* left ideal. -/

section Socles

variable [IsArtinianRing R]

/-- **The left annihilator of a minimal right ideal is a maximal left ideal** (for a left
Artinian, left self-injective ring).

A minimal right ideal is a simple submodule `p` of `Rᵐᵒᵖ`; write `K = {y | op y ∈ p}` for the
corresponding right ideal of `R`.  `l(K) ≠ R` because `K ≠ 0`.  If `l(K) ≤ L` with `L ≠ R`, take
a maximal left ideal `m ⊇ L`; the Kasch condition
(`exists_ne_zero_forall_mul_eq_zero`) gives `0 ≠ c` with `m c = 0`, so `l(K) ⊆ l(c)` and the
double annihilator `r(l(K)) = K` (`exists_sum_of_leftAnn_le_of_isArtinianRing`) puts `c` in `K`;
minimality of `K` then makes every element of `K` a right multiple of `c`, whence `L K = 0`, i.e.
`L ⊆ l(K)`. -/
theorem isMaximal_leftAnnihilator_of_isSimpleModule (inj : Module.Injective R R)
    {p : Ideal Rᵐᵒᵖ} (hp : IsSimpleModule Rᵐᵒᵖ ↥p) :
    (leftAnnihilator {y : R | MulOpposite.op y ∈ p}).IsMaximal := by
  have hpne : p ≠ ⊥ := (Submodule.nontrivial_iff_ne_bot).mp (IsSimpleModule.nontrivial Rᵐᵒᵖ _)
  obtain ⟨y₀, hy₀p, hy₀⟩ := (Submodule.ne_bot_iff p).mp hpne
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hy₀ ?_, fun L z hLle hzK hzL => ?_⟩
  · have := mem_leftAnnihilator.mp h1 y₀.unop (by simpa using hy₀p)
    rw [one_mul] at this
    exact MulOpposite.unop_injective this
  · by_contra h1L
    obtain ⟨m, hm, hLm⟩ := Ideal.exists_le_maximal L fun hcon => h1L (hcon ▸ Submodule.mem_top)
    obtain ⟨c, hc0, hmc⟩ := exists_ne_zero_forall_mul_eq_zero inj m hm
    have hLc : ∀ w ∈ L, w * c = 0 := fun w hw => hmc w (hLm hw)
    -- `c` lies in `K`, by the double annihilator `r(l(K)) = K`.
    have hb : ∀ x : R, (∀ s ∈ {y : R | MulOpposite.op y ∈ p}, x * s = 0) → x * c = 0 := by
      intro x hx
      exact hLc x (hLle (mem_leftAnnihilator.mpr hx))
    obtain ⟨n, a, d, haS, hcd⟩ := exists_sum_of_leftAnn_le_of_isArtinianRing inj hb
    have hcp : MulOpposite.op c ∈ p := by
      rw [hcd, Finset.op_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [MulOpposite.op_mul]
        exact Ideal.mul_mem_left _ _ (haS i)
    -- minimality of `K`: every element of `K` is a right multiple of `c`
    have hcne : (⟨MulOpposite.op c, hcp⟩ : ↥p) ≠ 0 := by
      intro hcon
      exact hc0 (MulOpposite.op_injective (congrArg Subtype.val hcon))
    have hsurj := IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ (M := ↥p) hcne
    refine hzK (mem_leftAnnihilator.mpr fun y hy => ?_)
    obtain ⟨r, hr⟩ := hsurj ⟨MulOpposite.op y, hy⟩
    have hry : MulOpposite.op y = r * MulOpposite.op c := by
      have := congrArg Subtype.val hr
      simpa [LinearMap.toSpanSingleton_apply] using this.symm
    have hy' : y = c * r.unop := by
      have := congrArg MulOpposite.unop hry
      simpa using this
    rw [hy', ← mul_assoc, hLc z hzL, zero_mul]

/-- **`Soc(R_R) ⊆ Soc(_R R)`: the right socle of a left Artinian, left self-injective ring is
contained in its left socle** — elementwise, `xJ = 0` forces `Jx = 0`.  (In fact the two socles
are *equal* in a quasi-Frobenius ring; only this inclusion is proved here.)

`R` is semiprimary, hence so is `Rᵐᵒᵖ` (`TauCeti.IsSemiprimaryRing.mulOpposite`), so the socle of
`Rᵐᵒᵖ` is the right annihilator of its radical (`socle_eq_rightAnnihilatorIdeal_jacobson`) — that
is, the right socle of `R` is the sum of the minimal right ideals of `R`.  Each of those is killed
by `J` on the left, because its left annihilator is a maximal left ideal
(`isMaximal_leftAnnihilator_of_isSimpleModule`) and `J` lies in every maximal left ideal. -/
theorem jacobson_mul_eq_zero_of_mul_jacobson_eq_zero (inj : Module.Injective R R) (x : R)
    (hx : ∀ j ∈ Ring.jacobson R, x * j = 0) : ∀ j ∈ Ring.jacobson R, j * x = 0 := by
  -- `op x` lies in the socle of `Rᵐᵒᵖ`.
  have hmem : MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal]
    intro j hj
    have hju : j.unop ∈ Ring.jacobson R := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hj
    have := hx j.unop hju
    rw [show j * MulOpposite.op x = MulOpposite.op (x * j.unop) by
      rw [MulOpposite.op_mul, MulOpposite.op_unop], this, MulOpposite.op_zero]
  -- every simple left ideal of `Rᵐᵒᵖ` is killed on the right by the radical of `Rᵐᵒᵖ`.
  have hle : Ring.socle Rᵐᵒᵖ ≤ leftAnnihilator ((Ring.jacobson Rᵐᵒᵖ : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) := by
    refine TauCeti.socle_le fun q hq y hy => mem_leftAnnihilator.mpr fun j hj => ?_
    have hmax := isMaximal_leftAnnihilator_of_isSimpleModule inj hq
    have hju : j.unop ∈ Ring.jacobson R := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hj
    have hjK : j.unop ∈ leftAnnihilator {w : R | MulOpposite.op w ∈ q} :=
      Ring.jacobson_le_of_isMaximal _ hju
    have := mem_leftAnnihilator.mp hjK y.unop (by simpa using hy)
    rw [show y * j = MulOpposite.op (j.unop * y.unop) by
      rw [MulOpposite.op_mul, MulOpposite.op_unop, MulOpposite.op_unop], this, MulOpposite.op_zero]
  intro j hj
  have hjop : MulOpposite.op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  have := mem_leftAnnihilator.mp (hle hmem) (MulOpposite.op j) hjop
  rw [show MulOpposite.op x * MulOpposite.op j = MulOpposite.op (j * x) by
    rw [MulOpposite.op_mul]] at this
  exact MulOpposite.op_injective this

end Socles


end P19

end DartLean
