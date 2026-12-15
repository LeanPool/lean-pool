/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.Module.Injective.SelfInjective
public import LeanPool.Dart.Proofs.Annihilators.Annihilator

/-! # Double annihilators over a self-injective ring

The classical identity "`r(l(T)) = T` for finitely generated one-sided ideals over a one-sided
self-injective ring" (Lam, *Lectures on Modules and Rings*, GTM 189, §15; Nicholson–Yousif,
*Quasi-Frobenius Rings*, Lemma 1.1 and Lemma 1.3), together with what it is built from and what
it yields. The finite generation is genuinely needed — the statement fails for arbitrary ideals
over a general self-injective ring, and recovering it there needs DCC on annihilators (see
`exists_sum_of_leftAnn_le_of_isArtinianRing`).

## Contents

* `exists_add_of_inf_rightAnn` — the **Ikeda–Nakayama identity** `r(A ⊓ B) ≤ r(A) + r(B)` for
  left ideals, elementwise. This is the inductive step.
* `exists_sum_of_leftAnn_le` / `leftAnn_le_iff_exists_sum` — `r(l(T)) = T` for finitely generated
  right ideals, elementwise. The principal case is `exists_eq_mul_of_leftAnn_le`
  (`DartLean/Slop/Injectivity/PInjective.lean`), where it is the annihilator form of `P95`.
* `exists_fin_leftAnn_eq` / `exists_sum_of_leftAnn_le_of_isArtinianRing` — with DCC the same
  holds for *arbitrary* right ideals.
* `annihilator_annihilator_of_fg` and friends — the commutative, ideal-level packaging, which is
  what the commutative corner of the QF/cogenerator cluster runs on.
-/

@[expose] public section

universe u

namespace DartLean



section GeneralBaer

variable {R : Type u} [Ring R]

/-- The Ikeda–Nakayama identity for a left self-injective ring, elementwise:
`r(A ⊓ B) ≤ r(A) + r(B)` for left ideals `A`, `B` (the reverse containment is trivial). Stated
without right-ideal bundling: any `x` right-annihilating `A ⊓ B` splits as `x = y + z` with `y`
right-annihilating `A` and `z` right-annihilating `B`.

Proof: `(u, v) ↦ u * x` on `A × B` descends to the well-defined left-linear map
`u + v ↦ u * x` on `A ⊔ B` (well-defined precisely because `(A ⊓ B) x = 0`), which extends to
`R` by Baer's criterion, i.e. is right multiplication by some `c`; then `x - c ∈ r(A)` and
`c ∈ r(B)`. This identity is what extends `exists_eq_mul_of_leftAnn_le` from principal to
finitely generated right ideals in the classical development of step (2). -/
theorem exists_add_of_inf_rightAnn (inj : Module.Injective R R) (A B : Ideal R) {x : R}
    (hx : ∀ w ∈ A ⊓ B, w * x = 0) :
    ∃ y z : R, x = y + z ∧ (∀ u ∈ A, u * y = 0) ∧ (∀ v ∈ B, v * z = 0) := by
  have baer : Module.Baer R R := Module.Baer.iff_injective.mpr inj
  let π : ↥A × ↥B →ₗ[R] R := LinearMap.coprod A.subtype B.subtype
  let f₀ : ↥A × ↥B →ₗ[R] R :=
    (LinearMap.toSpanSingleton R R x).comp (A.subtype.comp (LinearMap.fst R ↥A ↥B))
  have hker : LinearMap.ker π ≤ LinearMap.ker f₀ := by
    rintro ⟨u, v⟩ h
    rw [LinearMap.mem_ker] at h ⊢
    have hsum : (u : R) + (v : R) = 0 := by simpa [π] using h
    have hu : (u : R) = -(v : R) := eq_neg_of_add_eq_zero_left hsum
    have humem : (u : R) ∈ A ⊓ B := ⟨u.property, by rw [hu]; exact neg_mem v.property⟩
    simpa [f₀] using hx _ humem
  let g₁ : ↥(LinearMap.range π) →ₗ[R] R :=
    (Submodule.liftQ (LinearMap.ker π) f₀ hker).comp
      (LinearMap.quotKerEquivRange π).symm.toLinearMap
  have hg₁ : ∀ p : ↥A × ↥B, g₁ ⟨π p, LinearMap.mem_range_self π p⟩ = f₀ p := by
    intro p
    change (Submodule.liftQ (LinearMap.ker π) f₀ hker)
      ((LinearMap.quotKerEquivRange π).symm ⟨π p, LinearMap.mem_range_self π p⟩) = f₀ p
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  obtain ⟨G, hG⟩ := baer (LinearMap.range π) g₁
  set c := G 1 with hc
  have hlin : ∀ w : R, G w = w * c := by
    intro w
    conv_lhs => rw [show w = w • (1 : R) by simp]
    rw [map_smul, smul_eq_mul]
  refine ⟨x - c, c, by abel, ?_, ?_⟩
  · intro u huA
    have hmem : u ∈ LinearMap.range π := ⟨(⟨u, huA⟩, 0), by simp [π]⟩
    have h1 : G u = g₁ ⟨u, hmem⟩ := hG u hmem
    have h2 : g₁ ⟨u, hmem⟩ = u * x := by
      have heq : (⟨u, hmem⟩ : LinearMap.range π)
          = ⟨π (⟨u, huA⟩, 0), LinearMap.mem_range_self π _⟩ := by
        ext; simp [π]
      rw [heq, hg₁]
      simp [f₀]
    have hcx : u * c = u * x := by rw [← hlin, h1, h2]
    rw [mul_sub, ← hcx, sub_self]
  · intro v hvB
    have hmem : v ∈ LinearMap.range π := ⟨(0, ⟨v, hvB⟩), by simp [π]⟩
    have h1 : G v = g₁ ⟨v, hmem⟩ := hG v hmem
    have h2 : g₁ ⟨v, hmem⟩ = 0 := by
      have heq : (⟨v, hmem⟩ : LinearMap.range π)
          = ⟨π (0, ⟨v, hvB⟩), LinearMap.mem_range_self π _⟩ := by
        ext; simp [π]
      rw [heq, hg₁]
      simp [f₀]
    rw [← hlin, h1, h2]

/-- The double-annihilator identity extended from principal to **finitely generated** right
ideals: in a left self-injective ring, `l({a₁, …, aₙ}) ⊆ l(b)` forces `b ∈ a₁R + ⋯ + aₙR`,
i.e. `r(l(T)) = T` for every finitely generated right ideal `T` (elementwise; the reverse
containment is `leftAnn_le_iff_exists_sum`). This is Nicholson–Yousif, *Quasi-Frobenius Rings*,
Lemma 1.1, here `TauCeti.exists_eq_sum_mul_of_forall_mul_eq_zero`.

Extending this from finitely generated to *all* right ideals — the duality needed for
`P19.symmetric` — requires DCC on left annihilators (to replace `l(T)` by `l(F)` for a finite
`F ⊆ T`), which classically comes from left-Artinian-ness, i.e. from Faith's theorem via
`isArtinianRing_of_isSemiprimaryRing`. -/
theorem exists_sum_of_leftAnn_le (inj : Module.Injective R R) :
    ∀ {n : ℕ} {a : Fin n → R} {b : R},
      (∀ x : R, (∀ i, x * a i = 0) → x * b = 0) → ∃ c : Fin n → R, b = ∑ i, a i * c i :=
  fun h => TauCeti.exists_eq_sum_mul_of_forall_mul_eq_zero (R := R) h

/-- `r(l(T)) = T` for finitely generated right ideals of a left self-injective ring, as an iff:
`b` is right-annihilated by every left annihilator of `{a₁, …, aₙ}` exactly when
`b ∈ a₁R + ⋯ + aₙR`. -/
theorem leftAnn_le_iff_exists_sum (inj : Module.Injective R R) {n : ℕ} {a : Fin n → R} {b : R} :
    (∀ x : R, (∀ i, x * a i = 0) → x * b = 0) ↔ ∃ c : Fin n → R, b = ∑ i, a i * c i := by
  refine ⟨exists_sum_of_leftAnn_le inj, ?_⟩
  rintro ⟨c, rfl⟩ x hx
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hx i, zero_mul]

/-- In a left Artinian ring, the left annihilator of an *arbitrary* set is already the left
annihilator of a finite subset: DCC on left ideals yields a minimal element among the
`l(F)` for finite tuples `F` from `S`, and minimality (comparing with `l(F ∪ {s})` for each
`s ∈ S`) forces that minimal `l(F)` to equal `l(S)`. This is the finiteness ingredient that
extends `exists_sum_of_leftAnn_le` from finitely generated to arbitrary right ideals — see
`exists_sum_of_leftAnn_le_of_isArtinianRing`. -/
theorem exists_fin_leftAnn_eq [IsArtinianRing R] (S : Set R) :
    ∃ (n : ℕ) (a : Fin n → R), (∀ i, a i ∈ S) ∧ leftAnnihilator (Set.range a) = leftAnnihilator S
      := by
  let 𝒮 : Set (Ideal R) :=
    {I | ∃ (n : ℕ) (a : Fin n → R), (∀ i, a i ∈ S) ∧ I = leftAnnihilator (Set.range a)}
  have hne : 𝒮.Nonempty :=
    ⟨leftAnnihilator (Set.range (Fin.elim0 : Fin 0 → R)), 0, Fin.elim0, fun i => i.elim0, rfl⟩
  obtain ⟨I, ⟨n, a, haS, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal 𝒮 hne
  refine ⟨n, a, haS, le_antisymm ?_ fun w hw x hx => ?_⟩
  · intro w hw s hs
    -- Compare with the enlarged tuple `Fin.cons s a`; minimality forces equality.
    have hmem : leftAnnihilator (Set.range (Fin.cons s a : Fin (n + 1) → R)) ∈ 𝒮 := by
      refine ⟨n + 1, Fin.cons s a, fun i => ?_, rfl⟩
      induction i using Fin.cases with
      | zero => simpa using hs
      | succ j => simpa using haS j
    have hle : leftAnnihilator (Set.range (Fin.cons s a : Fin (n + 1) → R)) ≤ leftAnnihilator
      (Set.range a) :=
      fun v hv x hx => hv x (by obtain ⟨i, rfl⟩ := hx; exact ⟨i.succ, by simp⟩)
    have hge : leftAnnihilator (Set.range a) ≤ leftAnnihilator (Set.range (Fin.cons s a : Fin (n +
      1) → R)) := by
      by_contra hcon
      exact hmin _ hmem (lt_iff_le_not_ge.mpr ⟨hle, hcon⟩)
    exact hge hw s ⟨0, by simp⟩
  · obtain ⟨i, rfl⟩ := hx
    exact hw _ (haS i)

/-- **The double-annihilator identity for arbitrary right ideals, conditional on
left-Artinian-ness**: if a left self-injective ring is (left) Artinian, then `r(l(S)) ⊆ SR` for
*every* subset `S ⊆ R` — any `b` right-annihilated by all of `l(S)` is a finite right
combination `∑ aᵢcᵢ` of elements `aᵢ ∈ S`. Proof: replace `l(S)` by `l(F)` for a finite `F ⊆ S`
(`exists_fin_leftAnn_eq`, using DCC) and apply the finitely-generated double annihilator
`exists_sum_of_leftAnn_le`.

Together with `isArtinianRing_of_isSemiprimaryRing`, this closes step (2) of the QF left-right
symmetry proof (the full double-annihilator correspondence): Faith's theorem
(`isSemiprimaryRing_of_injective` below) supplies the `IsArtinianRing R` hypothesis. -/
theorem exists_sum_of_leftAnn_le_of_isArtinianRing [IsArtinianRing R]
    (inj : Module.Injective R R) {S : Set R} {b : R}
    (hb : ∀ x : R, (∀ s ∈ S, x * s = 0) → x * b = 0) :
    ∃ (n : ℕ) (a c : Fin n → R), (∀ i, a i ∈ S) ∧ b = ∑ i, a i * c i := by
  obtain ⟨n, a, haS, hann⟩ := exists_fin_leftAnn_eq S
  have hb' : ∀ x : R, (∀ i, x * a i = 0) → x * b = 0 := by
    intro x hx
    refine hb x fun s hs => ?_
    have hxmem : x ∈ leftAnnihilator (Set.range a) := fun y hy => by
      obtain ⟨i, rfl⟩ := hy
      exact hx i
    exact (hann ▸ hxmem) s hs
  obtain ⟨c, hc⟩ := exists_sum_of_leftAnn_le inj hb'
  exact ⟨n, a, c, haS, hc⟩

end GeneralBaer


section CommBaer

variable {R : Type u} [CommRing R]

/-- The easy inclusion `I ≤ ann (ann I)`, valid for every ideal of a commutative ring. -/
theorem le_annihilator_annihilator (I : Ideal R) : I ≤ I.annihilator.annihilator := by
  intro x hx
  rw [Submodule.mem_annihilator]
  intro j hj
  rw [Submodule.mem_annihilator] at hj
  have := hj x hx
  simpa [smul_eq_mul, mul_comm] using this

/-- **Double annihilator for finitely generated ideals over a commutative self-injective ring.**
If `R` is commutative and satisfies Baer's criterion over itself (equivalently, `R` is
self-injective), then `ann (ann I) = I` for every finitely generated ideal `I`.

This is the commutative, ideal-level packaging of `exists_sum_of_leftAnn_le`: over a commutative
ring the left and right annihilators of a finite generating family `v` coincide with
`ann I`, so membership in `ann (ann I)` is exactly the hypothesis of that lemma. -/
theorem annihilator_annihilator_of_fg (h : Module.Baer R R) {I : Ideal R} (hI : I.FG) :
    I.annihilator.annihilator = I := by
  refine le_antisymm ?_ (le_annihilator_annihilator I)
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  intro x hx
  rw [Submodule.mem_annihilator] at hx
  have hle : ∀ y : R, (∀ i, y * v i = 0) → y * x = 0 := by
    intro y hy
    have hyann : y ∈ I.annihilator := by
      rw [← hv, Submodule.mem_annihilator_span]
      rintro ⟨_, i, rfl⟩
      simpa [smul_eq_mul] using hy i
    simpa [smul_eq_mul, mul_comm] using hx y hyann
  obtain ⟨c, hc⟩ := exists_sum_of_leftAnn_le h.injective hle
  rw [hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact I.mul_mem_right _ (hv ▸ Submodule.subset_span (Set.mem_range_self i))

/-- Principal case of `annihilator_annihilator_of_fg`. -/
theorem annihilator_annihilator_span_singleton (h : Module.Baer R R) (a : R) :
    (Ideal.span {a}).annihilator.annihilator = Ideal.span {a} :=
  annihilator_annihilator_of_fg h (Submodule.fg_span_singleton a)

/-- **Over a commutative self-injective ring every non-zero-divisor is a unit.**

Multiplication by `a` is an injective `R`-linear endomorphism of `R`; injectivity of `R` as a
module over itself extends `id : R →ₗ[R] R` along it to some `g` with `g (a • x) = x`. Taking
`x = 1` gives `a * g 1 = 1`. -/
theorem isUnit_of_forall_mul_eq_zero (hinj : Module.Injective R R) {a : R}
    (ha : ∀ y : R, a * y = 0 → y = 0) : IsUnit a := by
  have hfinj : Function.Injective (LinearMap.lsmul R R a) := by
    intro x y hxy
    simp only [LinearMap.lsmul_apply, smul_eq_mul] at hxy
    refine sub_eq_zero.mp (ha _ ?_)
    rw [mul_sub, hxy, sub_self]
  obtain ⟨g, hg⟩ := hinj.out (LinearMap.lsmul R R a) hfinj LinearMap.id
  have h1 := hg 1
  simp only [LinearMap.lsmul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one] at h1
  rw [show a = a • (1 : R) by simp, map_smul] at h1
  have h2 : a * g 1 = 1 := by simpa using h1
  exact ⟨⟨a, g 1, h2, by rw [mul_comm]; exact h2⟩, rfl⟩

/-- Over a commutative self-injective ring, an element with zero annihilator is a unit:
`ann (R ∙ a) = ⊥` says exactly that `a` is a non-zero-divisor. -/
theorem isUnit_of_annihilator_eq_bot (h : Module.Baer R R) {a : R}
    (ha : (Ideal.span {a}).annihilator = ⊥) : IsUnit a := by
  refine isUnit_of_forall_mul_eq_zero h.injective fun y hy => ?_
  have hmem : y ∈ (Ideal.span {a}).annihilator := by
    rw [Submodule.mem_annihilator_span]
    rintro ⟨_, rfl⟩
    simpa [smul_eq_mul, mul_comm] using hy
  simpa [ha] using hmem

end CommBaer


section Monolith

variable {R : Type u} [CommRing R]

/-- Over a commutative ring, subdirect irreducibility (`P178`, phrased with `TwoSidedIdeal`s)
gives a single nonzero element lying in *every* nonzero ideal — a generator of the monolith. -/
theorem exists_mem_of_ne_bot_of_subdirectlyIrreducible
    (hsi : ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal R, J ≠ ⊥ → I ≤ J) :
    ∃ s : R, s ≠ 0 ∧ ∀ J : Ideal R, J ≠ ⊥ → s ∈ J := by
  obtain ⟨I, hI0, hmin⟩ := hsi
  set e := TwoSidedIdeal.orderIsoIdeal (R := R)
  have hIA : e I ≠ ⊥ := by
    intro hc
    exact hI0 (by simpa [e] using e.injective (hc.trans (e.map_bot).symm))
  obtain ⟨s, hsA, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIA
  refine ⟨s, hs0, fun J hJ => ?_⟩
  have hJ' : e.symm J ≠ ⊥ := by
    intro hc
    exact hJ (by simpa using congrArg e hc)
  have := e.monotone (hmin _ hJ')
  simpa using this hsA

end Monolith

end DartLean
