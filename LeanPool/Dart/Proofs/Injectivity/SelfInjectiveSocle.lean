/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.LoewySeries
public import LeanPool.Dart.Proofs.Injectivity.UtumiUnitRegular
public import LeanPool.Dart.Proofs.Socle.Socle
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular
public import Mathlib.RingTheory.Idempotents

/-! # Interpolation over orthogonal idempotents, and the semi-Artinian socle

The machinery behind `T553` (*semi-Artinian on the right + self-injective ⟹ perfect on the
left*, J. Clark and P. F. Smith, *On semi-Artinian modules and injectivity conditions*, Proc.
Edinburgh Math. Soc. **39** (1996) 263–270, Proposition 2), all of it stated for its own sake.

The Clark–Smith proof routes through the Chase–Faith decomposition of a self-injective regular
ring; what is formalized here is a **decomposition-free** replacement — no structure theorem, no
injective hull, no uniform dimension, no central idempotents.

## Contents

* `exists_mul_eq_ite_of_orthogonalIdempotents` — **Baer interpolation.**  Over a ring satisfying
  Baer's criterion (a left self-injective ring) and for an *arbitrary* family of orthogonal
  idempotents `eᵢ` and an arbitrary set `T` of indices, a single `p` realises the `0/1` pattern
  `T`: `eᵢ p = eᵢ` for `i ∈ T` and `eᵢ p = 0` otherwise.  No finiteness or countability.
  `exists_mul_eq_ite_of_orthogonalIdempotents_op` is the `ᵐᵒᵖ` form, where right self-injectivity
  produces the interpolator as a **left** multiplier `p eᵢ = [i ∈ T] eᵢ`.
* `OrthogonalIdempotents.exists_lift_nat` — **`ℕ`-indexed orthogonal idempotent lifting along a
  nil ideal.**  Mathlib's `OrthogonalIdempotents.lift_of_isNilpotent_ker` is `[Finite I]`-only;
  the recursion is rerun along `ℕ` here, carrying its own partial sums (`liftPartial`).
* `not_forall_mul_eq_of_mem_socle` — an element of the socle cannot act as the identity on an
  infinite orthogonal family of idempotents (`S ∙ z` is a cyclic submodule of a semisimple module,
  hence Artinian, and `Cₙ := S ∙ z ⊓ l(g₀ + ⋯ + gₙ₋₁)` is a strictly decreasing chain in it).
* `exists_mul_mem_socle_ne_zero` — in a semiprime von Neumann regular ring an essential *left*
  socle is automatically *right* essential.
* `exists_orthogonalIdempotents_mem_socle` — an idempotent outside the socle of such a ring
  carries an infinite orthogonal family of nonzero idempotents of the socle inside `e S`.
* `socle_eq_top_of_natInterpolation` — **the crux**: a semiprime von Neumann regular semi-Artinian
  ring with essential socle and countable left interpolation (`HasNatInterpolation`) is
  semisimple.
* `hasNatInterpolation_quotient_of_injective_op` and
  `isVonNeumannRegular_quotient_jacobson_of_injective_op` — the bridge from a *right*
  self-injective `R` with nil radical to those hypotheses for `R ⧸ J(R)`.
-/

@[expose] public section

universe u v

namespace DartLean



section BaerInterpolation

variable {R : Type u} [Ring R]

/-- **Baer interpolation over an orthogonal family of idempotents.**

If `R` satisfies Baer's criterion over itself (i.e. `R` is left self-injective) and `e : ι → R`
is *any* family of orthogonal idempotents — no finiteness or countability assumption — then for
every subfamily `T` there is a single element `p` realising the `0/1` pattern `T` on the family
by multiplication on the right:  `e i * p = e i` for `i ∈ T` and `e i * p = 0` otherwise.

The map `⨁ᵢ R eᵢ → R`, `∑ aᵢ eᵢ ↦ ∑_{i ∈ T} aᵢ eᵢ`, is well defined because right multiplication
by `e j` picks out the `j`-th coefficient (`a j * e j`) of any relation, so a relation
`∑ aᵢ eᵢ = 0` forces every `aⱼ eⱼ = 0` individually.  It is presented here as the map
`Finsupp.linearCombination R e` and lifted through `LinearMap.quotKerEquivRange`; Baer's
criterion then extends it to all of `R`, i.e. makes it right multiplication by `p := g' 1`. -/
theorem exists_mul_eq_ite_of_orthogonalIdempotents
    (hbaer : Module.Baer R R) {ι : Type v} {e : ι → R} (he : OrthogonalIdempotents e)
    (T : ι → Prop) [DecidablePred T] :
    ∃ p : R, ∀ i, e i * p = if T i then e i else 0 := by
  classical
  set F : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R e with hF
  set G : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun i => if T i then e i else 0) with hG
  -- right multiplication by `e j` extracts the `j`-th coefficient
  have hcoeff : ∀ (l : ι →₀ R) (j : ι), F l * e j = l j * e j := by
    intro l j
    rw [hF, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    have : ∀ i ∈ l.support, (l i • e i) * e j = if i = j then l i * e i else 0 := by
      intro i _
      rw [smul_eq_mul, mul_assoc, he.mul_eq]
      split <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' l.support j]
    by_cases hj : j ∈ l.support
    · simp [hj]
    · simp [hj, Finsupp.notMem_support_iff.mp hj]
  have hker : LinearMap.ker F ≤ LinearMap.ker G := by
    intro l hl
    have hl' : ∀ j, l j * e j = 0 := by
      intro j
      rw [← hcoeff l j, LinearMap.mem_ker.mp hl, zero_mul]
    rw [LinearMap.mem_ker, hG, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hT : T i <;> simp [hT, smul_eq_mul, hl' i]
  -- the induced map on `range F`
  set g : ↥(LinearMap.range F) →ₗ[R] R :=
    (Submodule.liftQ (LinearMap.ker F) G hker).comp
      (F.quotKerEquivRange.symm : ↥(LinearMap.range F) →ₗ[R] ((ι →₀ R) ⧸ LinearMap.ker F))
    with hg
  have hgapp : ∀ l : ι →₀ R, g ⟨F l, LinearMap.mem_range_self F l⟩ = G l := by
    intro l
    have h1 : F.quotKerEquivRange (Submodule.Quotient.mk l) =
        ⟨F l, LinearMap.mem_range_self F l⟩ := rfl
    rw [hg]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← h1,
      LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨g', hg'⟩ := hbaer (LinearMap.range F) g
  refine ⟨g' 1, fun i => ?_⟩
  have hmem : e i ∈ LinearMap.range F := ⟨Finsupp.single i 1, by simp [hF]⟩
  have h1 : g' (e i) = e i * g' 1 := by
    conv_lhs => rw [show e i = e i • (1 : R) by simp]
    rw [map_smul, smul_eq_mul]
  have h2 : g' (e i) = G (Finsupp.single i 1) := by
    rw [hg' _ hmem]
    have : (⟨e i, hmem⟩ : ↥(LinearMap.range F)) =
        ⟨F (Finsupp.single i 1), LinearMap.mem_range_self F _⟩ := by
      simp [hF]
    rw [this, hgapp]
  rw [← h1, h2]
  simp [hG]

end BaerInterpolation

section CountableLifting

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- One step of the `ℕ`-indexed orthogonal lifting recursion: a lift of `b` that is orthogonal
to the already-built partial sum `s` (or `0` if no such lift exists). -/
noncomputable def liftStep (f : R →+* S) (b : S) (s : R) : R :=
  open Classical in
  if h : ∃ x : R, IsIdempotentElem x ∧ f x = b ∧ x * s = 0 ∧ s * x = 0 then h.choose else 0

/-- The partial sums `g'₀ + ⋯ + g'ₙ₋₁` of the lifted family. -/
noncomputable def liftPartial (f : R →+* S) (g : ℕ → S) : ℕ → R
  | 0 => 0
  | n + 1 => liftPartial f g n + liftStep f (g n) (liftPartial f g n)

/-- The lifted family itself. -/
noncomputable def liftSeq (f : R →+* S) (g : ℕ → S) (n : ℕ) : R :=
  liftStep f (g n) (liftPartial f g n)

theorem liftPartial_succ (f : R →+* S) (g : ℕ → S) (n : ℕ) :
    liftPartial f g (n + 1) = liftPartial f g n + liftSeq f g n := rfl

/-- **A countable orthogonal family of idempotents lifts along a nil ideal.**

Mathlib's `OrthogonalIdempotents.lift_of_isNilpotent_ker` is stated only for a `[Finite]` index
type: its proof orthogonalises the new idempotent against the sum of all the previous ones, which
needs the family to be finite *at each stage*, not globally.  Running the same recursion along
`ℕ` is therefore legitimate, and this is it — the lifted family is built together with its own
partial sums (`liftPartial`), and orthogonality of `g' i` and `g' j` for `i < j` is read off from
`g' i * s j = g' i` and `s j * g' j = 0`. -/
theorem OrthogonalIdempotents.exists_lift_nat (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) {g : ℕ → S} (hg : OrthogonalIdempotents g) :
    ∃ g' : ℕ → R, OrthogonalIdempotents g' ∧ ∀ n, f (g' n) = g n := by
  classical
  set s : ℕ → R := liftPartial f g with hs
  set E : ℕ → R := liftSeq f g with hE
  have hsucc : ∀ n, s (n + 1) = s n + E n := fun n => liftPartial_succ f g n
  -- the invariant
  have key : ∀ n, IsIdempotentElem (s n) ∧ f (s n) = ∑ k ∈ Finset.range n, g k ∧
      (∀ i < n, IsIdempotentElem (E i) ∧ f (E i) = g i ∧ E i * s n = E i ∧ s n * E i = E i) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hs, liftPartial, IsIdempotentElem], by simp [hs, liftPartial],
        fun i hi => absurd hi (by omega)⟩
    | succ n ih =>
      obtain ⟨hidem, hmap, hprev⟩ := ih
      -- the lifting step is available at stage `n`
      have hgn : g n * f (s n) = 0 := by
        rw [hmap]; exact hg.mul_sum_of_notMem (by simp)
      have hng : f (s n) * g n = 0 := by
        rw [hmap, Finset.sum_mul]
        exact Finset.sum_eq_zero fun k hk => hg.ortho (by simp at hk; omega)
      have hex : ∃ x : R, IsIdempotentElem x ∧ f x = g n ∧ x * s n = 0 ∧ s n * x = 0 := by
        obtain ⟨x, h1, h2, h3, h4⟩ :=
          exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent f hnil (g n)
            (hf (g n)) (hg.idem n) (s n) hidem hgn hng
        exact ⟨x, h1, h2, h3, h4⟩
      have hstep : IsIdempotentElem (E n) ∧ f (E n) = g n ∧ E n * s n = 0 ∧ s n * E n = 0 := by
        rw [hE, liftSeq, liftStep, dite_eq_left_of_eq_true (eq_true hex)]
        exact hex.choose_spec
      obtain ⟨hEi, hEm, hEs, hsE⟩ := hstep
      refine ⟨?_, ?_, ?_⟩
      · rw [hsucc]
        change (s n + E n) * (s n + E n) = s n + E n
        rw [add_mul, mul_add, mul_add, hidem.eq, hEi.eq, hEs, hsE]
        abel
      · rw [hsucc, map_add, hmap, hEm, Finset.sum_range_succ]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · obtain ⟨p1, p2, p3, p4⟩ := hprev i hi'
          have hEiEn : E i * E n = 0 := by rw [← p3, mul_assoc, hsE, mul_zero]
          have hEnEi : E n * E i = 0 := by rw [← p4, ← mul_assoc, hEs, zero_mul]
          exact ⟨p1, p2, by rw [hsucc, mul_add, p3, hEiEn, add_zero],
            by rw [hsucc, add_mul, p4, hEnEi, add_zero]⟩
        · exact ⟨hEi, hEm, by rw [hsucc, mul_add, hEs, hEi.eq, zero_add],
            by rw [hsucc, add_mul, hsE, hEi.eq, zero_add]⟩
  have hstep : ∀ n, IsIdempotentElem (E n) ∧ f (E n) = g n ∧ E n * s n = 0 ∧ s n * E n = 0 := by
    intro n
    obtain ⟨hidem, hmap, _⟩ := key n
    have hgn : g n * f (s n) = 0 := by
      rw [hmap]; exact hg.mul_sum_of_notMem (by simp)
    have hng : f (s n) * g n = 0 := by
      rw [hmap, Finset.sum_mul]
      exact Finset.sum_eq_zero fun k hk => hg.ortho (by simp at hk; omega)
    have hex : ∃ x : R, IsIdempotentElem x ∧ f x = g n ∧ x * s n = 0 ∧ s n * x = 0 := by
      obtain ⟨x, h1, h2, h3, h4⟩ :=
        exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent f hnil (g n)
          (hf (g n)) (hg.idem n) (s n) hidem hgn hng
      exact ⟨x, h1, h2, h3, h4⟩
    rw [hE, liftSeq, liftStep, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  have hortho : ∀ i j : ℕ, i < j → E i * E j = 0 ∧ E j * E i = 0 := by
    intro i j hij
    obtain ⟨_, _, p3, p4⟩ := (key j).2.2 i hij
    obtain ⟨_, _, q3, q4⟩ := hstep j
    exact ⟨by rw [← p3, mul_assoc, q4, mul_zero], by rw [← p4, ← mul_assoc, q3, zero_mul]⟩
  refine ⟨E, ⟨fun n => (hstep n).1, fun i j hij => ?_⟩, fun n => (hstep n).2.1⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hortho i j h).1
  · exact (hortho j i h).2

end CountableLifting

section SocleFiniteness

variable {S : Type u} [Ring S]

/-- **No infinite orthogonal family can be "separated" inside a cyclic submodule of the socle.**

If `z` lies in the (left) socle of `S`, `g : ℕ → S` are orthogonal idempotents, and there are
elements `aₙ ∈ S ∙ z` with `aₙ (g₀ + ⋯ + gₙ₋₁) = 0` but `aₙ gₙ ≠ 0`, then `S` is contradictory.

`S ∙ z` is a cyclic submodule of the semisimple module `socle S`, hence Artinian, while the left
ideals `Cₙ := (S ∙ z) ⊓ l(g₀ + ⋯ + gₙ₋₁)` form a chain inside it which the `aₙ` witness to be
strictly decreasing.

Only the *left* socle is ever involved; the two corollaries below are the two ways the witnesses
arise. -/
theorem not_orthogonal_of_mem_socle {z : S} (hz : z ∈ Ring.socle S) {g : ℕ → S}
    (hg : OrthogonalIdempotents g) {a : ℕ → S}
    (haV : ∀ n, a n ∈ Ideal.span ({z} : Set S))
    (haF : ∀ n, a n * ∑ k ∈ Finset.range n, g k = 0)
    (hag : ∀ n, a n * g n ≠ 0) : False := by
  classical
  set V : Ideal S := Ideal.span {z} with hV
  have hVle : V ≤ Ring.socle S := by
    rw [hV, Ideal.span_le, Set.singleton_subset_iff]; exact hz
  have : IsSemisimpleModule S ↥V :=
    IsSemisimpleModule.of_injective (M := ↥(Ring.socle S)) (Submodule.inclusion hVle)
      (Submodule.inclusion_injective hVle)
  have : Module.Finite S ↥V := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton z)
  have : IsArtinian S ↥V := inferInstance
  -- the partial sums of the family
  set F : ℕ → S := fun n => ∑ k ∈ Finset.range n, g k with hF
  have hFidem : ∀ n, IsIdempotentElem (F n) := fun n => hg.isIdempotentElem_sum
  have hFsucc : ∀ n, F (n + 1) = F n + g n := fun n => Finset.sum_range_succ _ _
  have hgF : ∀ n, g n * F n = 0 := fun n => hg.mul_sum_of_notMem (by simp)
  -- the decreasing chain
  set C : ℕ → Ideal S := fun n => V ⊓ LinearMap.ker (LinearMap.mulRight S (F n)) with hC
  have hmemC : ∀ (n : ℕ) (b : S), b ∈ C n ↔ b ∈ V ∧ b * F n = 0 := by
    intro n b; simp [hC, LinearMap.mem_ker]
  have hCle : ∀ n, C n ≤ V := fun n => inf_le_left
  have hanti : ∀ n, C (n + 1) ≤ C n := by
    intro n b hb
    rw [hmemC] at hb ⊢
    refine ⟨hb.1, ?_⟩
    have : F (n + 1) * F n = F n := by
      rw [hFsucc, add_mul, (hFidem n).eq, hgF, add_zero]
    rw [← this, ← mul_assoc, hb.2, zero_mul]
  have haC : ∀ n, a n ∈ C n := fun n => (hmemC n _).mpr ⟨haV n, haF n⟩
  have hanotC : ∀ n, a n ∉ C (n + 1) := by
    intro n hmem
    rw [hmemC] at hmem
    refine hag n ?_
    have h1 : a n * F (n + 1) = a n * g n := by rw [hFsucc, mul_add, haF n, zero_add]
    rw [← h1]
    exact hmem.2
  -- Artinian: the chain stabilises
  have hanti' : ∀ i j : ℕ, i ≤ j → C j ≤ C i := by
    intro i j
    induction j with
    | zero => intro h; rw [Nat.le_zero.mp h]
    | succ k ih =>
      intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
      · exact (hanti k).trans (ih (by omega))
      · rw [h']
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (M := ↥V) ⟨fun n => OrderDual.toDual (Submodule.comap V.subtype (C n)),
      fun i j hij => Submodule.comap_mono (f := V.subtype) (hanti' i j hij)⟩
  have hstab := hn (n + 1) (by omega)
  have : C n = C (n + 1) := by
    have := congrArg (Submodule.map V.subtype) (OrderDual.toDual_inj.mp hstab)
    rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right (hCle n), inf_of_le_right (hCle (n + 1))] at this
  exact hanotC n (this ▸ haC n)

/-- **An element of the socle cannot act as the identity on an infinite orthogonal family from
the left.**  Witnesses: `aₙ := (1 - Fₙ) z`, which lies in `S ∙ z`, kills `Fₙ` (because
`z Fₙ = Fₙ`) and sends `gₙ` to `gₙ`. -/
theorem not_forall_mul_eq_of_mem_socle {z : S} (hz : z ∈ Ring.socle S) {g : ℕ → S}
    (hg : OrthogonalIdempotents g) (hne : ∀ k, g k ≠ 0) (hzg : ∀ k, z * g k = g k) : False := by
  classical
  set F : ℕ → S := fun n => ∑ k ∈ Finset.range n, g k with hF
  have hFidem : ∀ n, IsIdempotentElem (F n) := fun n => hg.isIdempotentElem_sum
  have hFg : ∀ n, F n * g n = 0 := by
    intro n
    rw [hF]
    simp only [Finset.sum_mul]
    exact Finset.sum_eq_zero fun k hk => hg.ortho (by simp at hk; omega)
  have hzF : ∀ n, z * F n = F n := by
    intro n
    rw [hF]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hzg k
  refine not_orthogonal_of_mem_socle hz hg (a := fun n => (1 - F n) * z)
    (fun n => Submodule.mem_span_singleton.mpr ⟨1 - F n, by simp [smul_eq_mul]⟩) (fun n => ?_)
    fun n => ?_
  · rw [mul_assoc, hzF, sub_mul, one_mul, (hFidem n).eq, sub_self]
  · rw [mul_assoc, hzg, sub_mul, one_mul, hFg, sub_zero]
    exact hne n

/-- **An element of the socle cannot act as the identity on an infinite orthogonal family from
the right.**  Here the witnesses are the `gₙ` themselves: `gₙ = gₙ z ∈ S ∙ z`, `gₙ Fₙ = 0` by
orthogonality, and `gₙ gₙ = gₙ ≠ 0`.

This is the form needed by the (still open) `P80.left` disjunct of `T553`, where left
self-injectivity produces *right* multipliers. -/
theorem not_forall_mul_eq_of_mem_socle' {z : S} (hz : z ∈ Ring.socle S) {g : ℕ → S}
    (hg : OrthogonalIdempotents g) (hne : ∀ k, g k ≠ 0) (hgz : ∀ k, g k * z = g k) : False := by
  classical
  refine not_orthogonal_of_mem_socle hz hg (a := g)
    (fun n => Submodule.mem_span_singleton.mpr ⟨g n, by rw [smul_eq_mul, hgz]⟩) (fun n => ?_)
    fun n => ?_
  · exact hg.mul_sum_of_notMem (by simp)
  · rw [(hg.idem n).eq]; exact hne n

end SocleFiniteness

section OrthogonalFamily

variable {S : Type u} [Ring S]

/-- In a von Neumann regular ring every element `x` is `g x` for an idempotent `g ∈ x S`
(the idempotent generator of the *right* ideal `x S`). -/
theorem exists_isIdempotentElem_right (hreg : IsVonNeumannRegular S) (x : S) :
    ∃ g : S, IsIdempotentElem g ∧ (∃ t : S, g = x * t) ∧ g * x = x := by
  obtain ⟨y, hy⟩ := hreg x
  refine ⟨x * y, ?_, ⟨y, rfl⟩, hy.symm⟩
  change x * y * (x * y) = x * y
  have h : x * y * (x * y) = x * y * x * y := by noncomm_ring
  rw [h, ← hy]

/-- In a von Neumann regular ring every element `x` is `x g` for an idempotent `g ∈ S x`
(the idempotent generator of the *left* ideal `S x`). -/
theorem exists_isIdempotentElem_left (hreg : IsVonNeumannRegular S) (x : S) :
    ∃ g : S, IsIdempotentElem g ∧ (∃ t : S, g = t * x) ∧ x * g = x := by
  obtain ⟨y, hy⟩ := hreg x
  refine ⟨y * x, ?_, ⟨y, rfl⟩, by rw [← mul_assoc, ← hy]⟩
  change y * x * (y * x) = y * x
  have h : y * x * (y * x) = y * (x * y * x) := by noncomm_ring
  rw [h, ← hy]

/-- One step of the recursion building an infinite orthogonal family of idempotents inside
`e S ∩ soc S`. -/
noncomputable def socNext (e f : S) : S :=
  open Classical in
  if h : ∃ x : S, IsIdempotentElem x ∧ x ≠ 0 ∧ x ∈ Ring.socle S ∧ e * x = x ∧ f * x = 0 ∧ x * f = 0
  then h.choose else 0

/-- The partial sums of the family built by `socNext`. -/
noncomputable def socPartial (e : S) : ℕ → S
  | 0 => 0
  | n + 1 => socPartial e n + socNext e (socPartial e n)

theorem socPartial_succ (e : S) (n : ℕ) :
    socPartial e (n + 1) = socPartial e n + socNext e (socPartial e n) := rfl

/-- **An idempotent outside the socle carries an infinite orthogonal family inside the socle.**

Let `S` be von Neumann regular with the socle *right* essential (`hress`: every nonzero `k` has
`k s` a nonzero element of the socle).  If `e` is an idempotent not in the socle, then `e S`
contains an infinite family of nonzero orthogonal idempotents lying in the socle.

At stage `n`, with `Fₙ` the sum of the idempotents already produced, the idempotent
`kₙ := e - Fₙ e` satisfies `e kₙ = kₙ`, `Fₙ kₙ = kₙ Fₙ = 0`, and is nonzero — otherwise
`e = Fₙ e` would lie in the (two-sided) socle.  Right essentiality then puts a nonzero socle
element in `kₙ S`, regularity replaces it by an idempotent `g` with `kₙ g = g`, and
`gₙ := g - g Fₙ` is the orthogonalised version. -/
theorem exists_orthogonalIdempotents_mem_socle (hreg : IsVonNeumannRegular S)
    (hress : ∀ k : S, k ≠ 0 → ∃ s : S, k * s ∈ Ring.socle S ∧ k * s ≠ 0)
    {e : S} (he : IsIdempotentElem e) (heN : e ∉ Ring.socle S) :
    ∃ g : ℕ → S, OrthogonalIdempotents g ∧ (∀ k, g k ≠ 0) ∧ (∀ k, g k ∈ Ring.socle S) ∧
      (∀ k, e * g k = g k) := by
  classical
  set F : ℕ → S := socPartial e with hFdef
  have hFsucc : ∀ n, F (n + 1) = F n + socNext e (F n) := fun n => socPartial_succ e n
  -- the existence of the next member, given the invariant on `F n`
  have hex : ∀ n : ℕ, IsIdempotentElem (F n) → F n ∈ Ring.socle S → e * F n = F n →
      ∃ x : S, IsIdempotentElem x ∧ x ≠ 0 ∧ x ∈ Ring.socle S ∧ e * x = x ∧
        F n * x = 0 ∧ x * F n = 0 := by
    intro n hidem hmem hemul
    obtain ⟨k, hkidem, hek, hkF, hFk, hkne⟩ :
        ∃ k : S, IsIdempotentElem k ∧ e * k = k ∧ k * F n = 0 ∧ F n * k = 0 ∧ k ≠ 0 := by
      refine ⟨e - F n * e, ?_, ?_, ?_, ?_, ?_⟩
      · change (e - F n * e) * (e - F n * e) = e - F n * e
        have h : (e - F n * e) * (e - F n * e)
            = e * e - (e * F n) * e - F n * (e * e) + (F n * (e * F n)) * e := by noncomm_ring
        rw [h, he.eq, hemul, hidem.eq]
        abel
      · have h : e * (e - F n * e) = e * e - (e * F n) * e := by noncomm_ring
        rw [h, he.eq, hemul]
      · have h : (e - F n * e) * F n = e * F n - F n * (e * F n) := by noncomm_ring
        rw [h, hemul, hidem.eq, sub_self]
      · have h : F n * (e - F n * e) = F n * e - (F n * F n) * e := by noncomm_ring
        rw [h, hidem.eq, sub_self]
      · intro hc
        refine heN ?_
        have hee : e = F n * e := by rw [← sub_eq_zero]; exact hc
        rw [hee]
        exact Ideal.mul_mem_right _ _ hmem
    obtain ⟨t, htm, htne⟩ := hress k hkne
    obtain ⟨g, hgidem, ⟨w, hgw⟩, hgx⟩ := exists_isIdempotentElem_right hreg (k * t)
    have hgne : g ≠ 0 := fun hc => htne (by rw [← hgx, hc, zero_mul])
    have hgmem : g ∈ Ring.socle S := by rw [hgw]; exact Ideal.mul_mem_right w _ htm
    have hkg : k * g = g := by
      rw [hgw, ← mul_assoc, ← mul_assoc, hkidem.eq]
    have heg : e * g = g := by rw [← hkg, ← mul_assoc, hek]
    have hFg : F n * g = 0 := by rw [← hkg, ← mul_assoc, hFk, zero_mul]
    refine ⟨g - g * F n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (g - g * F n) * (g - g * F n) = g - g * F n
      have h : (g - g * F n) * (g - g * F n)
          = g * g - g * (F n * g) - (g * g) * F n + (g * (F n * g)) * F n := by noncomm_ring
      rw [h, hgidem.eq, hFg]
      simp
    · intro hc
      have hgF : g = g * F n := by rw [← sub_eq_zero]; exact hc
      refine hgne ?_
      calc g = g * g := hgidem.eq.symm
        _ = g * F n * g := by rw [← hgF]
        _ = g * (F n * g) := mul_assoc _ _ _
        _ = 0 := by rw [hFg, mul_zero]
    · exact Submodule.sub_mem _ hgmem (Ideal.mul_mem_right _ _ hgmem)
    · have h : e * (g - g * F n) = e * g - (e * g) * F n := by noncomm_ring
      rw [h, heg]
    · have h : F n * (g - g * F n) = F n * g - (F n * g) * F n := by noncomm_ring
      rw [h, hFg, zero_mul, sub_self]
    · have h : (g - g * F n) * F n = g * F n - g * (F n * F n) := by noncomm_ring
      rw [h, hidem.eq, sub_self]
  -- the invariant
  have key : ∀ n, IsIdempotentElem (F n) ∧ F n ∈ Ring.socle S ∧ e * F n = F n ∧
      (∀ i < n, socNext e (F i) * F n = socNext e (F i) ∧
        F n * socNext e (F i) = socNext e (F i)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
      · change F 0 * F 0 = F 0
        rw [hFdef]; change (0 : S) * 0 = 0; simp
      · rw [hFdef]; exact Submodule.zero_mem _
      · rw [hFdef]; change e * (0 : S) = 0; simp
    | succ n ih =>
      obtain ⟨hidem, hmem, hemul, hprev⟩ := ih
      have hstep := hex n hidem hmem hemul
      have hGspec : IsIdempotentElem (socNext e (F n)) ∧ socNext e (F n) ≠ 0 ∧
          socNext e (F n) ∈ Ring.socle S ∧ e * socNext e (F n) = socNext e (F n) ∧
          F n * socNext e (F n) = 0 ∧ socNext e (F n) * F n = 0 := by
        rw [socNext, dite_eq_left_of_eq_true (eq_true hstep)]
        exact hstep.choose_spec
      obtain ⟨q1, _, q3, q4, q5, q6⟩ := hGspec
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hFsucc]
        change (F n + socNext e (F n)) * (F n + socNext e (F n)) = F n + socNext e (F n)
        rw [add_mul, mul_add, mul_add, hidem.eq, q1.eq, q5, q6]
        abel
      · rw [hFsucc]; exact Submodule.add_mem _ hmem q3
      · rw [hFsucc, mul_add, hemul, q4]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · obtain ⟨p3, p4⟩ := hprev i hi'
          have h1 : socNext e (F i) * socNext e (F n) = 0 := by
            rw [← p3, mul_assoc, q5, mul_zero]
          have h2 : socNext e (F n) * socNext e (F i) = 0 := by
            rw [← p4, ← mul_assoc, q6, zero_mul]
          exact ⟨by rw [hFsucc, mul_add, p3, h1, add_zero],
            by rw [hFsucc, add_mul, p4, h2, add_zero]⟩
        · exact ⟨by rw [hFsucc, mul_add, q6, q1.eq, zero_add],
            by rw [hFsucc, add_mul, q5, q1.eq, zero_add]⟩
  have hGspec : ∀ n, IsIdempotentElem (socNext e (F n)) ∧ socNext e (F n) ≠ 0 ∧
      socNext e (F n) ∈ Ring.socle S ∧ e * socNext e (F n) = socNext e (F n) ∧
      F n * socNext e (F n) = 0 ∧ socNext e (F n) * F n = 0 := by
    intro n
    obtain ⟨hidem, hmem, hemul, _⟩ := key n
    have hstep := hex n hidem hmem hemul
    rw [socNext, dite_eq_left_of_eq_true (eq_true hstep)]
    exact hstep.choose_spec
  have hortho : ∀ i j : ℕ, i < j →
      socNext e (F i) * socNext e (F j) = 0 ∧ socNext e (F j) * socNext e (F i) = 0 := by
    intro i j hij
    obtain ⟨p3, p4⟩ := (key j).2.2.2 i hij
    obtain ⟨_, _, _, _, q5, q6⟩ := hGspec j
    exact ⟨by rw [← p3, mul_assoc, q5, mul_zero], by rw [← p4, ← mul_assoc, q6, zero_mul]⟩
  refine ⟨fun n => socNext e (F n), ⟨fun n => (hGspec n).1, fun i j hij => ?_⟩,
    fun n => (hGspec n).2.1, fun n => (hGspec n).2.2.1, fun n => (hGspec n).2.2.2.1⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hortho i j h).1
  · exact (hortho j i h).2

end OrthogonalFamily

section Crux

variable {S : Type u} [Ring S]

/-- **A left-essential socle is right essential**, for a semiprime von Neumann regular ring.

If `k S ∩ soc S = 0` then `k · soc S = 0` (the socle is a left ideal), hence `soc S · k = 0` by
semiprimeness (`(nk)r(nk) = n (k (rn)) k = 0`).  Regularity writes `S k = S f` for an idempotent
`f = t k`, and left essentiality gives `0 ≠ n ∈ soc S ⊓ S f`; but then `n = n f = (n t) k = 0`
because `n t` is again in the socle.  Contradiction. -/
theorem exists_mul_mem_socle_ne_zero (hreg : IsVonNeumannRegular S)
    (hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0)
    (hess : ∀ K : Ideal S, K ≠ ⊥ → Ring.socle S ⊓ K ≠ ⊥) :
    ∀ k : S, k ≠ 0 → ∃ s : S, k * s ∈ Ring.socle S ∧ k * s ≠ 0 := by
  intro k hk
  by_contra hc
  push Not at hc
  have hkN : ∀ n ∈ Ring.socle S, k * n = 0 := fun n hn => hc n (Ideal.mul_mem_left _ k hn)
  have hNk : ∀ n ∈ Ring.socle S, n * k = 0 := by
    intro n hn
    refine hsp _ fun r => ?_
    have h1 : k * (r * n) = 0 := hkN _ (Ideal.mul_mem_left _ r hn)
    calc n * k * r * (n * k) = n * (k * (r * n)) * k := by noncomm_ring
      _ = 0 := by rw [h1, mul_zero, zero_mul]
  obtain ⟨f, hfidem, ⟨t, hft⟩, hkf⟩ := exists_isIdempotentElem_left hreg k
  have hfne : f ≠ 0 := fun h => hk (by rw [← hkf, h, mul_zero])
  have hspan : Ideal.span ({f} : Set S) ≠ ⊥ := by
    intro h
    exact hfne (by simpa [h] using Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hspan)
  obtain ⟨hnN, hnf⟩ := hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hnf
  refine hn0 ?_
  have h1 : n * f = n := by rw [← ha, smul_eq_mul, mul_assoc, hfidem.eq]
  calc n = n * f := h1.symm
    _ = n * t * k := by rw [hft, mul_assoc]
    _ = 0 := hNk _ (Ideal.mul_mem_right t _ hnN)

/-- The interpolation property extracted from one-sided self-injectivity: every countable
orthogonal family of idempotents admits, for every subset `T` of indices, an element `p`
realising the `0/1` pattern `T` by multiplication on the **left**. -/
def HasNatInterpolation (S : Type u) [Ring S] : Prop :=
  ∀ g : ℕ → S, OrthogonalIdempotents g → ∀ T : Set ℕ,
    ∃ p : S, (∀ k ∈ T, p * g k = g k) ∧ (∀ k ∉ T, p * g k = 0)

/-- **The crux of `T553`.**

A semiprime von Neumann regular ring which is semi-Artinian (on the left, in this repo's
convention), has essential socle, and admits countable left interpolation over orthogonal
idempotents, has socle `⊤` — that is, it is semisimple.

Suppose not.  Semi-Artinianity gives a left ideal `M ⊋ soc S` with `M / soc S` simple; regularity
normalises a generator to an idempotent `e ∈ M \ soc S`.  Since the socle is right essential
(`exists_mul_mem_socle_ne_zero`), `e S` contains an infinite orthogonal family `gₖ` of nonzero
idempotents of the socle (`exists_orthogonalIdempotents_mem_socle`).  Interpolating the odd
indices gives `p` with `p gₖ = [k odd] gₖ`, and `y := p e ∈ M`.  The left ideal
`soc S + S y` lies between `soc S` and `M`, so it is one of them:

* if it is `soc S`, then `y ∈ soc S` and `y g₂ₖ₊₁ = g₂ₖ₊₁`;
* if it is `M`, then `e = n + a y` with `n ∈ soc S`, and multiplying by an *even*-index `gₖ`
  kills the `a y` term, so `n g₂ₖ = g₂ₖ`.

Either way an element of the socle acts as the identity on an infinite orthogonal family, which
`not_forall_mul_eq_of_mem_socle` forbids. -/
theorem socle_eq_top_of_natInterpolation (hreg : IsVonNeumannRegular S)
    (hsp : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0) (hsa : P177.left S)
    (hess : ∀ K : Ideal S, K ≠ ⊥ → Ring.socle S ⊓ K ≠ ⊥) (hint : HasNatInterpolation S) :
    Ring.socle S = ⊤ := by
  by_contra hne
  obtain ⟨M, hNM, hMne, hmin⟩ := hsa (Ring.socle S) hne
  obtain ⟨x, hxM, hxN⟩ : ∃ x, x ∈ M ∧ x ∉ Ring.socle S := by
    by_contra hcon
    push Not at hcon
    exact hMne (le_antisymm (fun z hz => hcon z hz) hNM)
  obtain ⟨e, heidem, ⟨t, het⟩, hxe⟩ := exists_isIdempotentElem_left hreg x
  have heM : e ∈ M := by rw [het]; exact Ideal.mul_mem_left _ t hxM
  have heN : e ∉ Ring.socle S := fun hcon => hxN (by rw [← hxe]; exact Ideal.mul_mem_left _ x hcon)
  obtain ⟨g, hg, hgne, hgmem, hegg⟩ := exists_orthogonalIdempotents_mem_socle hreg
    (exists_mul_mem_socle_ne_zero hreg hsp hess) heidem heN
  obtain ⟨p, hpT, hpF⟩ := hint g hg {k | Odd k}
  have hyg : ∀ k, p * e * g k = p * g k := fun k => by rw [mul_assoc, hegg k]
  have hyM : p * e ∈ M := Ideal.mul_mem_left _ p heM
  -- the intermediate left ideal
  have hle1 : Ring.socle S ≤ Ring.socle S ⊔ Ideal.span ({p * e} : Set S) := le_sup_left
  have hle2 : Ring.socle S ⊔ Ideal.span ({p * e} : Set S) ≤ M :=
    sup_le hNM (by rwa [Ideal.span_le, Set.singleton_subset_iff])
  -- the two subfamilies
  have hodd : OrthogonalIdempotents (fun k => g (2 * k + 1)) :=
    hg.embedding ⟨fun k => 2 * k + 1, fun a b h => by dsimp only at h; omega⟩
  have heven : OrthogonalIdempotents (fun k => g (2 * k)) :=
    hg.embedding ⟨fun k => 2 * k, fun a b h => by dsimp only at h; omega⟩
  rcases hmin _ hle1 hle2 with hcase | hcase
  · -- `p e` lies in the socle
    have hyN : p * e ∈ Ring.socle S := by
      have : p * e ∈ Ring.socle S ⊔ Ideal.span ({p * e} : Set S) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rwa [hcase] at this
    refine not_forall_mul_eq_of_mem_socle hyN hodd (fun k => hgne _) fun k => ?_
    rw [hyg, hpT _ (by simp [Nat.odd_iff])]
  · -- `e` lies in `soc S + S (p e)`
    have hemem : e ∈ Ring.socle S ⊔ Ideal.span ({p * e} : Set S) := by rw [hcase]; exact heM
    obtain ⟨n₀, hn₀, w, hw, hsum⟩ := Submodule.mem_sup.mp hemem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    refine not_forall_mul_eq_of_mem_socle hn₀ heven (fun k => hgne _) fun k => ?_
    have hzero : p * g (2 * k) = 0 := hpF _ (by simp [Nat.odd_iff])
    have := hegg (2 * k)
    calc n₀ * g (2 * k) = n₀ * g (2 * k) + w * g (2 * k) - w * g (2 * k) := by abel
      _ = e * g (2 * k) - w * g (2 * k) := by rw [← add_mul, hsum]
      _ = g (2 * k) - a * (p * e * g (2 * k)) := by
            rw [this, ← ha, smul_eq_mul, mul_assoc]
      _ = g (2 * k) := by rw [hyg, hzero, mul_zero, sub_zero]

end Crux

section Bridge

variable {R : Type u} [Ring R]

/-- The `ᵐᵒᵖ` form of `exists_mul_eq_ite_of_orthogonalIdempotents`: **right** self-injectivity
(Baer's criterion for `Rᵐᵒᵖ`) produces the interpolator as a **left** multiplier. -/
theorem exists_mul_eq_ite_of_orthogonalIdempotents_op
    (hbaer : Module.Baer Rᵐᵒᵖ Rᵐᵒᵖ) {ι : Type v} {e : ι → R} (he : OrthogonalIdempotents e)
    (T : ι → Prop) [DecidablePred T] :
    ∃ p : R, ∀ i, p * e i = if T i then e i else 0 := by
  have he' : OrthogonalIdempotents (fun i => MulOpposite.op (e i)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change MulOpposite.op (e i) * MulOpposite.op (e i) = MulOpposite.op (e i)
      rw [← MulOpposite.op_mul, (he.idem i).eq]
    · change MulOpposite.op (e i) * MulOpposite.op (e j) = 0
      rw [← MulOpposite.op_mul, he.ortho (Ne.symm hij), MulOpposite.op_zero]
  obtain ⟨P, hP⟩ := exists_mul_eq_ite_of_orthogonalIdempotents hbaer he' T
  refine ⟨P.unop, fun i => ?_⟩
  apply MulOpposite.op_injective
  rw [MulOpposite.op_mul, MulOpposite.op_unop, hP i, apply_ite MulOpposite.op,
    MulOpposite.op_zero]

/-- A homomorphic image of a von Neumann regular ring is von Neumann regular. -/
theorem isVonNeumannRegular_of_surjective {A : Type*} {B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Surjective f) (h : IsVonNeumannRegular A) :
    IsVonNeumannRegular B := by
  intro x
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨y, hy⟩ := h a
  exact ⟨f y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-- Von Neumann regularity is left-right symmetric. -/
theorem isVonNeumannRegular_of_op {A : Type*} [Ring A] (h : IsVonNeumannRegular Aᵐᵒᵖ) :
    IsVonNeumannRegular A := by
  intro x
  obtain ⟨y, hy⟩ := h (MulOpposite.op x)
  exact ⟨y.unop, by simpa [mul_assoc] using congrArg MulOpposite.unop hy⟩

/-- **Utumi's regularity theorem, right-handed**: for a *right* self-injective ring `R` the
quotient `R ⧸ J(R)` is von Neumann regular.

`UtumiUnitRegular.isVonNeumannRegular_quotient_jacobson` gives this for `Rᵐᵒᵖ`, i.e. makes
`Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)` regular; `ker_op_quotient_mk` identifies `J(Rᵐᵒᵖ)` as the kernel of
`Rᵐᵒᵖ → (R ⧸ J(R))ᵐᵒᵖ`, so `(R ⧸ J(R))ᵐᵒᵖ` is a homomorphic image of it, and regularity is
left-right symmetric. -/
theorem isVonNeumannRegular_quotient_jacobson_of_injective_op
    (hinj : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ) : IsVonNeumannRegular (R ⧸ Ring.jacobson R) := by
  have h1 : IsVonNeumannRegular (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    UtumiUnitRegular.isVonNeumannRegular_quotient_jacobson hinj
  have hkill : ∀ a ∈ Ring.jacobson Rᵐᵒᵖ,
      RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)) a = 0 := by
    intro a ha
    rw [← RingHom.mem_ker, ker_op_quotient_mk]
    exact ha
  refine isVonNeumannRegular_of_op (isVonNeumannRegular_of_surjective
    (Ideal.Quotient.lift (Ring.jacobson Rᵐᵒᵖ)
      (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) hkill) ?_ h1)
  intro z
  obtain ⟨r, hr⟩ : ∃ r : R, MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) r) = z :=
    ⟨(Ideal.Quotient.mk_surjective z.unop).choose, by
      rw [(Ideal.Quotient.mk_surjective z.unop).choose_spec]; rfl⟩
  exact ⟨Ideal.Quotient.mk _ (MulOpposite.op r), by rw [Ideal.Quotient.lift_mk]; exact hr⟩

/-- **Right self-injectivity plus a nil radical gives countable interpolation downstairs.**

The orthogonal family `g` in `R ⧸ J(R)` lifts to an orthogonal family in `R`
(`OrthogonalIdempotents.exists_lift_nat`, using that `J(R)` is nil), Baer's criterion for `Rᵐᵒᵖ`
interpolates it there (`exists_mul_eq_ite_of_orthogonalIdempotents_op`), and the interpolator is
pushed back down. -/
theorem hasNatInterpolation_quotient_of_injective_op (hinj : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    HasNatInterpolation (R ⧸ Ring.jacobson R) := by
  classical
  intro g hg T
  have hbaer : Module.Baer Rᵐᵒᵖ Rᵐᵒᵖ := Module.Baer.iff_injective.mpr hinj
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x := by
    intro x hx
    exact hnil x (by rwa [Ideal.mk_ker] at hx)
  obtain ⟨g', hg', hmap⟩ := OrthogonalIdempotents.exists_lift_nat
    (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective hker hg
  obtain ⟨p, hp⟩ := exists_mul_eq_ite_of_orthogonalIdempotents_op hbaer hg' (· ∈ T)
  refine ⟨Ideal.Quotient.mk _ p, fun k hk => ?_, fun k hk => ?_⟩
  · have h := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) (hp k)
    rw [map_mul, hmap, ite_eq_left_of_eq_true _ _ (eq_true hk), hmap] at h
    exact h
  · have h := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) (hp k)
    rw [map_mul, hmap, ite_eq_right_of_eq_false _ _ (eq_false hk), map_zero] at h
    exact h

end Bridge

end DartLean
