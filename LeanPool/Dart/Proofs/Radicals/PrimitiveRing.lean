/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P74.Def
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-!
# Left primitive rings

`P74` (`DART`'s `PROP_000074`) is stated directly
as "there is a faithful simple left module".  Every proof of primitivity in this repo in fact
produces the module in the same shape — `R ⧸ m` for a maximal *left* ideal `m` whose **core**
`(m : R) = {r | r * R ⊆ m}` (the largest two-sided ideal contained in `m`) is zero — so that
reduction is factored out here once and for all.

* `isPrimitive_of_isMaximal_of_core_eq_bot` — the bridge: a maximal left ideal with zero core
  gives `P74.left R`.  This is the step `T583` performs by hand.

The rest of the file is the **Fisher–Snider theorem**: a countable prime von Neumann regular ring
is left primitive (`DART`'s `LOG_000577`, i.e. `T577`).

* `exists_idempotent_mul_mul_of_prime_of_vonNeumannRegular` — the single recursion step: given an
  idempotent `e ≠ 1` and a nonzero `a`, primeness and regularity produce an idempotent of the form
  `x * a * y` killed by `e` on the left.
* `isPrimitive_of_countable_of_prime_of_vonNeumannRegular` — Fisher–Snider itself.

## Reference

J. W. Fisher and R. L. Snider, *Prime von Neumann regular rings and primitive group algebras*,
Proc. Amer. Math. Soc. **44** (1974), 244–250, Theorem 1.1 (p. 245) — this is exactly `DART`'s
citation `CITE_000635` for `LOG_000577`.  Fisher and Snider prove more: it suffices that every
nonzero right ideal contain a nonzero idempotent and that there be a countable downward cofinal
set of nonzero two-sided ideals.  Countability cannot be dropped: Domanov (*A prime but not
primitive regular ring*, Uspehi Mat. Nauk **32** (1977), 219–220) constructs a prime von Neumann
regular ring that is not primitive.  (Both attributions are as recorded in the introduction of
Ara–Bell, *Primitivity of prime countable-dimensional regular algebras*, arXiv:1308.5848.)

The proof below is self-contained and elementary; it does not follow Fisher and Snider's write-up
line by line, but it is the same argument specialised to a countable ring.  Sketch: enumerate `R`
as `a 0, a 1, …` and build a chain of idempotents `e n ≠ 1` with `e n * e (n+1) = e n` such that
`e (n+1) = 1 - x * a n * y` whenever `a n ≠ 0`.  The step is the lemma above.  The union
`L = ⨆ n, R ∙ e n` is then a proper left ideal, any maximal left ideal `m ⊇ L` has zero core
(if `a * R ⊆ m` with `a = a n ≠ 0` then `x * a n * y ∈ m` and `1 - x * a n * y = e (n+1) ∈ m`),
and `R ⧸ m` is the required faithful simple module.
-/

@[expose] public section

universe u

namespace DartLean

namespace PrimitiveRing

variable {R : Type u} [Ring R]

/-- **A maximal left ideal with zero core makes `R` left primitive.**

If `m` is a maximal left ideal such that every nonzero `r : R` has some `x : R` with
`r * x ∉ m` — i.e. the core `{r | r * R ⊆ m}`, the largest two-sided ideal inside `m`, is zero —
then `R ⧸ m` is a faithful simple left `R`-module, so `P74.left R` holds. -/
theorem isPrimitive_of_isMaximal_of_core_eq_bot {m : Ideal R} (hm : m.IsMaximal)
    (hcore : ∀ r : R, r ≠ 0 → ∃ x : R, r * x ∉ m) : P74.left R := by
  refine ⟨R ⧸ (m : Submodule R R), inferInstance, inferInstance, ?_, ⟨fun {r₁ r₂} hr ↦ ?_⟩⟩
  · exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm)
  · -- `r₁ - r₂` kills the quotient, i.e. `(r₁ - r₂) * R ⊆ m`, so it is `0` by hypothesis.
    have hsub : ∀ x : R, (r₁ - r₂) * x ∈ m := by
      intro x
      have hx := hr (Submodule.Quotient.mk x)
      have e : (Submodule.Quotient.mk ((r₁ - r₂) * x) : R ⧸ (m : Submodule R R)) = 0 := by
        rw [sub_mul]
        have e₁ : (Submodule.Quotient.mk (r₁ * x) : R ⧸ (m : Submodule R R))
            = r₁ • Submodule.Quotient.mk x := rfl
        have e₂ : (Submodule.Quotient.mk (r₂ * x) : R ⧸ (m : Submodule R R))
            = r₂ • Submodule.Quotient.mk x := rfl
        rw [Submodule.Quotient.mk_sub, e₁, e₂, hx, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp e
    refine sub_eq_zero.mp ?_
    by_contra h0
    obtain ⟨x, hx⟩ := hcore _ h0
    exact hx (hsub x)

/-- **The converse of `isPrimitive_of_isMaximal_of_core_eq_bot`.**

A left primitive ring has a maximal left ideal with zero core: take `m = ann(m₀)` for any `m₀ ≠ 0`
in a faithful simple module `M`.  `R ⧸ m ≃ₗ M` by `x ↦ x • m₀`, so `m` is maximal
(`IsSimpleModule.ker_toSpanSingleton_isMaximal`), and if `r·R ⊆ m` then `r` kills
`R • m₀ = M`, hence `r = 0` by faithfulness.

This is the direction one needs to *refute* left primitivity, as in Bergman's Proposition 2. -/
theorem exists_isMaximal_core_eq_bot (h : P74.left R) :
    ∃ m : Ideal R, m.IsMaximal ∧ ∀ r : R, r ≠ 0 → ∃ x : R, r * x ∉ m := by
  obtain ⟨M, _, _, hsimple, hfaithful⟩ := h
  have : IsSimpleModule R M := hsimple
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R M m₀) :=
    IsSimpleModule.toSpanSingleton_surjective R hm₀
  refine ⟨LinearMap.ker (LinearMap.toSpanSingleton R M m₀),
    IsSimpleModule.ker_toSpanSingleton_isMaximal R hm₀, fun r hr => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hr (eq_of_smul_eq_smul (α := M) fun y => ?_)
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : r * x ∈ LinearMap.ker (LinearMap.toSpanSingleton R M m₀) := hcon x
  rw [LinearMap.mem_ker] at hx
  have hx' : (r * x) • m₀ = 0 := hx
  rw [zero_smul]
  change r • (x • m₀) = 0
  rw [← mul_smul]
  exact hx'

/-- **The Fisher–Snider recursion step.**

Let `R` be a prime von Neumann regular ring, `e` an idempotent with `e ≠ 1` (equivalently, with
`R ∙ e ≠ R`) and `a ≠ 0`.  Then there are `x y : R` with `g := x * a * y` a *nonzero* idempotent
satisfying `e * g = 0`.

Consequently `f := 1 - g` is an idempotent with `e * f = e` (so `R ∙ e ≤ R ∙ f`), with `f ≠ 1`
(so `R ∙ f ≠ R`), and with `1 - x * a * y = f ∈ R ∙ f`: the left ideal grows, stays proper, and
now meets the two-sided ideal generated by `a` in the strong sense needed to kill the core.

Primeness is used twice, to sandwich `a` between two copies of `1 - e`; regularity then turns the
resulting nonzero element `u` of `(1 - e) R a R (1 - e)` into the idempotent `u * v`. -/
theorem exists_idempotent_mul_mul_of_prime_of_vonNeumannRegular
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular R) {e : R} (he : IsIdempotentElem e) (hne : e ≠ 1) {a : R}
    (ha : a ≠ 0) :
    ∃ x y : R, IsIdempotentElem (x * a * y) ∧ x * a * y ≠ 0 ∧ e * (x * a * y) = 0 := by
  have h1e : (1 : R) - e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hemul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  -- `(1 - e) R a ≠ 0` by primeness.
  obtain ⟨r, hr⟩ : ∃ r : R, (1 - e) * r * a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime (1 - e) a hcon with h | h
    · exact h1e h
    · exact ha h
  -- `((1 - e) r a) R (1 - e) ≠ 0`, again by primeness.
  obtain ⟨s, hs⟩ : ∃ s : R, ((1 - e) * r * a) * s * (1 - e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime ((1 - e) * r * a) (1 - e) hcon with h | h
    · exact hr h
    · exact h1e h
  set u : R := ((1 - e) * r * a) * s * (1 - e) with hu
  obtain ⟨v, hv⟩ := hreg u
  refine ⟨(1 - e) * r, s * (1 - e) * v, ?_, ?_, ?_⟩
  · -- `(u * v)` is idempotent because `u * v * u = u`.
    have hgu : (1 - e) * r * a * (s * (1 - e) * v) = u * v := by rw [hu]; noncomm_ring
    rw [hgu]
    change u * v * (u * v) = u * v
    rw [← mul_assoc, ← hv]
  · have hgu : (1 - e) * r * a * (s * (1 - e) * v) = u * v := by rw [hu]; noncomm_ring
    rw [hgu]
    intro h0
    apply hs
    calc u = u * v * u := hv
      _ = 0 := by rw [h0, zero_mul]
  · -- `e` kills `u` on the left, since `u` starts with `1 - e`.
    have hgu : (1 - e) * r * a * (s * (1 - e) * v) = u * v := by rw [hu]; noncomm_ring
    rw [hgu, hu]
    calc e * ((1 - e) * r * a * s * (1 - e) * v)
        = (e * (1 - e)) * (r * a * s * (1 - e) * v) := by noncomm_ring
      _ = 0 := by rw [hemul, zero_mul]

/-- **Fisher–Snider**: a countable prime von Neumann regular ring is left primitive.

`[Nontrivial R]` is genuinely needed and is *not* part of `DART`'s hypothesis list: the zero ring
satisfies the elementwise primeness formula vacuously and is von Neumann regular and countable,
but it has no simple module at all, so it is not primitive.  (Under the ideal-theoretic
definition of a prime ring — "`0` is a prime ideal" — the zero ring is excluded, prime ideals
being proper by convention, so this is a formalisation artefact of the elementwise phrasing of
`P9` rather than an error in `DART`.)

The proof is the recursion described at the top of this file. -/
theorem isPrimitive_of_countable_of_prime_of_vonNeumannRegular [Nontrivial R] [Countable R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hreg : IsVonNeumannRegular R) : P74.left R := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat R
  -- The recursion step, packaged as a total function by making the hypotheses part of the
  -- conclusion (they hold at every stage of the recursion, by the invariant below).
  have hstep : ∀ b c : R, ∃ f : R, IsIdempotentElem b → b ≠ 1 →
      IsIdempotentElem f ∧ f ≠ 1 ∧ b * f = b ∧ (c ≠ 0 → ∃ x y : R, f = 1 - x * c * y) := by
    intro b c
    by_cases hb : IsIdempotentElem b ∧ b ≠ 1
    · by_cases hc : c = 0
      · exact ⟨b, fun h1 h2 => ⟨h1, h2, h1, fun hc' => absurd hc hc'⟩⟩
      · obtain ⟨x, y, hidem, hne0, hkill⟩ :=
          exists_idempotent_mul_mul_of_prime_of_vonNeumannRegular hprime hreg hb.1 hb.2 hc
        refine ⟨1 - x * c * y, fun _ _ => ⟨?_, ?_, ?_, fun _ => ⟨x, y, rfl⟩⟩⟩
        · change (1 - x * c * y) * (1 - x * c * y) = 1 - x * c * y
          have : (1 - x * c * y) * (1 - x * c * y)
              = 1 - x * c * y - (x * c * y - (x * c * y) * (x * c * y)) := by noncomm_ring
          rw [this, hidem, sub_self, sub_zero]
        · intro hcon
          exact hne0 (sub_eq_self.mp hcon)
        · rw [mul_sub, mul_one, hkill, sub_zero]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose F hF using hstep
  -- The chain of idempotents.
  obtain ⟨e, he0, hesucc⟩ : ∃ e : ℕ → R, e 0 = 0 ∧ ∀ n, e (n + 1) = F (e n) (enum n) :=
    ⟨fun n => Nat.rec 0 (fun n b => F b (enum n)) n, rfl, fun _ => rfl⟩
  have hinv : ∀ n, IsIdempotentElem (e n) ∧ e n ≠ 1 := by
    intro n
    induction n with
    | zero => exact ⟨by rw [he0]; exact IsIdempotentElem.zero, by rw [he0]; exact zero_ne_one⟩
    | succ n ih =>
        obtain ⟨h1, h2, _, _⟩ := hF (e n) (enum n) ih.1 ih.2
        exact ⟨by rw [hesucc n]; exact h1, by rw [hesucc n]; exact h2⟩
  have hchain : ∀ n, e n * e (n + 1) = e n := by
    intro n
    obtain ⟨_, _, h3, _⟩ := hF (e n) (enum n) (hinv n).1 (hinv n).2
    rw [hesucc n]; exact h3
  -- The union of the chain of principal left ideals it generates.
  set L : Ideal R := ⨆ n, Ideal.span {e n} with hL
  have hmono : Monotone fun n => (Ideal.span {e n} : Ideal R) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.mpr ⟨e n, by simpa [smul_eq_mul] using hchain n⟩
  have hone : ∀ n : ℕ, (1 : R) ∉ (Ideal.span {e n} : Ideal R) := by
    intro n hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hc
    exact (hinv n).2 (by rw [← one_mul (e n), ← hc, mul_assoc, (hinv n).1])
  have hLtop : L ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, hL,
      Submodule.mem_iSup_of_directed _ (hmono.directed_le)]
    rintro ⟨n, hn⟩
    exact hone n hn
  obtain ⟨m, hm, hLm⟩ := L.exists_le_maximal hLtop
  have hmem : ∀ n, e n ∈ m := by
    intro n
    refine hLm ?_
    rw [hL, Submodule.mem_iSup_of_directed _ hmono.directed_le]
    exact ⟨n, Ideal.mem_span_singleton_self _⟩
  -- The core of `m` is zero.
  refine isPrimitive_of_isMaximal_of_core_eq_bot hm fun r hr => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨n, rfl⟩ := henum r
  obtain ⟨_, _, _, h4⟩ := hF (e n) (enum n) (hinv n).1 (hinv n).2
  obtain ⟨x, y, hxy⟩ := h4 hr
  have hxym : x * enum n * y ∈ m := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hcon y)
  have : (1 : R) ∈ m := by
    have := m.add_mem (hmem (n + 1)) hxym
    rwa [hesucc n, hxy, sub_add_cancel] at this
  exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr this)

end PrimitiveRing

end DartLean
