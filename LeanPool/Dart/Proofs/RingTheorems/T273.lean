/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.Tactic.NoncommRing

/-! ## Generic (opposite-free) core: Goldie's theorem for a domain acting on itself

DART `LOG_000273` (`app = "ring"`, `active = true`, `variety = 1`, citation `CITE_000066`, Lam,
*Lectures on Modules and Rings*, p. 266 — the citation location, inside the proof of Theorem
(7.58), only *mentions* the actual source theorem as a forward reference; the real source is
Theorem (10.22) itself, on p. 304-305, "(Goldie) For any domain `R`: `R` is right Ore ↔
`u.dim(R_R) = 1` ↔ `u.dim(R_R) < ∞`"): *"ring is Ore domain on the right ↔ ring is domain AND
ring is finite uniform dimension on the right"*.

Since `P69` (`toPred R := IsDomain R ∧ Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`)
is a *left*-handed formalization of the Ore condition (this repo's convention — Mathlib's
`OreLocalization.OreSet` file is itself titled "(Left) Ore sets and rings"), and `P85` is a
left-module ("left ideal") uniform-dimension predicate, DART's "on the right" reading is
`P69.right R ↔ P8 R ∧ P85.right R`, i.e. everything below is proved once for a domain `T`
acting on itself as a *left* module, then instantiated at `T := Rᵐᵒᵖ`.

Lam's proof of (10.22): "(1) ↔ (2) ⟹ (3) are obvious. We finish by showing (3) ⟹ (1)." Both
halves are formalized below, and **both directions of the DART equivalence close completely**:

* `findim_of_oreSet`, the easy direction "(1) ⟹ (2) ⟹ (3)" collapsed into one step: the Ore
  condition already says any two nonzero *principal* left ideals intersect nontrivially, which
  immediately makes any two nonzero left ideals intersect nontrivially (pick nonzero elements of
  each, apply Ore to those), i.e. `T` is a *uniform* left `T`-module — in particular it has no
  infinite independent family of nonzero left ideals (an independent family's first two members
  would have to be disjoint, contradicting uniformity).
* `linearIndependent_of_ne_common_left_multiple` is the engine of Lam's hard direction
  "(3) ⟹ (1)", used directly inside `T273`'s backward case (by contraposition, exactly as in
  the book): if the Ore condition fails, witnesses `a ≠ 0` and `b ≠ 0` are found with no nonzero
  common left multiple (`T ∙ a ⊓ T ∙ b = ⊥`), and Lam's own linear-independence argument for
  `{b * a ^ i}` — proved here by induction, peeling off the lowest-degree coefficient at each
  step exactly as in the book's proof — produces the infinite independent family directly (via
  `iSupIndep_iff_linearIndependent_of_ne_zero`, so no bespoke "infinite sup = eventual finite
  sum" bookkeeping is needed on top of the linear-independence fact itself).
-/

@[expose] public section

namespace DartLean



section Core

variable {T : Type*} [Ring T] [IsDomain T]

/-- **The easy direction of Goldie's theorem (10.22), "(1) ⟹ (2) ⟹ (3)" collapsed.**

If `T` satisfies the (left) Ore condition, then `T` has no infinite independent family of
nonzero left ideals. Take the first two members `f 0`, `f 1` of a hypothetical such family;
being nonzero, they contain nonzero elements `p ∈ f 0`, `q ∈ f 1`. The Ore condition applied to
`(q, p)` gives `r' s'` with `s' ≠ 0` and `s' * q = r' * p`; this common value lies in both
`f 0` (as `r' * p`, `p ∈ f 0`) and `f 1` (as `s' * q`, `q ∈ f 1`), and is nonzero (`T` a domain,
`s', q ≠ 0`) — contradicting that an independent family's members `f 0`, `f 1` must be disjoint
(`iSupIndep.pairwiseDisjoint`, which holds unconditionally, without needing the lattice of left
ideals to be distributive). -/
theorem findim_of_oreSet (h : Nonempty (OreLocalization.OreSet (nonZeroDivisors T))) :
    ¬ ∃ f : ℕ → Submodule T T, (∀ n, f n ≠ ⊥) ∧ iSupIndep f := by
  obtain ⟨inst⟩ := h
  rintro ⟨f, hne, hind⟩
  obtain ⟨p, hpf, hp0⟩ := (f 0).ne_bot_iff.mp (hne 0)
  obtain ⟨q, hqf, hq0⟩ := (f 1).ne_bot_iff.mp (hne 1)
  obtain ⟨r', s', hrs⟩ :=
    (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors).mp ⟨inst⟩ q
      ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp0⟩
  have hs'0 : (s' : T) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s'.property
  have hcommon0 : (s' : T) * q ∈ f 0 := hrs ▸ (f 0).smul_mem (r' : T) hpf
  have hcommon1 : (s' : T) * q ∈ f 1 := (f 1).smul_mem (s' : T) hqf
  exact (mul_ne_zero hs'0 hq0)
    (Submodule.disjoint_def.mp (hind.pairwiseDisjoint (by decide : (0 : ℕ) ≠ 1)) _
      hcommon0 hcommon1)

/-- **Lam's linear-independence lemma, the engine of "(3) ⟹ (1)".**

If `a ≠ 0`, `b ≠ 0`, and `a`, `b` have no nonzero common left multiple (`p * a = q * b ⟹
q * b = 0`), then the family `i ↦ b * a ^ i` is `T`-linearly independent.

Proof, by strong induction on the length `m` of the (finite) support: given
`∑_{j < m+1} l j • (b * a ^ j) = 0`, split off the lowest term
(`Finset.sum_range_succ'`) to get `S * a + l 0 * b = 0` where `S := ∑_{k < m} l (k+1) * (b * a ^ k)`
(the higher-degree terms all factor a copy of `a` on the right). Then `l 0 * b = (-S) * a` is a
common left multiple of `a` and `b`, forcing `l 0 * b = 0` by hypothesis, hence `l 0 = 0`
(`T` a domain, `b ≠ 0`); feeding this back gives `S * a = 0`, hence `S = 0` (`T` a domain,
`a ≠ 0`), and the induction hypothesis applied to the shifted coefficients `l (· + 1)` finishes
the remaining indices. This is exactly Lam's proof of (10.22), transcribed from right ideals /
right modules to left ideals / left modules (the direction this repo's `P85`/`OreSet` use). -/
theorem linearIndependent_of_ne_common_left_multiple {a b : T} (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    LinearIndependent T (fun i : ℕ => b * a ^ i) := by
  classical
  have key : ∀ m : ℕ, ∀ l : ℕ → T,
      (∑ j ∈ Finset.range m, l j * (b * a ^ j) = 0) → ∀ j ∈ Finset.range m, l j = 0 := by
    intro m
    induction m with
    | zero => intro l _ j hj; simp at hj
    | succ m ih =>
      intro l hl j hj
      rw [Finset.sum_range_succ', pow_zero, mul_one] at hl
      set S : T := ∑ k ∈ Finset.range m, l (k + 1) * (b * a ^ k) with hSdef
      have hexpand : ∑ k ∈ Finset.range m, l (k + 1) * (b * a ^ (k + 1)) = S * a := by
        rw [hSdef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]
        noncomm_ring
      rw [hexpand] at hl
      -- `hl : S * a + l 0 * b = 0`
      have hl0b : l 0 * b = 0 := by
        refine hz (-S) (l 0) ?_
        have hstep : S * a = -(l 0 * b) := eq_neg_of_add_eq_zero_left hl
        rw [neg_mul, hstep, neg_neg]
      have hSa : S * a = 0 := by rw [hl0b, add_zero] at hl; exact hl
      have hS0 : S = 0 := (mul_eq_zero.mp hSa).resolve_right ha
      match j, hj with
      | 0, _ => exact (mul_eq_zero.mp hl0b).resolve_right hb
      | (k + 1), hjk =>
          have hkm : k < m := Nat.succ_lt_succ_iff.mp (Finset.mem_range.mp hjk)
          exact ih (fun i => l (i + 1)) hS0 k (Finset.mem_range.mpr hkm)
  rw [linearIndependent_iff']
  intro s g hsum i his
  set n := s.sup id + 1 with hndef
  have hsub : s ⊆ Finset.range n :=
    fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  set g' : ℕ → T := fun j => if j ∈ s then g j else 0 with hg'def
  have hsum' : ∑ j ∈ Finset.range n, g' j * (b * a ^ j) = 0 := by
    rw [← Finset.sum_subset hsub (fun j _ hjs => by simp [hg'def, hjs])]
    calc ∑ j ∈ s, g' j * (b * a ^ j) = ∑ j ∈ s, g j • (b * a ^ j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [hg'def, hj, smul_eq_mul]
      _ = 0 := hsum
  have := key n g' hsum' i (hsub his)
  simpa [hg'def, his] using this

end Core

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T273 : P69.right R ↔ P8 R ∧ P85.right R := by
  dsimp only [RingProperty.right, P69, P85, SymmetricRingProperty.coe_apply]
  constructor
  · rintro ⟨hdom, hore⟩
    have := hdom
    exact ⟨(P8.symmetric_iff' R).mpr hdom, findim_of_oreSet hore⟩
  · rintro ⟨hdom, hfd⟩
    have : IsDomain Rᵐᵒᵖ := (P8.symmetric_iff' R).mp hdom
    refine ⟨inferInstance, ?_⟩
    by_contra hcon
    rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors] at hcon
    push Not at hcon
    obtain ⟨b, a, hab⟩ := hcon
    have ha0 : (a : Rᵐᵒᵖ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
    have hb0 : b ≠ 0 := by
      intro hb0
      exact (hab 0 a) (by simp [hb0])
    have hz : ∀ p q : Rᵐᵒᵖ, p * (a : Rᵐᵒᵖ) = q * b → q * b = 0 := by
      intro p q hpq
      by_contra hq0
      exact hab p ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hq0 (by simp [h]))⟩ hpq.symm
    exact hfd ⟨fun i => Rᵐᵒᵖ ∙ (b * (a : Rᵐᵒᵖ) ^ i), fun n => by
      simp only [ne_eq, Submodule.span_singleton_eq_bot]
      exact mul_ne_zero hb0 (pow_ne_zero n ha0),
      (iSupIndep_iff_linearIndependent_of_ne_zero
        (fun i => mul_ne_zero hb0 (pow_ne_zero i ha0))).mpr
        (linearIndependent_of_ne_common_left_multiple ha0 hb0 hz)⟩

end DartLean
