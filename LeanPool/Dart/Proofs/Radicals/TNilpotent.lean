/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Radical

/-! # Left T-nilpotence

`IsLeftTNilpotent`, Nakayama for it.
-/

@[expose] public section

universe u v

namespace DartLean

variable {R : Type u} [Ring R]

/-- **Left T-nilpotence** of an ideal `J`, spelled exactly as in `P97.left`: for every sequence
`f : ℕ → J` there is an `n` with `f 0 * f 1 * ⋯ * f n = 0` (products in *index* order).

This is the same predicate `P97` states inline, factored out
so that the Nakayama-type lemmas below can be stated for a general ideal. -/
def IsLeftTNilpotent (J : Ideal R) : Prop :=
  ∀ f : ℕ → R, (∀ i, f i ∈ J) → ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0

/-- One step of the "descend into `J • M`" recursion: if `J • M = M` and `a • z ≠ 0`, then the
product `a * b` still acts nontrivially on some element, for a suitable `b ∈ J`.

Proof: `z` lies in `J • ⊤`, so it is a finite sum `Σ bᵢ • wᵢ` with `bᵢ ∈ J`; if every
`(a * bᵢ) • wᵢ` vanished then `a • z = 0`. -/
theorem exists_mem_smul_ne_zero {M : Type v} [AddCommGroup M] [Module R M] {J : Ideal R}
    (hJM : J • (⊤ : Submodule R M) = ⊤) {a : R} {z : M} (haz : a • z ≠ 0) :
    ∃ (b : R) (w : M), b ∈ J ∧ (a * b) • w ≠ 0 := by
  have hz : z ∈ J • (⊤ : Submodule R M) := by rw [hJM]; exact Submodule.mem_top
  have key : ∀ y ∈ J • (⊤ : Submodule R M),
      a • y = 0 ∨ ∃ (b : R) (w : M), b ∈ J ∧ (a * b) • w ≠ 0 := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro b hb w _
      by_cases h : (a * b) • w = 0
      · exact Or.inl (by rw [← mul_smul]; exact h)
      · exact Or.inr ⟨b, w, hb, h⟩
    · rintro x y (hx | hx) (hy | hy)
      · exact Or.inl (by rw [smul_add, hx, hy, add_zero])
      · exact Or.inr hy
      · exact Or.inr hx
      · exact Or.inr hx
  exact (key z hz).resolve_left haz

/-- **Nakayama's lemma for a left T-nilpotent ideal** (no finite generation needed).

Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131), Theorem (23.16), p. 342,
implication (1) ⟹ (2), mirrored to this repo's left-handed convention: if `J` is left T-nilpotent
then `J • M ≠ M` for every nonzero left module `M`.

Proof: if `J • M = M`, start from `1 • x ≠ 0` for some `x ≠ 0` and iterate
`exists_mem_smul_ne_zero`, producing `bᵢ ∈ J` with every initial product
`b₀ b₁ ⋯ bₙ` acting nontrivially on some element, hence nonzero — contradicting left
T-nilpotence. -/
theorem smul_top_ne_top_of_isLeftTNilpotent {J : Ideal R} (hT : IsLeftTNilpotent J)
    {M : Type v} [AddCommGroup M] [Module R M] [Nontrivial M] :
    J • (⊤ : Submodule R M) ≠ ⊤ := by
  intro hJM
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  -- pairs `(a, z)` with `a • z ≠ 0`
  choose b w hbJ hbw using fun q : {q : R × M // q.1 • q.2 ≠ 0} =>
    exists_mem_smul_ne_zero hJM q.property
  set next : {q : R × M // q.1 • q.2 ≠ 0} → {q : R × M // q.1 • q.2 ≠ 0} :=
    fun q => ⟨(q.val.1 * b q, w q), hbw q⟩ with hnext
  set q₀ : {q : R × M // q.1 • q.2 ≠ 0} := ⟨(1, x), by simpa using hx⟩ with hq₀
  set seq : ℕ → {q : R × M // q.1 • q.2 ≠ 0} := fun n => next^[n] q₀ with hseqdef
  have hstep : ∀ n, (seq (n + 1)).val.1 = (seq n).val.1 * b (seq n) := by
    intro n
    rw [hseqdef]
    simp only [Function.iterate_succ_apply', hnext]
  set f : ℕ → R := fun n => b (seq n) with hf
  have hfJ : ∀ i, f i ∈ J := fun i => hbJ (seq i)
  have hq₀val : (seq 0).val.1 = 1 := by rw [hseqdef]; simp [hq₀]
  have hprod : ∀ n : ℕ,
      (seq (n + 1)).val.1 = (List.ofFn (fun i : Fin (n + 1) => f i)).prod := by
    intro n
    induction n with
    | zero => rw [hstep 0, hq₀val, one_mul]; simp [hf]
    | succ n ih =>
      have hlast : (List.ofFn (fun i : Fin (n + 1 + 1) => f i)).prod
          = (List.ofFn (fun i : Fin (n + 1) => f i)).prod * f (n + 1) := by
        rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
        simp
      rw [hstep (n + 1), ih, hlast]
  obtain ⟨n, hn⟩ := hT f hfJ
  have hne := (seq (n + 1)).property
  rw [hprod n, hn, zero_smul] at hne
  exact hne rfl

/-- A **left perfect ring is a left max ring**: if `R ⧸ J(R)` is Artinian (semilocal, `P24`) and
`J(R)` is left T-nilpotent (`P97.left`), then every nonzero left `R`-module has a maximal
submodule (`P148.left`).

This is the "easy" half of Bass's Theorem P for the max-ring conjunct, and the converse of
Hamsher's `T388`.  The proof is the classical three-step argument:

1. `N := J • M ≠ M` by `smul_top_ne_top_of_isLeftTNilpotent` (Lam (23.16));
2. `M ⧸ N` is a nonzero module annihilated by `J`, i.e. a module over `R ⧸ J`, which is
   *semisimple* because it is Artinian and semiprimitive; a semisimple module has a coatom
   (`IsSemisimpleModule.isCoatomic_submodule`);
3. pulling that coatom back along `M ↠ M ⧸ N ↠ (M ⧸ N) ⧸ P` — a surjection onto a simple
   module — gives a coatom of `Submodule R M` as the kernel. -/
theorem exists_isCoatom_of_isArtinianQuotient_of_isLeftTNilpotent
    (hsemi : IsArtinianRing (R ⧸ Ring.jacobson R))
    (hT : IsLeftTNilpotent (Ring.jacobson R))
    (M : Type v) [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ N : Submodule R M, IsCoatom N := by
  set J : Ideal R := Ring.jacobson R with hJ
  set N : Submodule R M := J • (⊤ : Submodule R M) with hN
  have hNtop : N ≠ ⊤ := smul_top_ne_top_of_isLeftTNilpotent hT
  have hnt : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNtop
  -- `M ⧸ N` is annihilated by `J`, hence an `R ⧸ J`-module.
  have htors : Module.IsTorsionBySet R (M ⧸ N) (J : Set R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := htors.module
  -- `R ⧸ J` is Artinian and semiprimitive, hence semisimple.
  have : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have : IsSemisimpleModule R (M ⧸ N) :=
    htors.isSemisimpleModule_iff.mp (IsSemisimpleRing.isSemisimpleModule)
  -- A nonzero semisimple module has a maximal submodule.
  obtain htop | ⟨P, hP, -⟩ :=
    IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R (M ⧸ N))
  · exact absurd htop bot_ne_top
  · have : IsSimpleModule R ((M ⧸ N) ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
    exact ⟨LinearMap.ker (P.mkQ ∘ₗ N.mkQ),
      LinearMap.isCoatom_ker_of_surjective (P.mkQ_surjective.comp N.mkQ_surjective)⟩

end DartLean
