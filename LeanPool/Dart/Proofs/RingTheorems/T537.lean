/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P165.Def
public import LeanPool.Dart.Proofs.RingProperties.P171.Def
import Mathlib.Tactic.LinearCombination

/-! # Database of Ring Theory logic entry 000537 -/

@[expose] public section

universe u

namespace DartLean

namespace T537

variable {R : Type u} [CommRing R]

/-- The colon ideal `(I : t) = {r | r * t ∈ I}`.  (Mathlib's `Submodule.colon` would do, but
this elementwise form keeps membership definitional.) -/
def colonElem (I : Ideal R) (t : R) : Ideal R where
  carrier := {r | r * t ∈ I}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by simpa [add_mul] using I.add_mem ha hb
  smul_mem' c x hx := by simpa [smul_eq_mul, mul_assoc] using I.mul_mem_left c hx

@[simp] theorem mem_colonElem {I : Ideal R} {t r : R} : r ∈ colonElem I t ↔ r * t ∈ I := Iff.rfl

/-- **Almost maximality, packaged.**  If every modulus of a pairwise-solvable system of
congruences contains one fixed *nonzero* ideal `K`, the system has a simultaneous solution.

This is the step Gill states as "if `⋂ I_α ≠ 0` the system is solvable by almost maximality":
push the system into `R ⧸ K`, solve it there by `hquot`, and lift, using
`comap π (map π (I i)) = I i ⊔ K = I i`. -/
theorem solvable_of_le (hquot : ∀ I : Ideal R, I ≠ ⊥ → CongruenceSolvable (R ⧸ I))
    {K : Ideal R} (hK : K ≠ ⊥) {ι : Type u} (b : ι → Ideal R) (r : ι → R)
    (hle : ∀ i, K ≤ b i)
    (hpair : ∀ i j, ∃ x, x - r i ∈ b i ∧ x - r j ∈ b j) :
    ∃ x, ∀ i, x - r i ∈ b i := by
  have hsurj := Ideal.Quotient.mk_surjective (I := K)
  have hpair' : ∀ i j, ∃ y : R ⧸ K,
      y - (Ideal.Quotient.mk K) (r i) ∈ (b i).map (Ideal.Quotient.mk K) ∧
      y - (Ideal.Quotient.mk K) (r j) ∈ (b j).map (Ideal.Quotient.mk K) := by
    intro i j
    obtain ⟨x, hi, hj⟩ := hpair i j
    refine ⟨Ideal.Quotient.mk K x, ?_, ?_⟩
    · rw [← map_sub]; exact Ideal.mem_map_of_mem _ hi
    · rw [← map_sub]; exact Ideal.mem_map_of_mem _ hj
  obtain ⟨y, hy⟩ := hquot K hK ι (fun i ↦ (b i).map (Ideal.Quotient.mk K))
    (fun i ↦ Ideal.Quotient.mk K (r i)) hpair'
  obtain ⟨x, rfl⟩ := hsurj y
  refine ⟨x, fun i ↦ ?_⟩
  have h1 := hy i
  rw [← map_sub] at h1
  have h2 : x - r i ∈ Ideal.comap (Ideal.Quotient.mk K) ((b i).map (Ideal.Quotient.mk K)) := h1
  rwa [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr (hle i)] at h2

/-- In a ring with a totally ordered ideal lattice, a zero divisor produces a *square-zero*
element: if `a * b = 0` with `a, b ≠ 0` and (say) `(a) ⊆ (b)`, write `a = c * b`; then
`a * a = c * (a * b) = 0`. -/
theorem exists_sq_zero (huni : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : ∃ t : R, t ≠ 0 ∧ t * t = 0 := by
  rcases huni (Ideal.span {a}) (Ideal.span {b}) with h | h
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self a))
    exact ⟨a, ha, by linear_combination (-a) * hc + c * hab⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b))
    exact ⟨b, hb, by linear_combination (-b) * hc + c * hab⟩

/-- **Gill (1971), Proposition 1** (J. London Math. Soc. (2) **4**, 140–146), p. 141, the
substantive step: *an almost maximal valuation ring containing a nonzero square-zero element is
maximal* — every **pairwise**-solvable system of congruences is solvable.

`huni` is uniseriality (`P76`), `hquot` is the almost-maximality clause of `P165`.

Two deviations from the printed proof.  Gill puts
`A' = {α : I_α ⊆ I_{α₀}}`; with that reading the final verification for `α ∉ A'` does **not** go
through, because `I_{α₀} ⊊ I_α ⊊ Rt` is possible and then neither `z₀t ∈ I_α` nor
`I_{α₀} + I_α = I_α` is available.  Taking `A' = {α : I_α ⊆ Rt}` (below) repairs this, and every
other step of Gill's argument goes through verbatim.  Secondly, Gill obtains `t` from the
nilradical; over a uniserial ring the square-zero element comes directly out of any zero divisor
(`exists_sq_zero`), which is shorter. -/
theorem solvable_of_pairwise (huni : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    (hquot : ∀ I : Ideal R, I ≠ ⊥ → CongruenceSolvable (R ⧸ I))
    {t : R} (ht0 : t ≠ 0) (ht2 : t * t = 0)
    {ι : Type u} (I : ι → Ideal R) (c : ι → R)
    (hpair : ∀ i j, ∃ x, x - c i ∈ I i ∧ x - c j ∈ I j) :
    ∃ x, ∀ i, x - c i ∈ I i := by
  have hspanne : (Ideal.span {t} : Ideal R) ≠ ⊥ := fun h ↦ ht0 (Ideal.span_singleton_eq_bot.mp h)
  -- Pairwise solvability, restated: if `I i ≤ I j` then `c i - c j ∈ I j`.
  have hdiff : ∀ i j : ι, I i ≤ I j → c i - c j ∈ I j := by
    intro i j hij
    obtain ⟨x, hi, hj⟩ := hpair i j
    have : (c i - x) + (x - c j) ∈ I j := add_mem (hij (by simpa using neg_mem hi)) hj
    simpa using this
  by_cases hall : ∀ i, (Ideal.span {t} : Ideal R) ≤ I i
  · exact solvable_of_le hquot hspanne I c hall hpair
  push Not at hall
  obtain ⟨a₀, ha₀⟩ := hall
  have ha₀' : I a₀ ≤ Ideal.span {t} := (huni (I a₀) (Ideal.span {t})).resolve_right ha₀
  -- Gill's index set, repaired: `A' = {α : I_α ⊆ Rt}`.
  set A' : Type u := {a : ι // I a ≤ Ideal.span {t}} with hA'
  -- Step 5: for `α ∈ A'`, `c α - c α₀ ∈ Rt`, say `= z α * t`.
  have hz : ∀ a : A', ∃ z : R, c a.val - c a₀ = z * t := by
    intro a
    obtain ⟨x, hi, hj⟩ := hpair a.val a₀
    have hmem : c a.val - c a₀ ∈ Ideal.span {t} := by
      have : (c a.val - x) + (x - c a₀) ∈ Ideal.span {t} :=
        add_mem (a.property (by simpa using neg_mem hi)) (ha₀' hj)
      simpa using this
    obtain ⟨z, hzz⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨z, hzz.symm⟩
  choose z hzspec using hz
  -- Step 6: the derived system `z ≡ z α (mod (I α : t))` is pairwise solvable ...
  let J : A' → Ideal R := fun a ↦ colonElem (I a.val) t
  have hzt : ∀ a b : A', (z a - z b) * t = c a.val - c b.val := by
    intro a b
    linear_combination hzspec b - hzspec a
  have hpairz : ∀ a b : A', ∃ x, x - z a ∈ J a ∧ x - z b ∈ J b := by
    intro a b
    rcases huni (I a.val) (I b.val) with hab | hba
    · refine ⟨z a, by simp [J], ?_⟩
      change (z a - z b) * t ∈ I b.val
      rw [hzt a b]
      exact hdiff a.val b.val hab
    · refine ⟨z b, ?_, by simp [J]⟩
      change (z b - z a) * t ∈ I a.val
      rw [hzt b a]
      exact hdiff b.val a.val hba
  -- ... and all its moduli contain the nonzero ideal `Rt`, since `t * t = 0`.
  have hKJ : ∀ a : A', (Ideal.span {t} : Ideal R) ≤ J a := by
    intro a
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change t * t ∈ I a.val
    rw [ht2]; exact zero_mem _
  obtain ⟨z₀, hz₀⟩ := solvable_of_le hquot hspanne J z hKJ hpairz
  -- Step 7: `c α₀ + z₀ * t` solves the original system.
  refine ⟨c a₀ + z₀ * t, fun i ↦ ?_⟩
  by_cases hi : I i ≤ Ideal.span {t}
  · have h1 := hz₀ ⟨i, hi⟩
    have h2 : (z₀ - z ⟨i, hi⟩) * t ∈ I i := h1
    have h3 : c a₀ + z₀ * t - c i = (z₀ - z ⟨i, hi⟩) * t := by
      linear_combination -hzspec ⟨i, hi⟩
    rw [h3]; exact h2
  · have hspan : (Ideal.span {t} : Ideal R) ≤ I i := (huni (I i) _).resolve_left hi
    have h1 : z₀ * t ∈ I i := hspan (Ideal.mem_span_singleton'.mpr ⟨z₀, rfl⟩)
    have h2 : c a₀ - c i ∈ I i := hdiff a₀ i (ha₀'.trans hspan)
    have h3 : c a₀ + z₀ * t - c i = (c a₀ - c i) + z₀ * t := by ring
    rw [h3]; exact add_mem h2 h1

end T537

variable {R : Type u} [Ring R]

/-- DART `LOG_000537`: "ring is almost maximal valuation ring AND ring is NOT maximal ring
===> ring is domain".

`P165` is "almost maximal valuation ring" (uniserial, and `R ⧸ I` congruence-solvable for every
nonzero ideal `I`), `P171` is "maximal ring" (commutative and linearly compact, `P170`), `P8` is
`IsDomain`.  DART's `lacks` on `PROP_000171` is the negation, so the rule is
`P165 R ∧ ¬ P171 R → P8 R`.

No extra `Nontrivial` hypothesis is needed: the zero ring is vacuously linearly compact, hence
a maximal ring, so `¬ P171 R` already rules it out.

This is the contrapositive of **D. T. Gill, *Almost maximal valuation rings*, J. London Math.
Soc. (2) 4 (1971) 140–146, Proposition 1, p. 141**: *a valuation ring which is not a domain is
almost maximal iff it is maximal* (DART's own chain `LOG_000537 → CITE_000541 → PUB_000290` is
exactly this paper).  Gill's proof is transcribed in `T537.solvable_of_pairwise`, together with
a repair of a genuine gap in the published index set `A'`.

Note that `P170` asks only for *finitely* solvable systems to be solvable, which is a weaker
hypothesis than the pairwise solvability Gill's argument consumes, so no chain argument
converting finite solvability to pairwise solvability is needed. -/
@[dart_ring_theorem]
theorem T537 : P165 R ∧ ¬ P171 R → P8 R := by
  dsimp [P8, P165, P171]
  rintro ⟨⟨hcomm, huni, hquot⟩, hnotmax⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  -- The zero ring is linearly compact, so `¬ P171` forces nontriviality.
  have hnt : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with hs | hs
    · exact absurd ⟨hcomm, fun ι I c _ ↦ ⟨0, fun i ↦ by simp [Subsingleton.elim (0 - c i) 0]⟩⟩
        hnotmax
    · exact hs
  have hnzd : ∀ {a b : R}, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht0, ht2⟩ := T537.exists_sq_zero huni hcon.1 hcon.2 hab
    refine hnotmax ⟨hcomm, fun ι I c hfin ↦ ?_⟩
    classical
    refine T537.solvable_of_pairwise huni hquot ht0 ht2 I c fun i j ↦ ?_
    obtain ⟨x, hx⟩ := hfin {i, j}
    exact ⟨x, hx i (by simp), hx j (by simp)⟩
  have : NoZeroDivisors R := ⟨hnzd⟩
  exact { }

end DartLean
