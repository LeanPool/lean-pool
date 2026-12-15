/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P165.Def
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Bezout
public import LeanPool.Dart.Proofs.Completion.LinearCompact
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P149.Def

/-!
# Small linearly compact rings are Artinian

**T. S. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums of
cyclics*, J. Algebra 32 (1974) 152–172, step 2 of the proof of Theorem 6.9 (p. 171).**

Their argument, extracted from its FGC context and stated for an arbitrary ring: if a ring `S`
admits a strictly decreasing chain of ideals `A 0 ⊋ A 1 ⊋ ⋯` and every *pairwise solvable* system
of congruences over `S` is solvable (`CongruenceSolvable`, the congruence half of DART's
`PROP_000164`, "maximal valuation ring"), then `|S| ≥ 2 ^ ℵ₀`.  Indeed, picking
`a n ∈ A n \ A (n+1)` and reading a bit sequence `b : ℕ → Bool` as the system

  `x ≡ ∑_{i < n} b i · a i   (mod A n)`,   `n = 0, 1, 2, …`

gives a system that is pairwise (indeed finitely) solvable — the `n`-th partial sum solves every
congruence with index `≤ n`, because `a i ∈ A i ⊆ A m` for `i ≥ m` — hence solvable; and two
distinct bit sequences give solutions differing by `± a m` mod `A (m+1)` at the first index `m`
where they disagree, so the solutions are distinct.

The contrapositive is what gets used:

* `isArtinianRing_of_congruenceSolvable` — a **countable** congruence-solvable ring is Artinian;
* `isNoetherianRing_of_congruenceSolvable_quotient` — a countable ring all of whose *proper*
  quotients are congruence-solvable (e.g. a countable *almost maximal* valuation ring, DART's
  `PROP_000165`) is Noetherian;
* `IsAlmostMaximalValuation.isPrincipalIdealRing_of_countable` — and hence a principal ideal ring.

Nothing here is about valuation rings: no uniseriality is used until the very last step, where it
only supplies the Bézout property.  In particular the results apply verbatim to countable
*almost maximal Bézout domains*, which is the shape needed for the FGC rules `T517` / `T538`.
-/

@[expose] public section

universe u

namespace DartLean



section Core

variable {R : Type u} [Ring R]

/-- The centres of the Shores–Wiegand system attached to a bit sequence `b`:
`congruenceCentre a b n = ∑_{i < n} (if b i then a i else 0)`. -/
def congruenceCentre (a : ℕ → R) (b : ℕ → Bool) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, if b i then a i else 0

theorem congruenceCentre_succ (a : ℕ → R) (b : ℕ → Bool) (n : ℕ) :
    congruenceCentre a b (n + 1) = congruenceCentre a b n + (if b n then a n else 0) :=
  Finset.sum_range_succ _ _

/-- Consecutive centres differ by elements drawn from the tail of the chain, so the `n`-th centre
solves the `m`-th congruence for every `m ≤ n`. -/
theorem congruenceCentre_sub_mem {A : ℕ → Ideal R} (hA : Antitone A) {a : ℕ → R}
    (ha : ∀ n, a n ∈ A n) (b : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    congruenceCentre a b n - congruenceCentre a b m ∈ A m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 : congruenceCentre a b (n + 1) - congruenceCentre a b m
        = (congruenceCentre a b n - congruenceCentre a b m) + (if b n then a n else 0) := by
      rw [congruenceCentre_succ]; abel
    rw [h1]
    refine add_mem ih ?_
    by_cases hb : b n = true
    · rw [hb, ite_eq_left rfl]
      exact hA hmn (ha n)
    · rw [Bool.not_eq_true] at hb
      rw [hb]
      simp

/-- **Shores–Wiegand (1974), Theorem 6.9, step 2**, in the form that isolates what solvability is
actually used for: only the single chain of congruences `x ≡ ∑_{i<n} b i · a i (mod A n)` has to be
solvable, for each bit sequence `b`.  Distinct bit sequences then give distinct solutions. -/
theorem exists_injective_of_chain_solvable {A : ℕ → Ideal R} {a : ℕ → R}
    (hna : ∀ n, a n ∉ A (n + 1))
    (hsol : ∀ b : ℕ → Bool, ∃ x : R, ∀ n : ℕ, x - congruenceCentre a b n ∈ A n) :
    ∃ f : (ℕ → Bool) → R, Function.Injective f := by
  classical
  choose x hx using hsol
  refine ⟨x, fun b b' hbb' => ?_⟩
  by_contra hne
  have hex : ∃ n, b n ≠ b' n := Function.ne_iff.mp hne
  set m := Nat.find hex with hm
  have hm' : b m ≠ b' m := Nat.find_spec hex
  have hlow : ∀ i < m, b i = b' i := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hcentre : congruenceCentre a b m = congruenceCentre a b' m :=
    Finset.sum_congr rfl fun i hi => by rw [hlow i (Finset.mem_range.mp hi)]
  -- The two solutions agree, so their two `(m+1)`-st congruences force `a m ∈ A (m+1)`.
  have h1 := hx b (m + 1)
  have h2 := hx b' (m + 1)
  rw [hbb'] at h1
  have h3 : congruenceCentre a b' (m + 1) - congruenceCentre a b (m + 1) ∈ A (m + 1) := by
    have := sub_mem h1 h2
    simpa using this
  rw [congruenceCentre_succ, congruenceCentre_succ, ← hcentre] at h3
  have h4 : (if b' m then a m else 0) - (if b m then a m else 0) ∈ A (m + 1) := by
    have heq : congruenceCentre a b m + (if b' m then a m else 0)
        - (congruenceCentre a b m + (if b m then a m else 0))
        = (if b' m then a m else 0) - (if b m then a m else 0) := by abel
    rwa [heq] at h3
  refine hna m ?_
  have hcase : (b m = true ∧ b' m = false) ∨ (b m = false ∧ b' m = true) := by
    revert hm'; cases hbm : b m <;> cases hbm' : b' m <;> simp
  rcases hcase with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
  · rw [hb, hb'] at h4
    simpa using neg_mem h4
  · rw [hb, hb'] at h4
    simpa using h4


/-- The chain system is finitely solvable — the `n`-th partial sum solves every congruence of
index `≤ n` — so a linearly compact ring solves it. -/
theorem exists_injective_of_isLinearlyCompact (h : IsLinearlyCompact R R) {A : ℕ → Ideal R}
    (hlt : ∀ n, A (n + 1) < A n) : ∃ f : (ℕ → Bool) → R, Function.Injective f := by
  classical
  have hA : Antitone A := antitone_nat_of_succ_le fun n => (hlt n).le
  choose a ha hna using fun n => IsConcreteLE.exists_of_lt (hlt n)
  refine exists_injective_of_chain_solvable hna fun b => ?_
  refine h.system (ι := ℕ) A (fun n => congruenceCentre a b n) fun s => ?_
  refine ⟨congruenceCentre a b (s.sup id), fun i hi => ?_⟩
  exact congruenceCentre_sub_mem hA ha b (Finset.le_sup (f := id) hi)

/-- The same, from DART's `PROP_000164`-style *pairwise* solvability. -/
theorem exists_injective_of_congruenceSolvable (h : CongruenceSolvable R) {A : ℕ → Ideal R}
    (hlt : ∀ n, A (n + 1) < A n) : ∃ f : (ℕ → Bool) → R, Function.Injective f := by
  classical
  have hA : Antitone A := antitone_nat_of_succ_le fun n => (hlt n).le
  choose a ha hna using fun n => IsConcreteLE.exists_of_lt (hlt n)
  refine exists_injective_of_chain_solvable hna fun b => ?_
  have hpair : ∀ i j : ULift.{u} ℕ, ∃ x : R,
      x - congruenceCentre a b i.down ∈ A i.down ∧
      x - congruenceCentre a b j.down ∈ A j.down := by
    intro i j
    exact ⟨congruenceCentre a b (max i.down j.down),
      congruenceCentre_sub_mem hA ha b (le_max_left _ _),
      congruenceCentre_sub_mem hA ha b (le_max_right _ _)⟩
  obtain ⟨x, hx⟩ := h (ULift.{u} ℕ) (fun i => A i.down)
    (fun i => congruenceCentre a b i.down) hpair
  exact ⟨x, fun n => hx ⟨n⟩⟩

/-- Cantor: the bit sequences are uncountable. -/
theorem uncountable_nat_arrow_bool : Uncountable (ℕ → Bool) := by
  classical
  have hset : Uncountable (Set ℕ) := by
    rw [uncountable_iff_isEmpty_embedding]
    exact ⟨fun g => Function.cantor_injective (fun s => g s) g.injective⟩
  exact Uncountable.of_equiv (Set ℕ)
    (Set.memEquiv.trans (Equiv.arrowCongr (Equiv.refl ℕ) Equiv.propEquivBool))

/-- A **countable** ring in which every strictly decreasing chain of ideals would inject the bit
sequences has no such chain: it is Artinian. -/
theorem isArtinianRing_of_no_chain [Countable R]
    (H : ∀ A : ℕ → Ideal R, (∀ n, A (n + 1) < A n) →
      ∃ f : (ℕ → Bool) → R, Function.Injective f) : IsArtinianRing R := by
  change WellFounded (α := Submodule R R) (· < ·)
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  by_contra hc
  rw [not_isEmpty_iff] at hc
  obtain ⟨f⟩ := hc
  obtain ⟨g, hg⟩ := H (fun n => f n) fun n => f.map_rel_iff.mpr (Nat.lt_succ_self n)
  have := uncountable_nat_arrow_bool
  exact not_injective_uncountable_countable g hg

/-- **A countable linearly compact ring is Artinian.**  (Shores–Wiegand's step 2 for `|R| < 𝔠`,
specialized to `|R| ≤ ℵ₀`.) -/
theorem isArtinianRing_of_isLinearlyCompact [Countable R] (h : IsLinearlyCompact R R) :
    IsArtinianRing R :=
  isArtinianRing_of_no_chain fun _ hlt => exists_injective_of_isLinearlyCompact h hlt

/-- **A countable congruence-solvable ring is Artinian** — DART's `PROP_000164` half. -/
theorem isArtinianRing_of_congruenceSolvable [Countable R] (h : CongruenceSolvable R) :
    IsArtinianRing R :=
  isArtinianRing_of_no_chain fun _ hlt => exists_injective_of_congruenceSolvable h hlt

end Core

section Comm

variable {R : Type u} [CommRing R]

/-- Passing to a quotient is strictly monotone on ideals containing the kernel. -/
theorem map_quotient_lt {I J K : Ideal R} (hIJ : I ≤ J) (hJK : J < K) :
    J.map (Ideal.Quotient.mk I) < K.map (Ideal.Quotient.mk I) := by
  refine lt_of_le_of_ne (Ideal.map_mono hJK.le) fun heq => hJK.ne ?_
  have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk I)) heq
  have hker : Ideal.comap (Ideal.Quotient.mk I) (⊥ : Ideal (R ⧸ I)) = I := Ideal.mk_ker
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker,
    sup_eq_left.mpr hIJ, sup_eq_left.mpr (hIJ.trans hJK.le)] at h1

/-- **A countable ring whose proper quotients are all Artinian is Noetherian.**

Given a strictly increasing chain of ideals, shift it so that its first term `I` is nonzero; then
`R ⧸ I` is Artinian, hence Noetherian (Hopkins–Levitzki), which the image of the chain
contradicts. -/
theorem isNoetherianRing_of_isArtinianRing_quotient
    (h : ∀ I : Ideal R, I ≠ ⊥ → IsArtinianRing (R ⧸ I)) : IsNoetherianRing R := by
  refine isNoetherian_mk ?_
  change WellFounded (α := Submodule R R) (· > ·)
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  by_contra hc
  rw [not_isEmpty_iff] at hc
  obtain ⟨f⟩ := hc
  have hgt : ∀ n : ℕ, f n < f (n + 1) := fun n => f.map_rel_iff.mpr (Nat.lt_succ_self n)
  set I : Ideal R := f 1 with hI
  have hI0 : I ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt bot_le (hgt 0))
  have hmono : ∀ m n : ℕ, m ≤ n → f m ≤ f n :=
    monotone_nat_of_le_succ fun n => (hgt n).le
  have : IsArtinianRing (R ⧸ I) := h I hI0
  have hstrict : StrictMono fun n : ℕ => Ideal.map (Ideal.Quotient.mk I) (f (n + 1)) :=
    strictMono_nat_of_lt_succ fun n =>
      map_quotient_lt (hmono 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) (hgt (n + 1))
  exact not_strictMono_of_wellFoundedGT _ hstrict

/-- **A countable ring all of whose proper quotients are linearly compact is Noetherian.**

This is the hypothesis satisfied by an *almost maximal* ring in Brandal's sense — in particular by
an almost maximal valuation ring (DART's `PROP_000165`) and by an almost maximal Bézout ring or
domain.  No uniseriality is used. -/
theorem isNoetherianRing_of_isLinearlyCompact_quotient [Countable R]
    (h : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) : IsNoetherianRing R :=
  isNoetherianRing_of_isArtinianRing_quotient fun I hI =>
    letI : Countable (R ⧸ I) := Quotient.countable
    isArtinianRing_of_isLinearlyCompact (h I hI)

/-- The same from *pairwise* solvability, i.e. from DART's `PROP_000165`. -/
theorem isNoetherianRing_of_congruenceSolvable_quotient [Countable R]
    (h : ∀ I : Ideal R, I ≠ ⊥ → CongruenceSolvable (R ⧸ I)) : IsNoetherianRing R :=
  isNoetherianRing_of_isArtinianRing_quotient fun I hI =>
    letI : Countable (R ⧸ I) := Quotient.countable
    isArtinianRing_of_congruenceSolvable (h I hI)

/-- A Noetherian Bézout ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isNoetherianRing_of_isBezout [IsNoetherianRing R] [IsBezout R] :
    IsPrincipalIdealRing R :=
  ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩

/-- A ring with totally ordered ideals (DART `P76`, uniserial) is Bézout: a finitely generated
ideal is generated by the largest of finitely many principal ideals. -/
theorem isBezout_of_ideal_total (htot : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  have hsp : (Ideal.span {x, y} : Ideal R) = Ideal.span {x} ⊔ Ideal.span {y} := by
    rw [Ideal.span_insert]
  rcases htot (Ideal.span {x}) (Ideal.span {y}) with hle | hle
  · exact ⟨y, by rw [hsp, sup_eq_right.mpr hle]⟩
  · exact ⟨x, by rw [hsp, sup_eq_left.mpr hle]⟩

end Comm

section Applications

variable {R : Type u} [CommRing R]

/-- **A countable maximal valuation ring is an Artinian principal ideal ring.**

`CongruenceSolvable` + uniseriality is DART's `PROP_000164`. -/
theorem isPrincipalIdealRing_of_countable_of_congruenceSolvable [Countable R]
    (htot : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) (h : CongruenceSolvable R) :
    IsArtinianRing R ∧ IsPrincipalIdealRing R := by
  have : IsArtinianRing R := isArtinianRing_of_congruenceSolvable h
  have : IsBezout R := isBezout_of_ideal_total htot
  exact ⟨inferInstance, isPrincipalIdealRing_of_isNoetherianRing_of_isBezout⟩

/-- **A countable almost maximal valuation ring is a principal ideal ring** — DART `PROP_000165`
plus countability.  This is the local half of Shores–Wiegand's Theorem 6.9. -/
theorem IsAlmostMaximalValuation.isPrincipalIdealRing_of_countable [Countable R]
    (h : IsAlmostMaximalValuation R) : IsPrincipalIdealRing R := by
  have : IsNoetherianRing R := isNoetherianRing_of_congruenceSolvable_quotient h.2
  have : IsBezout R := isBezout_of_ideal_total fun I J => h.1 I J
  exact isPrincipalIdealRing_of_isNoetherianRing_of_isBezout

/-- **A DaRT-shaped rule that DaRT does not have**: *"ring is countable AND ring is linearly
compact `===>` ring is Artinian"*, i.e. `P149 ∧ P170.left → P63.left` (and its mirror, by
`RingProperty.right`).  DaRT records only the converse, `LOG_000519` ("Artinian on the right
`===>` linearly compact on the right"); under countability the implication reverses. -/
theorem p63_left_of_p149_of_p170_left {R : Type u} [Ring R] (h149 : P149 R)
    (h170 : P170.left R) : P63.left R :=
  letI : Countable R := h149
  isArtinianRing_of_isLinearlyCompact h170

end Applications

end DartLean
