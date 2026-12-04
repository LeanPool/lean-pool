/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Closed submodules, essential closures, and finite uniform dimension

Mathlib has **no Goldie / uniform-dimension theory at all**: no `uniformDimension`, no
essential-closure operator, no closed-submodule predicate, no Goldie's theorem.  This file
supplies the missing lattice-theoretic core, on top of `DartLean/Slop/Injectivity/Essential.lean`'s
`IsEssential`/`IsEssentialIn`.

**Definitional choices.**

* `IsClosedSubmodule N` ("`N` is closed", a.k.a. a *complement* submodule) is stated as *`N` has
  no proper essential extension inside `M`*: `∀ D, IsEssentialIn N D → D = N`.  This is the
  formulation that is directly usable — the two standard alternatives ("`N` is a maximal
  complement of some submodule", "`N` is maximal among submodules meeting some `L` trivially")
  are recovered as `isClosedSubmodule_of_maximal_disjoint` and used only to *produce* closed
  submodules.
* **Finite uniform dimension** is `HasFiniteUniformDimension R M`, the negative statement
  `¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f` that `P85` uses (the two are
  definitionally equal at `M = R`).  The results in *this* file need nothing more: the only
  consequence used here is **ACC on closed submodules**
  (`not_strictMono_of_isClosedSubmodule`), proved directly by extracting an independent family
  from a strictly increasing chain of closed submodules.  The numeric `udim`, its
  well-definedness (Steinitz exchange) and its additivity over direct sums are in
  `DartLean/Slop/ChainConditions/GoldieDimension.lean`, which imports this file.

Main results:

* `IsClosedSubmodule.exists_disjoint_of_lt` — a closed submodule is not essential in anything
  strictly bigger, so a strict extension contains a nonzero submodule meeting it trivially.
* `isClosedSubmodule_of_maximal_disjoint` / `isClosedSubmodule_iff_exists_maximal_disjoint` —
  closed submodules are exactly the maximal complements.
* `exists_isEssentialIn_isClosedSubmodule` — **essential closure**: every submodule is essential
  in a closed one.
* `not_strictMono_of_isClosedSubmodule` / `wellFoundedGT_isClosedSubmodule` — finite uniform
  dimension ⟹ ACC on closed submodules.
* `isClosedSubmodule_leftAnnihilator` — in a **left nonsingular** ring every left annihilator
  `l(X)` is a closed left ideal (Lam, *Lectures on Modules and Rings*, (7.6)).
* `wellFoundedGT_leftAnnihilator_of_isLeftNonsingular` — the Goldie step `T253` needs: finite
  left uniform dimension + left nonsingular ⟹ ACC on left annihilators.
-/

@[expose] public section

namespace DartLean

universe u



/-! ### A well-foundedness criterion -/

/-- `WellFoundedGT` from the absence of a strictly increasing `ℕ`-chain.  (Mathlib has the
forward implication, `not_strictMono_of_wellFoundedGT`, but not this converse.) -/
theorem wellFoundedGT_of_forall_not_strictMono {α : Type*} [Preorder α]
    (h : ∀ f : ℕ → α, ¬ StrictMono f) : WellFoundedGT α := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  exact ⟨fun e => h (fun n => e n) fun _ _ hab => e.map_rel_iff.mpr hab⟩

section Closed

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **`M` has finite uniform (Goldie) dimension**: there is no infinite independent family of
nonzero submodules of `M`.

This is exactly the predicate `P85` (`DartLean/Slop/RingProperties/P85/Def.lean`) uses at
`M = R`, spelled out for a general module — `HasFiniteUniformDimension R R` and `P85.left R` are
definitionally equal, so either can be supplied where the other is expected.

The numeric uniform dimension `udim R M` and the equivalence with "`M` has an essential direct
sum of finitely many uniform submodules" live in
  `DartLean/Slop/ChainConditions/GoldieDimension.lean`, which is
built on top of this file. -/
def HasFiniteUniformDimension (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] :
    Prop :=
  ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f

/-- **A uniform module has finite uniform dimension.**  If any two nonzero submodules of `M`
meet, there is no infinite independent family of nonzero submodules — already the first two
members of such a family would be disjoint. -/
theorem hasFiniteUniformDimension_of_inf_ne_bot
    (h : ∀ N₁ N₂ : Submodule R M, N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥) :
    HasFiniteUniformDimension R M := by
  rintro ⟨f, hne, hind⟩
  refine h (f 0) (f 1) (hne 0) (hne 1) (disjoint_iff.mp ((hind 0).mono_right ?_))
  exact le_iSup₂ (f := fun (j : ℕ) (_ : j ≠ 0) => f j) 1 one_ne_zero

/-- **In a uniform module every nonzero submodule is essential.** -/
theorem isEssential_of_inf_ne_bot
    (h : ∀ N₁ N₂ : Submodule R M, N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥) {N : Submodule R M}
    (hN : N ≠ ⊥) : IsEssential N :=
  fun K hK => h N K hN hK

/-- `N` is a **closed** (a.k.a. *complement*) submodule of `M`: it has no proper essential
extension inside `M`. -/
def IsClosedSubmodule (N : Submodule R M) : Prop :=
  ∀ D : Submodule R M, IsEssentialIn N D → D = N

theorem isClosedSubmodule_top : IsClosedSubmodule (⊤ : Submodule R M) :=
  fun _ hD => top_le_iff.mp hD.le

/-- Every submodule is essential in itself. -/
theorem isEssentialIn_self (N : Submodule R M) : IsEssentialIn N N :=
  ⟨le_rfl, fun _K hKN hK0 hc => hK0 (le_bot_iff.mp (hc ▸ le_inf hKN le_rfl))⟩

/-- A closed submodule is essential in nothing strictly larger: any strict extension `D > N`
contains a **nonzero** submodule meeting `N` trivially.  This is the only property of closedness
the chain arguments use. -/
theorem IsClosedSubmodule.exists_disjoint_of_lt {N D : Submodule R M}
    (hN : IsClosedSubmodule N) (hlt : N < D) :
    ∃ C : Submodule R M, C ≤ D ∧ C ≠ ⊥ ∧ Disjoint N C := by
  by_contra hcon
  push Not at hcon
  exact hlt.ne' (hN D ⟨hlt.le, fun K hKD hK0 hinf => hcon K hKD hK0 (disjoint_iff.mpr hinf)⟩)

/-- **Maximal complements are closed.**  If `C` is maximal among the submodules disjoint from
`L`, then `C` is closed: an essential extension `D > C` would meet `L` nontrivially (else `D`
would beat `C`), and `C` essential in `D` would then force `C ⊓ L ≠ ⊥`. -/
theorem isClosedSubmodule_of_maximal_disjoint {L C : Submodule R M}
    (h : Maximal (fun C' => Disjoint L C') C) : IsClosedSubmodule C := by
  intro D hD
  by_contra hne
  have hlt : C < D := lt_of_le_of_ne hD.le (Ne.symm hne)
  -- `D` is not disjoint from `L`, by maximality of `C`.
  have hDL : D ⊓ L ≠ ⊥ := by
    intro hc
    exact hlt.ne' (le_antisymm (h.2 (disjoint_iff.mpr (by rw [inf_comm]; exact hc)) hlt.le) hlt.le)
  -- but then `C` essential in `D` gives a nonzero element of `C ⊓ L`.
  refine hD.2 (D ⊓ L) inf_le_left hDL (le_bot_iff.mp ?_)
  refine le_trans (le_inf (inf_le_right.trans inf_le_right) inf_le_left) ?_
  exact (disjoint_iff.mp h.1).le

/-- If `N ⊔ C` is essential in `M`, then `N` is essential in **any** `D ≥ N` disjoint from `C`:
an element `n + c` of `K ⊓ (N ⊔ C)` has `c = (n + c) - n ∈ D ⊓ C = ⊥`, so it already lies in `N`.

This is the workhorse behind both "every submodule has an essential closure" and "closed
submodules are exactly the complements". -/
theorem isEssentialIn_of_disjoint_of_isEssential_sup {N C D : Submodule R M}
    (hess : IsEssential (N ⊔ C)) (hND : N ≤ D) (hCD : Disjoint C D) : IsEssentialIn N D := by
  refine ⟨hND, fun K hKD hK0 hcon => ?_⟩
  obtain ⟨k, ⟨hkNC, hkK⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp (hess K hK0)
  obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.mp hkNC
  have hcD : c ∈ D := by
    have hsub : c = (n + c) - n := by abel
    rw [hsub]
    exact sub_mem (hKD hkK) (hND hn)
  have hc0 : c = 0 := by simpa using hCD.le_bot ⟨hc, hcD⟩
  subst hc0
  have hmem : n + 0 ∈ N ⊓ K := ⟨by simpa using hn, hkK⟩
  rw [hcon, Submodule.mem_bot] at hmem
  exact hk0 hmem

/-- **Closed submodules are exactly the complements** (converse of
`isClosedSubmodule_of_maximal_disjoint`): a closed `N` is maximal among the submodules disjoint
from any complement `C` of `N`. -/
theorem IsClosedSubmodule.exists_maximal_disjoint {N : Submodule R M} (hN : IsClosedSubmodule N) :
    ∃ L : Submodule R M, Maximal (fun N' => Disjoint L N') N := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential N
  exact ⟨C, hdisj.symm, fun D hCD hND =>
    (hN D (isEssentialIn_of_disjoint_of_isEssential_sup hess hND hCD)).le⟩

theorem isClosedSubmodule_iff_exists_maximal_disjoint {N : Submodule R M} :
    IsClosedSubmodule N ↔ ∃ L : Submodule R M, Maximal (fun N' => Disjoint L N') N :=
  ⟨fun h => h.exists_maximal_disjoint, fun ⟨_, h⟩ => isClosedSubmodule_of_maximal_disjoint h⟩

/-- **Every submodule has an essential closure.**  `N` is essential in some closed `D`.

Construction: pick a complement `C` of `N` (`exists_disjoint_sup_essential`), then a *maximal*
submodule `D ⊇ N` disjoint from `C` (Zorn).  Maximality makes `D` closed, and `N ≤ D` with
`D ⊓ C = ⊥` already makes `N` essential in `D` (using that `N ⊔ C` is essential in `M`). -/
theorem exists_isEssentialIn_isClosedSubmodule (N : Submodule R M) :
    ∃ D : Submodule R M, IsEssentialIn N D ∧ IsClosedSubmodule D := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential N
  -- Zorn: a maximal submodule containing `N` and disjoint from `C`.
  obtain ⟨D, hND, hmax⟩ :
      ∃ D, N ≤ D ∧ Maximal (· ∈ {D' : Submodule R M | Disjoint C D'}) D := by
    refine zorn_le_nonempty₀ _ (fun c hcsub hchain y hy => ?_) N hdisj.symm
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    rw [Set.mem_ofPred_eq, disjoint_iff_inf_le]
    rintro x ⟨hxC, hxS⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hcsub hJc).le_bot ⟨hxC, hxJ⟩
  exact ⟨D, isEssentialIn_of_disjoint_of_isEssential_sup hess hND hmax.1,
    isClosedSubmodule_of_maximal_disjoint hmax⟩

/-- **Finite uniform dimension ⟹ ACC on closed submodules.**  There is no strictly increasing
`ℕ`-chain of *closed* submodules of a module with no infinite independent family of nonzero
submodules.

This is the usable content of "the uniform dimension is strictly monotone on closed submodules",
with no numeric dimension in sight: from `A n < A (n+1)` and closedness of `A n`, pick a nonzero
`Cₙ ≤ A (n+1)` with `Cₙ ⊓ A n = ⊥`; since `C₀ ⊔ ⋯ ⊔ Cₙ₋₁ ≤ A n`, the family `C` is independent by
`iSupIndep_nat_of_disjoint_sup_range`. -/
theorem not_strictMono_of_isClosedSubmodule (hdim : HasFiniteUniformDimension R M)
    {A : ℕ → Submodule R M} (hclosed : ∀ n, IsClosedSubmodule (A n)) (hA : StrictMono A) :
    False := by
  classical
  choose C hCle hC0 hCdisj using fun n =>
    (hclosed n).exists_disjoint_of_lt (hA (Nat.lt_succ_self n))
  have hsup : ∀ n, (Finset.range n).sup C ≤ A n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert]
        exact sup_le (hCle n) (ih.trans (hA.monotone (Nat.le_succ n)))
  exact hdim ⟨C, hC0, iSupIndep_nat_of_disjoint_sup_range C fun n =>
    ((hCdisj n).symm.mono_right (hsup n))⟩

/-- The same, packaged as a chain condition on the poset of closed submodules: a module of finite
uniform dimension has **ACC on closed submodules**.  (This is what "the uniform dimension is a
strictly monotone `ℕ`-valued invariant of closed submodules" is *for*; see the file header for why
no numeric dimension is introduced.) -/
theorem wellFoundedGT_isClosedSubmodule (hdim : HasFiniteUniformDimension R M) :
    WellFoundedGT {N : Submodule R M // IsClosedSubmodule N} :=
  wellFoundedGT_of_forall_not_strictMono fun f hf =>
    not_strictMono_of_isClosedSubmodule hdim (fun n => (f n).property) fun _ _ hab => hf hab

end Closed

/-! ### Left annihilators in a left nonsingular ring -/

section LeftAnnihilator

variable {R : Type u} [Ring R]

/-- **In a left nonsingular ring every left annihilator is a closed left ideal.**
(Lam, *Lectures on Modules and Rings*, (7.6)(2).)

If `l(X)` is essential in `D` and `a ∈ D`, then `T = {r | r * a ∈ l(X)}` is an essential left
ideal — it is the preimage of `l(X) ∩ D` under the linear map `r ↦ r • a : R → D`, and
essentiality inside `D` is essentiality in the module `↥D`
    (`IsEssentialIn.isEssential_comap_subtype`).
For each `x ∈ X` we have `T ≤ l(a * x)`, so `l(a * x)` is essential and nonsingularity gives
`a * x = 0`; that is, `a ∈ l(X)`. -/
theorem isClosedSubmodule_leftAnnihilator (hns : IsLeftNonsingular R) (X : Set R) :
    IsClosedSubmodule (leftAnnihilator X) := by
  intro D hD
  refine le_antisymm (fun a ha => ?_) hD.le
  have hess0 : IsEssential (Submodule.comap D.subtype (leftAnnihilator X)) :=
    hD.isEssential_comap_subtype
  have hT := essential_comap (LinearMap.toSpanSingleton (R := R) (M := ↥D) ⟨a, ha⟩) hess0
  intro x hx
  refine hns (a * x) (IsEssential.mono (fun r hr => ?_) hT)
  have hr' : r * a ∈ leftAnnihilator X := by
    simpa [LinearMap.toSpanSingleton_apply, Submodule.mem_comap] using hr
  simp only [mem_leftAnnihilator_singleton, ← mul_assoc]
  exact hr' x hx

/-- **The Goldie step behind `T253`'s `→` direction.**  A **left nonsingular** ring of **finite
left uniform dimension** has **ACC on left annihilators**.

Left annihilators are closed left ideals (`isClosedSubmodule_leftAnnihilator`), and closed
submodules satisfy ACC under finite uniform dimension (`not_strictMono_of_isClosedSubmodule`).
Note that semiprimeness is *not* used. -/
theorem wellFoundedGT_leftAnnihilator_of_isLeftNonsingular
    (hdim : HasFiniteUniformDimension R R) (hns : IsLeftNonsingular R) :
    WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} := by
  refine wellFoundedGT_of_forall_not_strictMono fun f hf => ?_
  refine not_strictMono_of_isClosedSubmodule hdim (A := fun n => (f n : Ideal R)) (fun n => ?_)
    (fun a b hab => hf hab)
  obtain ⟨X, hX⟩ := (f n).property
  rw [hX]
  exact isClosedSubmodule_leftAnnihilator hns X

end LeftAnnihilator

end DartLean
