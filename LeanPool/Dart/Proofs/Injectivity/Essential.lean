/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Module.Submodule.Essential

/-! # Essential submodules and the CS condition

This file develops the essential-submodule API, once, for the whole formalization; the
`IsEssential` used throughout is bridged to `TauCeti.IsEssential` by `isEssential_iff_tc`.

`IsEssential`/`IsEssentialIn` are stated for an arbitrary module `M`; the DART ring properties
all instantiate them at `M = R`, where `Submodule R R = Ideal R` is the lattice of *left*
ideals. -/

@[expose] public section

namespace DartLean

universe u



section Essential

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `N` is an **essential** submodule of `M`: it meets every nonzero submodule nontrivially. -/
def IsEssential (N : Submodule R M) : Prop :=
  ∀ K : Submodule R M, K ≠ ⊥ → N ⊓ K ≠ ⊥

/-- Our contrapositive form of essentiality is Tau Ceti's `TauCeti.IsEssential`. -/
theorem isEssential_iff_tc {N : Submodule R M} : IsEssential N ↔ TauCeti.IsEssential N := by
  rw [TauCeti.isEssential_iff]
  exact ⟨fun h K hK => by_contra fun hK0 => h K hK0 hK, fun h K hK0 hc => hK0 (h K hc)⟩

alias ⟨IsEssential.to_tc, _root_.TauCeti.IsEssential.to_dartLean⟩ := isEssential_iff_tc

/-- `N` is **essential in** `D`: `N ≤ D`, and `N` meets every nonzero submodule of `D`
nontrivially.

The submodules of `D` correspond exactly to the submodules `K ≤ D` of `M` (via
`K ↦ K.comap D.subtype`, an order isomorphism onto `Submodule R D` matching up `⊓` and `⊥`),
so this can be stated without ever mentioning submodules of a submodule. -/
def IsEssentialIn (N D : Submodule R M) : Prop :=
  N ≤ D ∧ ∀ K : Submodule R M, K ≤ D → K ≠ ⊥ → N ⊓ K ≠ ⊥

theorem IsEssentialIn.le {N D : Submodule R M} (h : IsEssentialIn N D) : N ≤ D := h.1

/-- **Essentiality is transitive**: `A ≤ₑ B ≤ₑ C` gives `A ≤ₑ C`. -/
theorem IsEssentialIn.trans {A B C : Submodule R M} (hAB : IsEssentialIn A B)
    (hBC : IsEssentialIn B C) : IsEssentialIn A C := by
  refine ⟨hAB.le.trans hBC.le, fun K hKC hK0 hcon => ?_⟩
  refine hAB.2 (B ⊓ K) inf_le_left (hBC.2 K hKC hK0) (le_bot_iff.mp ?_)
  exact le_trans (le_inf inf_le_left (inf_le_right.trans inf_le_right)) hcon.le

/-- **Essential extensions of disjoint submodules stay disjoint.**  If `A ≤ₑ E`, `B ≤ₑ F` and
`A ⊓ B = ⊥`, then `E ⊓ F = ⊥`: a nonzero `E ⊓ F` would meet `A`, and that nonzero piece of `F`
would then meet `B`, inside `A ⊓ B`.

This is the step that turns an independent family into an independent family of injective hulls
(`T216`'s step 2). -/
theorem disjoint_of_isEssentialIn {A B E F : Submodule R M} (hA : IsEssentialIn A E)
    (hB : IsEssentialIn B F) (h : Disjoint A B) : Disjoint E F := by
  rw [disjoint_iff]
  by_contra hEF
  have h1 : A ⊓ (E ⊓ F) ≠ ⊥ := hA.2 (E ⊓ F) inf_le_left hEF
  refine hB.2 (A ⊓ (E ⊓ F)) (le_trans inf_le_right inf_le_right) h1 (le_bot_iff.mp ?_)
  exact le_trans (le_inf (inf_le_right.trans inf_le_left) inf_le_left) (disjoint_iff.mp h).le

/-! ### Elementary consequences

These were developed for `DartLean/Slop/ChainConditions/GoldieDimension.lean` and moved here: they
    are general facts
about `IsEssentialIn`, with no uniform-dimension content. -/

/-- The elementwise form of essentiality: a nonzero element of `D` can be pushed into `N` by a
scalar without becoming zero. -/
theorem exists_smul_mem_of_isEssentialIn {N D : Submodule R M} (h : IsEssentialIn N D)
    {x : M} (hxD : x ∈ D) (hx0 : x ≠ 0) : ∃ r : R, r • x ≠ 0 ∧ r • x ∈ N := by
  have hspan : Submodule.span R {x} ≤ D :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxD)
  have hne : Submodule.span R {x} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hx0
  obtain ⟨y, ⟨hyN, hyx⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (h.2 _ hspan hne)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyx
  exact ⟨r, hy0, hyN⟩

/-- Essentiality only gets easier as the smaller module grows inside a fixed ambient one. -/
theorem IsEssentialIn.mono_left {X Y D : Submodule R M} (h : IsEssentialIn X D) (hXY : X ≤ Y)
    (hYD : Y ≤ D) : IsEssentialIn Y D :=
  ⟨hYD, fun K hK hK0 hcon =>
    h.2 K hK hK0 (le_bot_iff.mp (hcon ▸ inf_le_inf_right K hXY))⟩

/-- `⊥` is essential only in `⊥`. -/
theorem eq_bot_of_isEssentialIn_bot {A : Submodule R M} (h : IsEssentialIn ⊥ A) : A = ⊥ := by
  by_contra hA
  exact h.2 A le_rfl hA (by simp)

/-- Restricting an essential submodule: if `E` is essential in `A` and `W ≤ A`, then `W ⊓ E` is
essential in `W`. -/
theorem IsEssentialIn.inf_of_le {E A W : Submodule R M} (h : IsEssentialIn E A) (hW : W ≤ A) :
    IsEssentialIn (W ⊓ E) W := by
  refine ⟨inf_le_left, fun K hKW hK0 hcon => h.2 K (hKW.trans hW) hK0 (le_bot_iff.mp ?_)⟩
  calc E ⊓ K ≤ (W ⊓ E) ⊓ K :=
        le_inf (le_inf (inf_le_right.trans hKW) inf_le_left) inf_le_right
    _ ≤ ⊥ := hcon.le

/-- **Adding a disjoint summand preserves essentiality**: `X ≤ₑ A` gives `X ⊕ B ≤ₑ A ⊕ B`. -/
theorem IsEssentialIn.sup_right {X A B : Submodule R M} (h : IsEssentialIn X A)
    (hAB : Disjoint A B) : IsEssentialIn (X ⊔ B) (A ⊔ B) := by
  refine ⟨sup_le_sup_right h.le B, fun K hK hK0 hcon => ?_⟩
  obtain ⟨z, hzK, hz0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hK hzK)
  rcases eq_or_ne a 0 with rfl | ha0
  · -- `z = b` already lies in `B ≤ X ⊔ B`.
    have hmem : (0 : M) + b ∈ (X ⊔ B) ⊓ K :=
      ⟨by rw [zero_add]; exact Submodule.mem_sup_right hb, hzK⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hz0 hmem
  · obtain ⟨r, hr0, hrX⟩ := exists_smul_mem_of_isEssentialIn h ha ha0
    have hmem : r • (a + b) ∈ (X ⊔ B) ⊓ K := by
      refine ⟨?_, Submodule.smul_mem _ _ hzK⟩
      rw [smul_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hrX) (Submodule.mem_sup_right
        (Submodule.smul_mem _ _ hb))
    rw [hcon, Submodule.mem_bot, smul_add] at hmem
    -- `r • a = - r • b ∈ A ⊓ B = ⊥`, contradicting `r • a ≠ 0`.
    refine hr0 ?_
    have : r • a ∈ A ⊓ B := by
      refine ⟨Submodule.smul_mem _ _ ha, ?_⟩
      have : r • a = -(r • b) := by
        rw [eq_neg_iff_add_eq_zero]; exact hmem
      rw [this]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hb)
    simpa using hAB.le_bot this

/-- **Direct sums of essential submodules are essential.** -/
theorem IsEssentialIn.sup_disjoint {X A Y B : Submodule R M} (hX : IsEssentialIn X A)
    (hY : IsEssentialIn Y B) (hAB : Disjoint A B) : IsEssentialIn (X ⊔ Y) (A ⊔ B) := by
  have h1 : IsEssentialIn (X ⊔ B) (A ⊔ B) := hX.sup_right hAB
  have h2 : IsEssentialIn (Y ⊔ X) (B ⊔ X) :=
    hY.sup_right (hAB.symm.mono_right (hX.le))
  have h2' : IsEssentialIn (X ⊔ Y) (X ⊔ B) := by
    rw [sup_comm X B]
    exact ⟨by rw [sup_comm X Y]; exact h2.le, fun K hK hK0 hcon => by
      refine h2.2 K hK hK0 (le_bot_iff.mp ?_)
      rw [sup_comm Y X]
      exact hcon.le⟩
  exact h2'.trans h1

/-- **The projection along a complement is injective on submodules missing it.**  If `K` lies in
`U ⊕ A` and meets `A` trivially, its image `(K ⊔ A) ⊓ U` under the projection onto `U` along `A`
is nonzero whenever `K` is. -/
theorem proj_ne_bot {U A K : Submodule R M} (hKE : K ≤ U ⊔ A)
    (hKA : Disjoint K A) (hK0 : K ≠ ⊥) : (K ⊔ A) ⊓ U ≠ ⊥ := by
  obtain ⟨k, hk, hk0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨u, hu, a, ha, hkua⟩ := Submodule.mem_sup.mp (hKE hk)
  refine (Submodule.ne_bot_iff _).mpr ⟨u, ⟨?_, hu⟩, ?_⟩
  · have hue : u = k - a := by rw [← hkua]; abel
    rw [hue]
    exact sub_mem (Submodule.mem_sup_left hk) (Submodule.mem_sup_right ha)
  · intro hu0
    refine hk0 ?_
    have hka : k ∈ K ⊓ A := ⟨hk, by rw [← hkua, hu0, zero_add]; exact ha⟩
    simpa using hKA.le_bot hka

/-- Being essential is being essential in the whole module. -/
theorem isEssentialIn_top_iff {N : Submodule R M} : IsEssentialIn N ⊤ ↔ IsEssential N :=
  ⟨fun h K hK => h.2 K le_top hK, fun h => ⟨le_top, fun K _ hK => h K hK⟩⟩

/-- The whole module is essential in itself. -/
theorem isEssential_top : IsEssential (⊤ : Submodule R M) :=
  TauCeti.isEssential_top.to_dartLean

/-- Essentiality is upward closed. -/
theorem IsEssential.mono {N N' : Submodule R M} (hNN' : N ≤ N') (hN : IsEssential N) :
    IsEssential N' :=
  (hN.to_tc.mono hNN').to_dartLean

/-- Essentiality only depends on the submodule *lattice*: it transports along any order
isomorphism of submodule lattices, in particular along the one induced by a ring isomorphism
(`RingEquiv.idealComapOrderIso`) or a linear equivalence (`Submodule.orderIsoMapComap`). -/
theorem IsEssential.orderIso {R' : Type*} [Ring R'] {M' : Type*} [AddCommGroup M'] [Module R' M']
    {N : Submodule R M} (h : IsEssential N) (e : Submodule R M ≃o Submodule R' M') :
    IsEssential (e N) := by
  intro K hK hc
  refine h (e.symm K) (fun hcon => hK ?_) (e.injective ?_)
  · simpa using congrArg e hcon
  · rw [e.map_inf, e.apply_symm_apply, hc, map_bot]

/-- A finite (binary) intersection of essential submodules is essential. -/
theorem essential_inf {N₁ N₂ : Submodule R M}
    (h₁ : IsEssential N₁) (h₂ : IsEssential N₂) : IsEssential (N₁ ⊓ N₂) :=
  (h₁.to_tc.inf h₂.to_tc).to_dartLean

/-- The preimage of an essential submodule along a linear map is essential. -/
theorem essential_comap {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') {E : Submodule R M'} (hE : IsEssential E) :
    IsEssential (E.comap f) :=
  (hE.to_tc.comap f).to_dartLean

/-- If `B` is essential in `A` and the linear map `f` lands inside `A`, then `f⁻¹(B)` is
essential.  (Lam, *Lectures on Modules and Rings*, Exercise (3.7).) -/
theorem isEssential_comap_of_isEssentialIn {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) {B A : Submodule R N}
    (hBA : IsEssentialIn B A) (hf : ∀ x : M, f x ∈ A) : IsEssential (B.comap f) := by
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
  by_cases hfx : f x = 0
  · have hmem : x ∈ B.comap f ⊓ K := ⟨by simp [hfx], hxK⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hx0 hmem
  · obtain ⟨r, hr0, hrB⟩ := exists_smul_mem_of_isEssentialIn hBA (hf x) hfx
    have hmem : r • x ∈ B.comap f ⊓ K := ⟨by simpa using hrB, K.smul_mem r hxK⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hr0 (by rw [← map_smul, hmem, map_zero])

/-- **Zorn**: above any submodule `a` disjoint from `b` sits one that is *maximal* among the
submodules disjoint from `b`.  (Taking `a = ⊥` says complements exist; the general case is what
the essential-closure and dual-ring arguments need.) -/
theorem exists_maximal_disjoint_of_le {a b : Submodule R M} (hab : Disjoint b a) :
    ∃ c : Submodule R M, a ≤ c ∧ Maximal (fun c' : Submodule R M => Disjoint b c') c := by
  obtain ⟨c, hac, hmax⟩ :
      ∃ c, a ≤ c ∧ Maximal (· ∈ {c' : Submodule R M | Disjoint b c'}) c := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) a hab
    refine ⟨sSup ch, ?_, fun z hz => le_sSup hz⟩
    rw [Set.mem_ofPred_eq, disjoint_iff_inf_le]
    rintro x ⟨hxb, hxS⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hchsub hJc).le_bot ⟨hxb, hxJ⟩
  exact ⟨c, hac, hmax⟩

/-- The `a = ⊥` case of `exists_maximal_disjoint_of_le`: every submodule has a maximal disjoint
partner.  Stated separately because that is how almost every call site uses it. -/
theorem exists_maximal_disjoint (b : Submodule R M) :
    ∃ c : Submodule R M, Maximal (fun c' : Submodule R M => Disjoint b c') c :=
  let ⟨c, _, hc⟩ := exists_maximal_disjoint_of_le (a := ⊥) (b := b) (by simp)
  ⟨c, hc⟩

/-- **Maximal disjoint submodules are complements**: if `C` is maximal among the submodules
disjoint from `L`, then `L ⊔ C` is essential in `M`. -/
theorem isEssential_sup_of_maximal_disjoint {L C : Submodule R M}
    (hmax : Maximal (fun C' : Submodule R M => Disjoint L C') C) : IsEssential (L ⊔ C) := by
  intro K hK hcon
  -- `K` is not contained in `C`: otherwise `K = (L ⊔ C) ⊓ K = ⊥`.
  have hKC : ¬ K ≤ C := by
    intro hle
    refine hK (le_bot_iff.mp ?_)
    calc K ≤ (L ⊔ C) ⊓ K := le_inf (hle.trans le_sup_right) le_rfl
      _ = ⊥ := hcon
  -- but then `C ⊔ K` is still disjoint from `L`, contradicting maximality of `C`.
  have hdisj : Disjoint L (C ⊔ K) := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxL, hxCK⟩
    obtain ⟨cc, hcc, k, hk, rfl⟩ := Submodule.mem_sup.mp hxCK
    have hkmem : k ∈ (L ⊔ C) ⊓ K := by
      refine ⟨?_, hk⟩
      have : k = (cc + k) - cc := by abel
      rw [this]
      exact sub_mem (Submodule.mem_sup_left hxL) (Submodule.mem_sup_right hcc)
    have hk0 : k = 0 := by simpa [hcon] using hkmem
    subst hk0
    simpa using hmax.1.le_bot ⟨by simpa using hxL, hcc⟩
  exact hKC (le_sup_right.trans (hmax.2 hdisj le_sup_left))

/-- Zorn: every submodule `L` admits a *complement* `C` (a submodule disjoint from `L` and
maximal such), and then `L ⊔ C` is essential. -/
theorem exists_disjoint_sup_essential (L : Submodule R M) :
    ∃ C : Submodule R M, Disjoint L C ∧ IsEssential (L ⊔ C) := by
  obtain ⟨C, -, hmax⟩ := exists_maximal_disjoint_of_le (a := (⊥ : Submodule R M)) (b := L) (by simp)
  exact ⟨C, hmax.1, isEssential_sup_of_maximal_disjoint hmax⟩


/-! ### Essentially finitely generated submodules, and building independent families -/

section IndepBuilder

/-- **Greedy builder for `iSupIndep` on an `ℕ`-indexed family.**  In a compactly generated
complete lattice, a family `f : ℕ → α` is independent as soon as each `f n` is disjoint from the
*finite* join of its predecessors.

This is the shape one always has when constructing an infinite independent family by recursion
(as in step (7.59) of `T274`), and it combines two facts: `Finset.SupIndep.insert`
appends one member to a finite independent family (this is where modularity is used) and
`iSupIndep_iff_supIndep` says independence is a finitary condition in a compactly generated
lattice.  `Submodule R M` is both modular and compactly generated,
so this applies to every submodule lattice. -/
theorem iSupIndep_nat_of_disjoint_sup_range {α : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] (f : ℕ → α)
    (h : ∀ n, Disjoint (f n) ((Finset.range n).sup f)) : iSupIndep f := by
  classical
  have hrange : ∀ n, (Finset.range n).SupIndep f := by
    intro n
    induction n with
    | zero => simp [Finset.supIndep_empty f]
    | succ n ih => rw [Finset.range_add_one]; exact ih.insert (h n)
  rw [iSupIndep_iff_supIndep]
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact Finset.supIndep_empty f
  · exact (hrange (s.max' hs + 1)).subset fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))

end IndepBuilder

section EssentiallyFG

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **LMR (7.59), the direction `T274` needs.**  If `M` has finite uniform dimension — spelled out
as in `P85`: there is no `ℕ`-indexed independent family of nonzero submodules — then every
submodule `I` of `M` is *essentially finitely generated*, i.e. contains a finitely generated
submodule essential in it.

Lam goes through uniform submodules; the direct contrapositive recursion used here is shorter.
If `I` had no f.g. essential submodule, then starting from `A₀ = ⊥` and given a f.g. `Aₙ ≤ I`,
`Aₙ` is not essential in `I`, so some nonzero `K ≤ I` meets it trivially; pick `0 ≠ uₙ ∈ K` and
set `Aₙ₊₁ = Aₙ ⊔ R·uₙ`.  The family `n ↦ R·uₙ` is nonzero and independent by
`iSupIndep_nat_of_disjoint_sup_range`. -/
theorem exists_fg_isEssentialIn
    (hdim : ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f) (I : Submodule R M) :
    ∃ N : Submodule R M, N.FG ∧ IsEssentialIn N I := by
  classical
  by_contra hcon
  push Not at hcon
  -- The greedy step, made total so that `choose` produces a function of `N` alone.
  have key : ∀ N : Submodule R M, ∃ y : M,
      N.FG → N ≤ I → y ≠ 0 ∧ y ∈ I ∧ Disjoint N (Submodule.span R {y}) := by
    intro N
    by_cases hN : N.FG ∧ N ≤ I
    · have hne : ¬ IsEssentialIn N I := hcon N hN.1
      rw [IsEssentialIn, not_and_or] at hne
      rcases hne with hne | hne
      · exact absurd hN.2 hne
      · push Not at hne
        obtain ⟨K, hKI, hK0, hNK⟩ := hne
        obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).mp hK0
        refine ⟨y, fun _ _ => ⟨hy0, hKI hyK, ?_⟩⟩
        rw [disjoint_iff, ← le_bot_iff, ← hNK]
        exact inf_le_inf_left N (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyK))
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hN⟩
  choose y hy using key
  let A : ℕ → Submodule R M :=
    fun n => Nat.rec (⊥ : Submodule R M) (fun _ N => N ⊔ Submodule.span R {y N}) n
  have hA0 : A 0 = ⊥ := rfl
  have hAs : ∀ n, A (n + 1) = A n ⊔ Submodule.span R {y (A n)} := fun _ => rfl
  have hAgood : ∀ n, (A n).FG ∧ A n ≤ I := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hA0]; exact Submodule.fg_bot, by rw [hA0]; exact bot_le⟩
    | succ n ih =>
        have h := hy (A n) ih.1 ih.2
        rw [hAs]
        exact ⟨ih.1.sup (Submodule.fg_span_singleton _),
          sup_le ih.2 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h.2.1))⟩
  have hstep : ∀ n, y (A n) ≠ 0 ∧ y (A n) ∈ I ∧ Disjoint (A n) (Submodule.span R {y (A n)}) :=
    fun n => hy (A n) (hAgood n).1 (hAgood n).2
  have hsup : ∀ n, (Finset.range n).sup (fun k => Submodule.span R {y (A k)}) = A n := by
    intro n
    induction n with
    | zero => simp [hA0]
    | succ n ih => rw [Finset.range_add_one, Finset.sup_insert, ih, hAs, sup_comm]
  refine hdim ⟨fun n => Submodule.span R {y (A n)}, fun n => ?_, ?_⟩
  · simpa [Submodule.span_singleton_eq_bot] using (hstep n).1
  · refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
    rw [hsup n]
    exact ((hstep n).2.2).symm

/-- Essentiality *inside* `I` is essentiality in the module `↥I`: transporting along the order
embedding `K ↦ K.map I.subtype` of `Submodule R ↥I` into `Submodule R M`. -/
theorem IsEssentialIn.isEssential_comap_subtype {N I : Submodule R M} (h : IsEssentialIn N I) :
    IsEssential (N.comap I.subtype) := by
  intro K hK hcon
  obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).mp hK
  have hmap0 : K.map I.subtype ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨(k : M), Submodule.mem_map_of_mem hkK, fun hc => hk0 (Subtype.ext hc)⟩
  obtain ⟨z, ⟨hzN, hzmap⟩, hz0⟩ :=
    (Submodule.ne_bot_iff _).mp (h.2 _ (Submodule.map_subtype_le I K) hmap0)
  obtain ⟨w, hwK, rfl⟩ := hzmap
  have hw : w ∈ N.comap I.subtype ⊓ K := ⟨hzN, hwK⟩
  rw [hcon, Submodule.mem_bot] at hw
  exact hz0 (by rw [hw]; rfl)

end EssentiallyFG

end Essential

/-- DART `PROP_000110`'s **CS** (a.k.a. *extending*) condition: every left ideal of `R` is
essential in a direct summand of `R`.

(Equivalently, and more usually stated: every *closed* left ideal is a direct summand; the two
phrasings are the standard equivalent definitions of a CS module.)

Shared by `P92` ("continuous"), `P109` ("quasi-continuous") and `P110` ("CS") — all three have
this as a conjunct — and by the `LOG_*` theorems relating them. -/
def IsCSRing (R : Type*) [Ring R] : Prop :=
  ∀ N : Ideal R, ∃ D : Ideal R, (∃ D' : Ideal R, IsCompl D D') ∧ IsEssentialIn N D

/-- Elementwise criterion for essentiality: every nonzero element can be pushed into `N` by a
scalar without dying. -/
theorem isEssential_of_forall_exists_smul {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] {N : Submodule R M}
    (h : ∀ x : M, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ N) : IsEssential N :=
  (TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx =>
    (h x hx).imp fun _ hr => ⟨hr.2, hr.1⟩).to_dartLean

/-- **Elementwise criterion for a left ideal to be essential**: `I ≤ₑ _R R` as soon as every
nonzero `x` has a nonzero left multiple inside `I` (`isEssential_of_forall_exists_smul` for
    `R_R`). -/
theorem isEssential_of_forall_exists_mul {R : Type*} [Ring R] {I : Ideal R}
    (h : ∀ x : R, x ≠ 0 → ∃ r : R, r * x ≠ 0 ∧ r * x ∈ I) : IsEssential I :=
  isEssential_of_forall_exists_smul h

end DartLean
