/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.UniformDimension

/-! # Uniform (Goldie) dimension

Mathlib has **no uniform/Goldie dimension theory** (no `uniformDimension`, no uniform
submodules, no essential submodules — the last of these is supplied by
`DartLean/Slop/Injectivity/Essential.lean`).
    `DartLean/Slop/ChainConditions/UniformDimension.lean` carries the
closed-submodule half of the theory; this file supplies the *numeric* half:

* `IsUniformSubmodule A` — `A ≠ ⊥` and any two nonzero submodules of `A` meet.  (This is
  `IsUniformModule R ↥A` of `DartLean/Slop/Injectivity/InjectiveHull.lean` spelled inside the
    lattice
  `Submodule R M`; see `isUniformSubmodule_iff`.  It is stated here rather than reused because
  `InjectiveHull.lean` imports `UniformDimension.lean`, not the other way round.)
* `HasIndepChain n A` — `A` contains `n` independent nonzero submodules, defined by recursion
  (`A ⊇ V ⊕ W` with `V ≠ ⊥` and `W` containing `n - 1` of them) rather than as a `Fin
    n`-indexed
  `iSupIndep` family.  The recursive form is what makes every proof below a plain induction on
  `n`; `hasIndepChain_of_iSupIndep` is the bridge from the `iSupIndep` spelling used by
    `P85`.
* `IsUniformSum n E` — `E` is an internal direct sum of `n` uniform submodules, again
    defined by
  recursion (`E = U ⊕ A` with `U` uniform).
* `udimIn A` / `udim R M` — the uniform dimension in `ℕ∞`, the supremum of the `n` with
  `HasIndepChain n A`; `udim R M = ⊤` exactly when `M` lacks finite uniform dimension
  (`udim_eq_top_iff`).

## The main results

* `IsUniformSum.hasIndepChain_le` — **the well-definedness theorem**: if `E` is a direct
    sum of
  `n` uniform submodules and `E` is essential in `A`, then `A` contains no more than `n`
  independent nonzero submodules.  This is the Steinitz-exchange core (Lam, *Lectures on
    Modules
  and Rings*, (6.4)–(6.12); Goodearl–Warfield, *An Introduction to Noncommutative Noetherian
  Rings*, Ch. 5), and everything numeric rests on it.  Its two ingredients are
  `IsUniformSum.exists_isUniformSubmodule` (every nonzero submodule of a finite sum of
    uniforms
  contains a uniform submodule) and `IsUniformSum.exists_exchange` (the exchange step: a
    uniform
  `V ≤ E` can replace one of the `n` summands).
* `exists_isUniformSum_isEssentialIn` — a module of finite uniform dimension has an essential
  direct sum of finitely many uniform submodules.
* `udimIn_eq_of_isUniformSum` — hence `udim` is well defined, and computed by *any* essential
  uniform decomposition.
* `udim_prod` / `hasFiniteUniformDimension_prod` — **additivity over finite direct sums**,
  `udim (M × N) = udim M + udim N`, and its `Fin n → M` iterate `udim_pi_fin` /
  `hasFiniteUniformDimension_pi_fin`.  This is what `T113` needs (`u.dim (Rⁿ) = n ·
    u.dim R < ∞`)
  and what `T216` produces.
* `hasFiniteUniformDimension_iff_wellFoundedGT_isClosedSubmodule` — **finite uniform
    dimension ↔
  ACC on closed submodules**, completing the half proved in
    `DartLean/Slop/ChainConditions/UniformDimension.lean`.
* `udimIn_mono`, `udimIn_eq_of_isEssentialIn`, `udimIn_eq_zero_iff`, `udimIn_eq_one_iff`
  (`udim = 1 ↔ uniform`), and transport along injective linear maps / linear equivalences
  (`IsUniformSum.map`, `HasIndepChain.map`, `IsEssentialIn.map`, `udim_congr`,
  `hasFiniteUniformDimension_congr`).

Everything here is stated **relative to a submodule** (`udimIn A`, `IsEssentialIn E A`,
`HasIndepChain n A`, …) and lives entirely inside the lattice `Submodule R M`; no quotients or
subtype modules are ever formed, which is what keeps the exchange argument short.
-/

@[expose] public section

namespace DartLean

universe u



section Defs

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `A` is a **uniform** submodule of `M`: it is nonzero and any two nonzero submodules of `A`
meet nontrivially — equivalently (`isUniformSubmodule_iff_isEssentialIn`) every nonzero
    submodule
of `A` is essential in `A`.

This is `IsUniformModule R ↥A` (`DartLean/Slop/Injectivity/InjectiveHull.lean`)
    transcribed into
    the lattice
`Submodule R M`; `InjectiveHull.lean` imports this file's dependencies, so the module-level
predicate is not available here. -/
def IsUniformSubmodule (A : Submodule R M) : Prop :=
  A ≠ ⊥ ∧ ∀ K L : Submodule R M, K ≤ A → L ≤ A → K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥

/-- `HasIndepChain n A`: the submodule `A` contains `n` independent nonzero submodules.

Defined by recursion — `A` contains `V ⊕ W` with `V ≠ ⊥` and `W` itself containing `n - 1`
independent nonzero submodules — rather than as a `Fin n`-indexed `iSupIndep` family, because
every argument about uniform dimension peels off one member at a time.  See
`hasIndepChain_of_iSupIndep` for the bridge from the `iSupIndep` spelling that `P85` uses. -/
def HasIndepChain {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M] :
    ℕ → Submodule R M → Prop
  | 0, _ => True
  | n + 1, A => ∃ V W : Submodule R M, V ≠ ⊥ ∧ V ≤ A ∧ W ≤ A ∧ Disjoint V W ∧
    HasIndepChain n W

/-- `IsUniformSum n E`: `E` is an internal direct sum of `n` uniform submodules, defined by
recursion (`E = U ⊕ A` with `U` uniform and `A` a sum of `n - 1` uniforms). -/
def IsUniformSum {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M] :
    ℕ → Submodule R M → Prop
  | 0, E => E = ⊥
  | n + 1, E => ∃ U A : Submodule R M,
      IsUniformSubmodule U ∧ IsUniformSum n A ∧ Disjoint U A ∧ E = U ⊔ A

@[simp] theorem hasIndepChain_zero (A : Submodule R M) : HasIndepChain 0 A := trivial

theorem hasIndepChain_succ_iff {n : ℕ} {A : Submodule R M} :
    HasIndepChain (n + 1) A ↔
      ∃ V W : Submodule R M, V ≠ ⊥ ∧ V ≤ A ∧ W ≤ A ∧ Disjoint V W ∧ HasIndepChain n W :=
        Iff.rfl

theorem isUniformSum_zero_iff {E : Submodule R M} : IsUniformSum 0 E ↔ E = ⊥ := Iff.rfl

theorem isUniformSum_succ_iff {n : ℕ} {E : Submodule R M} :
    IsUniformSum (n + 1) E ↔ ∃ U A : Submodule R M,
      IsUniformSubmodule U ∧ IsUniformSum n A ∧ Disjoint U A ∧ E = U ⊔ A := Iff.rfl

end Defs

section Basic

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ### Uniform submodules -/

theorem IsUniformSubmodule.ne_bot {A : Submodule R M} (h : IsUniformSubmodule A) : A ≠ ⊥
    := h.1

/-- A nonzero submodule of a uniform submodule is uniform. -/
theorem IsUniformSubmodule.of_le {A K : Submodule R M} (hA : IsUniformSubmodule A) (hKA :
    K ≤ A)
    (hK : K ≠ ⊥) : IsUniformSubmodule K :=
  ⟨hK, fun P Q hP hQ hP0 hQ0 => hA.2 P Q (hP.trans hKA) (hQ.trans hKA) hP0 hQ0⟩

/-- Every nonzero submodule of a uniform submodule is essential in it. -/
theorem IsUniformSubmodule.isEssentialIn {A K : Submodule R M} (hA : IsUniformSubmodule A)
    (hKA : K ≤ A) (hK : K ≠ ⊥) : IsEssentialIn K A :=
  ⟨hKA, fun L hL hL0 => hA.2 K L hKA hL hK hL0⟩

theorem isUniformSubmodule_iff_isEssentialIn {A : Submodule R M} :
    IsUniformSubmodule A ↔ A ≠ ⊥ ∧ ∀ K : Submodule R M, K ≤ A → K ≠ ⊥ → IsEssentialIn K A :=
  ⟨fun h => ⟨h.1, fun _ hKA hK => h.isEssentialIn hKA hK⟩,
    fun h => ⟨h.1, fun K L hK hL hK0 hL0 => (h.2 K hK hK0).2 L hL hL0⟩⟩

/-- `IsUniformSubmodule A` is `IsUniformModule R ↥A` of
    `DartLean/Slop/Injectivity/InjectiveHull.lean`, unfolded.
(That file cannot be imported here — it imports this file's dependency
`DartLean/Slop/ChainConditions/UniformDimension.lean` — so the bridge is stated in
    unfolded form.)
-/
theorem isUniformSubmodule_iff {A : Submodule R M} :
    IsUniformSubmodule A ↔
      Nontrivial A ∧ ∀ N : Submodule R A, N ≠ ⊥ → IsEssential N := by
  constructor
  · rintro ⟨hA0, hA⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hA0
    refine ⟨⟨⟨⟨x, hx⟩, 0, fun hc => hx0 (congrArg Subtype.val hc)⟩⟩, fun N hN => ?_⟩
    intro K hK hcon
    -- transport `N` and `K` up to `M`
    have hmapne : ∀ {P : Submodule R A}, P ≠ ⊥ → P.map A.subtype ≠ ⊥ := by
      intro P hP
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hP
      exact (Submodule.ne_bot_iff _).mpr
        ⟨(y : M), Submodule.mem_map_of_mem hy, fun hc => hy0 (Subtype.ext hc)⟩
    have := hA (N.map A.subtype) (K.map A.subtype) (Submodule.map_subtype_le _ _)
      (Submodule.map_subtype_le _ _) (hmapne hN) (hmapne hK)
    refine this ?_
    rw [← Submodule.map_inf _ Subtype.val_injective, hcon, Submodule.map_bot]
  · rintro ⟨hnt, h⟩
    refine ⟨?_, fun K L hK hL hK0 hL0 hcon => ?_⟩
    · rintro rfl
      exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hnt
    · -- pull `K`, `L` down to `A`
      have hcomapne : ∀ {P : Submodule R M}, P ≤ A → P ≠ ⊥ →
          Submodule.comap A.subtype P ≠ ⊥ := by
        intro P hPA hP
        obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hP
        exact (Submodule.ne_bot_iff _).mpr
          ⟨⟨z, hPA hz⟩, hz, fun hc => hz0 (congrArg Subtype.val hc)⟩
      refine h _ (hcomapne hK hK0) _ (hcomapne hL hL0) ?_
      rw [← Submodule.comap_inf, hcon]
      simp

end Basic

section Chain

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ### Independent chains -/

theorem HasIndepChain.mono {n : ℕ} {A B : Submodule R M} (h : HasIndepChain n A) (hAB : A
    ≤ B) :
    HasIndepChain n B := by
  cases n with
  | zero => trivial
  | succ n =>
      obtain ⟨V, W, hV0, hVA, hWA, hd, hW⟩ := h
      exact ⟨V, W, hV0, hVA.trans hAB, hWA.trans hAB, hd, hW⟩

theorem HasIndepChain.pred {n : ℕ} {A : Submodule R M} (h : HasIndepChain (n + 1) A) :
    HasIndepChain n A := by
  obtain ⟨_, W, _, _, hWA, _, hW⟩ := h
  exact hW.mono hWA

theorem HasIndepChain.of_le {m n : ℕ} {A : Submodule R M} (h : HasIndepChain n A) (hmn :
    m ≤ n) :
    HasIndepChain m A := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]; trivial
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact h
      · exact ih h.pred (Nat.lt_succ_iff.mp hlt)

/-- An independent chain can be pushed into any essential submodule. -/
theorem HasIndepChain.of_isEssentialIn {n : ℕ} {E A : Submodule R M} (hE : IsEssentialIn E A)
    (h : HasIndepChain n A) : HasIndepChain n E := by
  induction n generalizing E A with
  | zero => trivial
  | succ n ih =>
      obtain ⟨V, W, hV0, hVA, hWA, hd, hW⟩ := h
      refine ⟨V ⊓ E, W ⊓ E, ?_, inf_le_right, inf_le_right,
        hd.mono inf_le_left inf_le_left, ih (hE.inf_of_le hWA) hW⟩
      intro hc
      exact hE.2 V hVA hV0 (by rw [inf_comm]; exact hc)

/-- **The bridge from the `iSupIndep` spelling** used by `P85`: an infinite independent
    family of
nonzero submodules yields independent chains of every length. -/
theorem hasIndepChain_of_iSupIndep {f : ℕ → Submodule R M} (h0 : ∀ n, f n ≠ ⊥)
    (hi : iSupIndep f) (m : ℕ) : HasIndepChain m (⨆ n, f n) := by
  induction m generalizing f with
  | zero => trivial
  | succ m ih =>
      refine ⟨f 0, ⨆ n, f (n + 1), h0 0, le_iSup f 0, iSup_le fun n => le_iSup f (n + 1),
        ?_, ?_⟩
      · refine (hi 0).mono_right (iSup_le fun n => ?_)
        exact le_iSup₂ (f := fun j (_ : j ≠ 0) => f j) (n + 1) (Nat.succ_ne_zero n)
      · exact ih (fun n => h0 (n + 1)) (hi.comp (f := fun n : ℕ => n + 1) fun a b hab =>
        by simpa
          using hab)

theorem hasIndepChain_top_of_iSupIndep {f : ℕ → Submodule R M} (h0 : ∀ n, f n ≠ ⊥)
    (hi : iSupIndep f) (m : ℕ) : HasIndepChain m (⊤ : Submodule R M) :=
  (hasIndepChain_of_iSupIndep h0 hi m).mono le_top

/-- **Chains add over a direct sum.** -/
theorem HasIndepChain.add {m n : ℕ} {A B : Submodule R M} (hAB : Disjoint A B)
    (hA : HasIndepChain m A) (hB : HasIndepChain n B) : HasIndepChain (m + n) (A ⊔ B) := by
  induction m generalizing A with
  | zero => rw [Nat.zero_add]; exact hB.mono le_sup_right
  | succ m ih =>
      rw [Nat.succ_add]
      obtain ⟨V, W, hV0, hVA, hWA, hd, hW⟩ := hA
      refine ⟨V, W ⊔ B, hV0, hVA.trans le_sup_left,
        sup_le (hWA.trans le_sup_left) le_sup_right, ?_,
        ih (hAB.mono_left hWA) hW⟩
      have hmod : (W ⊔ B) ⊓ A = W := by
        rw [sup_inf_assoc_of_le _ hWA, disjoint_iff.mp hAB.symm, sup_bot_eq]
      rw [disjoint_iff, ← le_bot_iff]
      calc V ⊓ (W ⊔ B) ≤ V ⊓ W :=
            le_inf inf_le_left (le_trans (le_inf (inf_le_left.trans hVA) inf_le_right)
              (le_of_eq (by rw [inf_comm]; exact hmod)))
        _ ≤ ⊥ := (disjoint_iff.mp hd).le

/-! ### The projection lemma

The image of an independent chain under the projection `Y ↦ (Y ⊔ V) ⊓ A` along `V` (the
"kernel") is again an independent chain, provided the chain lives in `V ⊕ A` and misses `V`.
Projections do **not** preserve independence in general; what makes it work here is that the
projection is *injective* on the sum of the chain. -/
theorem HasIndepChain.proj : ∀ {m : ℕ} {W : Submodule R M}, HasIndepChain m W →
    ∀ {V A : Submodule R M}, Disjoint V A → W ≤ V ⊔ A → Disjoint V W →
      HasIndepChain m ((W ⊔ V) ⊓ A) := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
      rintro W ⟨P, Q, hP0, hPW, hQW, hPQ, hQ⟩ V A hVA hWVA hVW
      refine ⟨(P ⊔ V) ⊓ A, (Q ⊔ V) ⊓ A, ?_,
        inf_le_inf_right A (sup_le_sup_right hPW V),
        inf_le_inf_right A (sup_le_sup_right hQW V), ?_,
        ih hQ hVA (hQW.trans hWVA) (hVW.mono_right hQW)⟩
      · exact proj_ne_bot (by rw [sup_comm]; exact hPW.trans hWVA)
          (hVW.symm.mono_left hPW) hP0
      · rw [disjoint_iff, ← le_bot_iff]
        rintro x ⟨⟨hx1, hxA⟩, hx2, -⟩
        obtain ⟨p, hp, v, hv, hpv⟩ := Submodule.mem_sup.mp hx1
        obtain ⟨q, hq, v', hv', hqv⟩ := Submodule.mem_sup.mp hx2
        have h1 : p - q = v' - v :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [hpv, ← hqv]; exact add_comm q v')
        have hpqV : p - q ∈ V := by rw [h1]; exact sub_mem hv' hv
        have hpqW : p - q ∈ W := sub_mem (hPW hp) (hQW hq)
        have hpq : p = q := by
          have hmem : p - q ∈ (⊥ : Submodule R M) := hVW.le_bot ⟨hpqV, hpqW⟩
          rw [Submodule.mem_bot, sub_eq_zero] at hmem
          exact hmem
        have hp0 : p = 0 := by
          have hmem : p ∈ (⊥ : Submodule R M) := hPQ.le_bot ⟨hp, by rw [hpq]; exact hq⟩
          simpa using hmem
        have hxV : x ∈ V := by rw [← hpv, hp0, zero_add]; exact hv
        exact hVA.le_bot ⟨hxV, hxA⟩

end Chain

section UniformSum

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ### Uniform decompositions -/

/-- **The exchange step, essentiality half.**  If `U` is uniform, `E = U ⊕ A`, and `V ≤
    E` is a
nonzero submodule meeting `A` trivially, then `V ⊕ A` is essential in `E`: `V` projects onto a
nonzero — hence essential — submodule of the uniform module `U`. -/
theorem isEssentialIn_sup_of_uniform {U A V : Submodule R M} (hU : IsUniformSubmodule U)
    (hUA : Disjoint U A) (hVE : V ≤ U ⊔ A) (hV0 : V ≠ ⊥) (hVA : Disjoint V A) :
    IsEssentialIn (V ⊔ A) (U ⊔ A) := by
  have hP : (V ⊔ A) ⊓ U ≠ ⊥ := proj_ne_bot hVE hVA hV0
  refine ⟨sup_le hVE le_sup_right, fun K hK hK0 hcon => ?_⟩
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨u, hu, a, ha, rfl⟩ := Submodule.mem_sup.mp (hK hxK)
  rcases eq_or_ne u 0 with rfl | hu0
  · have hmem : (0 : M) + a ∈ (V ⊔ A) ⊓ K :=
      ⟨by rw [zero_add]; exact Submodule.mem_sup_right ha, hxK⟩
    rw [hcon, Submodule.mem_bot] at hmem
    exact hx0 hmem
  · have hspan : Submodule.span R {u} ≤ U :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)
    have hspan0 : Submodule.span R {u} ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hu0
    obtain ⟨y, ⟨hyP, hyu⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp
      (hU.2 _ _ inf_le_right hspan hP hspan0)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyu
    have hmem : r • (u + a) ∈ (V ⊔ A) ⊓ K := by
      refine ⟨?_, Submodule.smul_mem _ _ hxK⟩
      rw [smul_add]
      exact Submodule.add_mem _ hyP.1 (Submodule.mem_sup_right (Submodule.smul_mem _ _ ha))
    rw [hcon, Submodule.mem_bot, smul_add] at hmem
    refine hy0 ?_
    have hmemUA : r • u ∈ U ⊓ A := ⟨Submodule.smul_mem _ _ hu, by
      have h2 : r • u = -(r • a) := by rw [eq_neg_iff_add_eq_zero]; exact hmem
      rw [h2]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ha)⟩
    simpa using hUA.le_bot hmemUA

/-- A direct sum of `n` uniform submodules is in particular an independent chain of
    length `n`. -/
theorem IsUniformSum.hasIndepChain : ∀ {n : ℕ} {E : Submodule R M}, IsUniformSum n E →
    HasIndepChain n E := by
  intro n
  induction n with
  | zero => intro E _; trivial
  | succ n ih =>
      rintro E ⟨U, A, hU, hA, hd, rfl⟩
      exact ⟨U, A, hU.ne_bot, le_sup_left, le_sup_right, hd, ih hA⟩

/-- **Uniform sums add.** -/
theorem IsUniformSum.sup : ∀ {n m : ℕ} {E F : Submodule R M}, IsUniformSum n E →
    IsUniformSum m F → Disjoint E F → IsUniformSum (n + m) (E ⊔ F) := by
  intro n
  induction n with
  | zero =>
      rintro m E F hE hF _
      rw [isUniformSum_zero_iff] at hE
      subst hE
      rw [Nat.zero_add, bot_sup_eq]
      exact hF
  | succ n ih =>
      rintro m E F ⟨U, A, hU, hA, hd, rfl⟩ hF hEF
      rw [Nat.succ_add]
      refine ⟨U, A ⊔ F, hU, ih hA hF (hEF.mono_left le_sup_right), ?_, sup_assoc ..⟩
      rw [disjoint_iff, ← le_bot_iff]
      rintro x ⟨hxU, hxAF⟩
      obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.mp hxAF
      have hf0 : f = 0 := by
        have hmem : f ∈ (U ⊔ A) ⊓ F := ⟨by
          have hfe : f = (a + f) - a := by abel
          rw [hfe]
          exact sub_mem (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right ha), hf⟩
        simpa using hEF.le_bot hmem
      exact hd.le_bot ⟨hxU, by rw [hf0, add_zero]; exact ha⟩

/-- **Every nonzero submodule of a finite direct sum of uniforms contains a uniform
    submodule.**
(Induction on `n`: either `V` meets the tail `A`, and one recurses there, or `V` embeds
    into the
uniform head `U` under the projection, which makes `V` itself uniform.) -/
theorem IsUniformSum.exists_isUniformSubmodule : ∀ {n : ℕ} {E : Submodule R M},
    IsUniformSum n E → ∀ {V : Submodule R M}, V ≤ E → V ≠ ⊥ →
      ∃ W : Submodule R M, W ≤ V ∧ IsUniformSubmodule W := by
  intro n
  induction n with
  | zero =>
      rintro E hE V hVE hV0
      rw [isUniformSum_zero_iff] at hE
      subst hE
      exact absurd (le_bot_iff.mp hVE) hV0
  | succ n ih =>
      rintro E ⟨U, A, hU, hA, hd, rfl⟩ V hVE hV0
      by_cases hVA : Disjoint V A
      · refine ⟨V, le_rfl, hV0, fun K L hK hL hK0 hL0 hcon => ?_⟩
        have hK' : (K ⊔ A) ⊓ U ≠ ⊥ := proj_ne_bot (hK.trans hVE) (hVA.mono_left hK) hK0
        have hL' : (L ⊔ A) ⊓ U ≠ ⊥ := proj_ne_bot (hL.trans hVE) (hVA.mono_left hL) hL0
        obtain ⟨z, ⟨⟨hz1, hzU⟩, hz2, -⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp
          (hU.2 _ _ inf_le_right inf_le_right hK' hL')
        obtain ⟨k, hk, a, ha, hzk⟩ := Submodule.mem_sup.mp hz1
        obtain ⟨l, hl, a', ha', hzl⟩ := Submodule.mem_sup.mp hz2
        have h1 : k - l = a' - a :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [hzk, ← hzl]; exact add_comm l a')
        have hkl : k - l ∈ A := by rw [h1]; exact sub_mem ha' ha
        have hklV : k - l ∈ V := sub_mem (hK hk) (hL hl)
        have hkeq : k = l := by
          have hmem : k - l ∈ (⊥ : Submodule R M) := hVA.le_bot ⟨hklV, hkl⟩
          rw [Submodule.mem_bot, sub_eq_zero] at hmem
          exact hmem
        have hk0' : k = 0 := by
          have hmem : k ∈ K ⊓ L := ⟨hk, by rw [hkeq]; exact hl⟩
          rw [hcon, Submodule.mem_bot] at hmem
          exact hmem
        refine hz0 ?_
        have hzA : z ∈ A := by rw [← hzk, hk0', zero_add]; exact ha
        simpa using hd.le_bot ⟨hzU, hzA⟩
      · rw [disjoint_iff] at hVA
        obtain ⟨W, hWV, hW⟩ := ih hA (inf_le_right : V ⊓ A ≤ A) hVA
        exact ⟨W, hWV.trans inf_le_left, hW⟩

/-- **The exchange lemma** (Steinitz exchange for uniform dimension).  A uniform
    submodule `V` of
a direct sum `E` of `n + 1` uniform submodules can replace one of the summands: there is
    a direct
sum `A` of `n` uniforms with `V ⊕ A` direct and essential in `E`. -/
theorem IsUniformSum.exists_exchange : ∀ {n : ℕ} {E : Submodule R M}, IsUniformSum (n + 1) E →
    ∀ {V : Submodule R M}, IsUniformSubmodule V → V ≤ E →
      ∃ A : Submodule R M,
        IsUniformSum n A ∧ A ≤ E ∧ Disjoint V A ∧ IsEssentialIn (V ⊔ A) E := by
  intro n
  induction n with
  | zero =>
      rintro E ⟨U, A, hU, hA, hd, rfl⟩ V hV hVE
      rw [isUniformSum_zero_iff] at hA
      subst hA
      exact ⟨⊥, rfl, bot_le, disjoint_bot_right,
        isEssentialIn_sup_of_uniform hU hd hVE hV.ne_bot disjoint_bot_right⟩
  | succ n ih =>
      rintro E ⟨U, A, hU, hA, hd, rfl⟩ V hV hVE
      by_cases hVA : Disjoint V A
      · exact ⟨A, hA, le_sup_right, hVA,
          isEssentialIn_sup_of_uniform hU hd hVE hV.ne_bot hVA⟩
      · rw [disjoint_iff] at hVA
        have hV' : IsUniformSubmodule (V ⊓ A) := hV.of_le inf_le_left hVA
        obtain ⟨B, hB, hBA, hV'B, hessB⟩ := ih hA hV' inf_le_right
        refine ⟨U ⊔ B, ⟨U, B, hU, hB, hd.mono_right hBA, rfl⟩,
          sup_le_sup_left hBA U, ?_, ?_⟩
        · -- `V` meets `U ⊕ B` trivially: push into `V ⊓ A`, then use `(U ⊔ B) ⊓ A = B`.
          rw [disjoint_iff, ← le_bot_iff]
          intro x hx
          by_contra hx0
          rw [Submodule.mem_bot] at hx0
          obtain ⟨r, hr0, hrV'⟩ := exists_smul_mem_of_isEssentialIn
            (hV.isEssentialIn (inf_le_left : V ⊓ A ≤ V) hVA) hx.1 hx0
          have hmod : (U ⊔ B) ⊓ A = B := by
            rw [sup_comm, sup_inf_assoc_of_le _ hBA, disjoint_iff.mp hd, sup_bot_eq]
          have hrB : r • x ∈ B := by
            rw [← hmod]
            exact ⟨Submodule.smul_mem _ _ hx.2, hrV'.2⟩
          exact hr0 (by simpa using hV'B.le_bot ⟨hrV', hrB⟩)
        · -- essentiality: `(V ⊓ A) ⊕ B` is essential in `A`, so adding `U` keeps it essential
          have h1 : IsEssentialIn (((V ⊓ A) ⊔ B) ⊔ U) (A ⊔ U) := hessB.sup_right hd.symm
          rw [sup_comm A U] at h1
          refine h1.mono_left ?_ ?_
          · refine sup_le (sup_le (inf_le_left.trans le_sup_left) ?_) ?_
            · exact le_sup_right.trans le_sup_right
            · exact le_sup_left.trans le_sup_right
          · exact sup_le hVE (sup_le le_sup_left (hBA.trans le_sup_right))

/-- **Well-definedness of the uniform dimension.**  If `E` is a direct sum of `n` uniform
submodules and `E` is essential in `A`, then `A` contains no independent family of more
    than `n`
nonzero submodules.

This is the Steinitz-exchange core of the theory (Lam, *Lectures on Modules and Rings*, (6.4);
Goodearl–Warfield, Ch. 5).  Everything numeric below is a corollary. -/
theorem IsUniformSum.hasIndepChain_le : ∀ {n : ℕ} {E : Submodule R M}, IsUniformSum n E →
    ∀ {A : Submodule R M}, IsEssentialIn E A → ∀ {m : ℕ}, HasIndepChain m A → m ≤ n := by
  intro n
  induction n with
  | zero =>
      rintro E hE A hEA m hm
      rw [isUniformSum_zero_iff] at hE
      subst hE
      have hA : A = ⊥ := eq_bot_of_isEssentialIn_bot hEA
      subst hA
      cases m with
      | zero => exact le_rfl
      | succ m =>
          obtain ⟨V, _, hV0, hVA, -⟩ := hm
          exact absurd (le_bot_iff.mp hVA) hV0
  | succ n ih =>
      intro E hE A hEA m hm
      cases m with
      | zero => exact Nat.zero_le _
      | succ m =>
          obtain ⟨V₀, W, hV₀0, hV₀E, hWE, hdisj, hW⟩ := hm.of_isEssentialIn hEA
          obtain ⟨V, hVV₀, hVuni⟩ := hE.exists_isUniformSubmodule hV₀E hV₀0
          obtain ⟨A', hA'sum, _, hVA', hess⟩ := hE.exists_exchange hVuni (hVV₀.trans hV₀E)
          have hVW : Disjoint V W := hdisj.mono_left hVV₀
          have hW' : HasIndepChain m (W ⊓ (V ⊔ A')) := hW.of_isEssentialIn
            (hess.inf_of_le hWE)
          have hproj := hW'.proj hVA' inf_le_right (hVW.mono_right inf_le_left)
          exact Nat.succ_le_succ (ih hA'sum (isEssentialIn_self A') (hproj.mono inf_le_right))

end UniformSum

section Existence

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Every nonzero submodule of a module of finite uniform dimension contains a uniform
submodule.**  (Otherwise one splits off two disjoint nonzero pieces forever, producing an
infinite independent family.) -/
theorem exists_isUniformSubmodule (h : HasFiniteUniformDimension R M) {A : Submodule R M}
    (hA : A ≠ ⊥) : ∃ U : Submodule R M, U ≤ A ∧ IsUniformSubmodule U := by
  classical
  by_contra hcon
  push Not at hcon
  -- Every nonzero `S ≤ A` splits into two disjoint nonzero pieces; make the choice total.
  have key : ∀ S : Submodule R M, ∃ KL : Submodule R M × Submodule R M,
      S ≤ A → S ≠ ⊥ → KL.1 ≤ S ∧ KL.2 ≤ S ∧ KL.1 ≠ ⊥ ∧ KL.2 ≠ ⊥ ∧ Disjoint KL.1 KL.2 := by
    intro S
    by_cases hS : S ≤ A ∧ S ≠ ⊥
    · have h' : ¬ ∀ K L : Submodule R M, K ≤ S → L ≤ S → K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥ :=
        fun hall => hcon S hS.1 ⟨hS.2, hall⟩
      push Not at h'
      obtain ⟨K, L, hKS, hLS, hK0, hL0, hKL⟩ := h'
      exact ⟨(K, L), fun _ _ => ⟨hKS, hLS, hK0, hL0, disjoint_iff.mpr hKL⟩⟩
    · exact ⟨(⊥, ⊥), fun h1 h2 => absurd ⟨h1, h2⟩ hS⟩
  choose KL hKL using key
  set B : ℕ → Submodule R M := fun n => Nat.rec A (fun _ S => (KL S).2) n with hB
  set f : ℕ → Submodule R M := fun n => (KL (B n)).1 with hfdef
  have hBs : ∀ n, B (n + 1) = (KL (B n)).2 := fun _ => rfl
  have hgood : ∀ n, B n ≤ A ∧ B n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hA⟩
    | succ n ih =>
        obtain ⟨-, h2, -, h4, -⟩ := hKL (B n) ih.1 ih.2
        exact ⟨h2.trans ih.1, h4⟩
  have hstep : ∀ n, f n ≤ B n ∧ B (n + 1) ≤ B n ∧ f n ≠ ⊥ ∧ Disjoint (f n) (B (n + 1)) := by
    intro n
    obtain ⟨h1, h2, h3, -, h5⟩ := hKL (B n) (hgood n).1 (hgood n).2
    exact ⟨h1, h2, h3, h5⟩
  -- `B n` stays disjoint from the join of the first `n` members
  have hinv : ∀ n, Disjoint (B n) ((Finset.range n).sup f) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert, disjoint_iff, ← le_bot_iff]
        have hmod : (f n ⊔ (Finset.range n).sup f) ⊓ B n = f n := by
          rw [sup_inf_assoc_of_le _ (hstep n).1, disjoint_iff.mp ih.symm, sup_bot_eq]
        have h1 : B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f) ≤ f n := by
          calc B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f)
                ≤ B n ⊓ (f n ⊔ (Finset.range n).sup f) := inf_le_inf_right _ (hstep n).2.1
            _ = (f n ⊔ (Finset.range n).sup f) ⊓ B n := inf_comm ..
            _ = f n := hmod
        calc B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f) ≤ f n ⊓ B (n + 1) :=
              le_inf h1 inf_le_left
          _ = ⊥ := disjoint_iff.mp (hstep n).2.2.2
  exact h ⟨f, fun n => (hstep n).2.2.1, iSupIndep_nat_of_disjoint_sup_range f fun n =>
    (hinv n).mono_left (hstep n).1⟩

/-- **A module of finite uniform dimension has an essential direct sum of finitely many
    uniform
submodules** — relative form: this holds inside every submodule `A`.

(Greedily adjoin uniform submodules disjoint from what is already collected; the process must
stop, and it stops exactly when the collected sum is essential in `A`.) -/
theorem exists_isUniformSum_isEssentialIn (h : HasFiniteUniformDimension R M)
    (A : Submodule R M) :
    ∃ (n : ℕ) (E : Submodule R M), IsUniformSum n E ∧ IsEssentialIn E A := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ S : Submodule R M, ∃ U : Submodule R M,
      S ≤ A → ¬ IsEssentialIn S A → U ≤ A ∧ IsUniformSubmodule U ∧ Disjoint S U := by
    intro S
    by_cases hS : S ≤ A ∧ ¬ IsEssentialIn S A
    · obtain ⟨hSA, hne⟩ := hS
      have hne' : ¬ ∀ K : Submodule R M, K ≤ A → K ≠ ⊥ → S ⊓ K ≠ ⊥ :=
        fun hall => hne ⟨hSA, hall⟩
      push Not at hne'
      obtain ⟨K, hKA, hK0, hSK⟩ := hne'
      obtain ⟨U, hUK, hU⟩ := exists_isUniformSubmodule h hK0
      exact ⟨U, fun _ _ => ⟨hUK.trans hKA, hU, (disjoint_iff.mpr hSK).mono_right hUK⟩⟩
    · exact ⟨⊥, fun h1 h2 => absurd ⟨h1, h2⟩ hS⟩
  choose u hu using key
  set S : ℕ → Submodule R M := fun n => Nat.rec ⊥ (fun _ T => u T ⊔ T) n with hSdef
  have hSs : ∀ n, S (n + 1) = u (S n) ⊔ S n := fun _ => rfl
  have hmain : ∀ n, S n ≤ A ∧ IsUniformSum n (S n) := by
    intro n
    induction n with
    | zero => exact ⟨bot_le, rfl⟩
    | succ n ih =>
        obtain ⟨hUA, hU, hdisj⟩ := hu (S n) ih.1 (hcon n (S n) ih.2)
        exact ⟨sup_le hUA ih.1, ⟨u (S n), S n, hU, ih.2, hdisj.symm, rfl⟩⟩
  have hstep : ∀ n, IsUniformSubmodule (u (S n)) ∧ Disjoint (S n) (u (S n)) := by
    intro n
    obtain ⟨-, h2, h3⟩ := hu (S n) (hmain n).1 (hcon n (S n) (hmain n).2)
    exact ⟨h2, h3⟩
  have hsum : ∀ n, (Finset.range n).sup (fun k => u (S k)) = S n := by
    intro n
    induction n with
    | zero => rw [Finset.range_zero, Finset.sup_empty]; rfl
    | succ n ih => rw [Finset.range_add_one, Finset.sup_insert, ih, hSs]
  refine h ⟨fun n => u (S n), fun n => (hstep n).1.ne_bot, ?_⟩
  refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
  rw [hsum n]
  exact (hstep n).2.symm

theorem exists_isUniformSum_isEssential (h : HasFiniteUniformDimension R M) :
    ∃ (n : ℕ) (E : Submodule R M), IsUniformSum n E ∧ IsEssential E := by
  obtain ⟨n, E, hE, hess⟩ := exists_isUniformSum_isEssentialIn h ⊤
  exact ⟨n, E, hE, isEssentialIn_top_iff.mp hess⟩

/-- A module with an essential finite uniform decomposition has finite uniform dimension: the
converse of `exists_isUniformSum_isEssential`. -/
theorem hasFiniteUniformDimension_of_isUniformSum {n : ℕ} {E : Submodule R M}
    (hE : IsUniformSum n E) (hess : IsEssential E) : HasFiniteUniformDimension R M := by
  rintro ⟨f, h0, hi⟩
  have hle := hE.hasIndepChain_le (isEssentialIn_top_iff.mpr hess)
    (hasIndepChain_top_of_iSupIndep h0 hi (n + 1))
  omega

/-- A module with an essential uniform submodule is itself uniform. -/
theorem IsUniformSubmodule.of_isEssentialIn {U A : Submodule R M} (hU : IsUniformSubmodule U)
    (hUA : IsEssentialIn U A) : IsUniformSubmodule A := by
  refine ⟨fun hc => hU.ne_bot (le_bot_iff.mp (hc ▸ hUA.le)), fun K L hK hL hK0 hL0 hcon => ?_⟩
  have hKU : U ⊓ K ≠ ⊥ := hUA.2 K hK hK0
  have hLU : U ⊓ L ≠ ⊥ := hUA.2 L hL hL0
  refine hU.2 (U ⊓ K) (U ⊓ L) inf_le_left inf_le_left hKU hLU (le_bot_iff.mp ?_)
  calc (U ⊓ K) ⊓ (U ⊓ L) ≤ K ⊓ L :=
        le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    _ ≤ ⊥ := hcon.le

theorem hasIndepChain_one_iff {A : Submodule R M} : HasIndepChain 1 A ↔ A ≠ ⊥ :=
  ⟨fun ⟨_, _, hV0, hVA, _⟩ hc => hV0 (le_bot_iff.mp (hc ▸ hVA)),
    fun hA => ⟨A, ⊥, hA, le_rfl, bot_le, disjoint_bot_right, trivial⟩⟩

end Existence

section Udim

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The **uniform (Goldie) dimension** of a submodule: the supremum of the lengths of
    independent
families of nonzero submodules of `A`, in `ℕ∞`.  It is finite exactly when `M` restricted
    to `A`
has finite uniform dimension, and is then computed by any essential uniform decomposition
(`udimIn_eq_of_isUniformSum`); it is `⊤` when `A` has independent families of every length. -/
noncomputable def udimIn (A : Submodule R M) : ℕ∞ := ⨆ (m : ℕ) (_ : HasIndepChain m A),
    (m : ℕ∞)

/-- The **uniform (Goldie) dimension** of a module, `⊤` exactly when the module does not have
finite uniform dimension (`udim_eq_top_iff`). -/
noncomputable def udim (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  udimIn (⊤ : Submodule R M)

theorem udim_def : udim R M = udimIn (⊤ : Submodule R M) := rfl

/-- Every independent chain is bounded by `udimIn`. -/
theorem hasIndepChain_le_udimIn {A : Submodule R M} {m : ℕ} (hm : HasIndepChain m A) :
    (m : ℕ∞) ≤ udimIn A :=
  le_iSup₂_of_le (f := fun (m : ℕ) (_ : HasIndepChain m A) => (m : ℕ∞)) m hm le_rfl

theorem hasIndepChain_le_udim {m : ℕ} (hm : HasIndepChain m (⊤ : Submodule R M)) :
    (m : ℕ∞) ≤ udim R M :=
  hasIndepChain_le_udimIn hm

/-- **`udim` is computed by any essential uniform decomposition** — in particular any two
essential decompositions into uniform submodules have the same length. -/
theorem udimIn_eq_of_isUniformSum {n : ℕ} {E A : Submodule R M} (hE : IsUniformSum n E)
    (hEA : IsEssentialIn E A) : udimIn A = n :=
  le_antisymm (iSup₂_le fun _ hm => Nat.cast_le.mpr (hE.hasIndepChain_le hEA hm))
    (hasIndepChain_le_udimIn (hE.hasIndepChain.mono hEA.le))

theorem udim_eq_of_isUniformSum {n : ℕ} {E : Submodule R M} (hE : IsUniformSum n E)
    (hess : IsEssential E) : udim R M = n :=
  udimIn_eq_of_isUniformSum hE (isEssentialIn_top_iff.mpr hess)

/-- `M` realises its uniform dimension: it has an essential direct sum of exactly `udim R M`
uniform submodules. -/
theorem exists_isUniformSum_udim (h : HasFiniteUniformDimension R M) :
    ∃ (n : ℕ) (E : Submodule R M), udim R M = n ∧ IsUniformSum n E ∧ IsEssential E := by
  obtain ⟨n, E, hE, hess⟩ := exists_isUniformSum_isEssential h
  exact ⟨n, E, udim_eq_of_isUniformSum hE hess, hE, hess⟩

theorem udim_ne_top (h : HasFiniteUniformDimension R M) : udim R M ≠ ⊤ := by
  obtain ⟨n, -, hn, -⟩ := exists_isUniformSum_udim h
  rw [hn]
  exact ENat.natCast_ne_top n

/-- **`udim = ⊤` exactly when the module does not have finite uniform dimension.** -/
theorem udim_eq_top_iff : udim R M = ⊤ ↔ ¬ HasFiniteUniformDimension R M := by
  refine ⟨fun h hfin => udim_ne_top hfin h, fun h => ENat.eq_top_iff_forall_ge.mpr fun m
    => ?_⟩
  obtain ⟨f, h0, hi⟩ := not_not.mp h
  exact hasIndepChain_le_udim (hasIndepChain_top_of_iSupIndep h0 hi m)

theorem udim_eq_top_of_forall_hasIndepChain (h : ∀ n : ℕ, HasIndepChain n (⊤ : Submodule
    R M)) :
    udim R M = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun n => hasIndepChain_le_udim (h n)

theorem udim_lt_top_iff : udim R M < ⊤ ↔ HasFiniteUniformDimension R M := by
  rw [lt_top_iff_ne_top, Ne, udim_eq_top_iff, not_not]

/-- With finite uniform dimension, `udim` is the cast of its `toNat`. -/
theorem udim_eq_toNat (h : HasFiniteUniformDimension R M) : udim R M = (udim R M).toNat :=
  (ENat.natCast_toNat (udim_ne_top h)).symm

/-- **Monotonicity.** -/
theorem udimIn_mono {A B : Submodule R M} (hAB : A ≤ B) : udimIn A ≤ udimIn B :=
  iSup₂_le fun _ hm => hasIndepChain_le_udimIn (HasIndepChain.mono hm hAB)

theorem udimIn_le_udim (A : Submodule R M) : udimIn A ≤ udim R M := udimIn_mono le_top

/-- **Uniform dimension is unchanged by essential extensions.** -/
theorem udimIn_eq_of_isEssentialIn (h : HasFiniteUniformDimension R M) {E A : Submodule R M}
    (hEA : IsEssentialIn E A) : udimIn E = udimIn A := by
  obtain ⟨n, F, hF, hFE⟩ := exists_isUniformSum_isEssentialIn h E
  rw [udimIn_eq_of_isUniformSum hF hFE, udimIn_eq_of_isUniformSum hF (hFE.trans hEA)]

@[simp] theorem udimIn_bot : udimIn (⊥ : Submodule R M) = 0 :=
  udimIn_eq_of_isUniformSum (n := 0) rfl (isEssentialIn_self ⊥)

theorem udimIn_eq_zero_iff {A : Submodule R M} : udimIn A = 0 ↔ A = ⊥ := by
  constructor
  · intro h0
    by_contra hne
    have hle := hasIndepChain_le_udimIn (hasIndepChain_one_iff.mpr hne)
    rw [h0] at hle
    exact absurd hle (by simp)
  · rintro rfl; exact udimIn_bot

theorem udim_eq_zero_iff : udim R M = 0 ↔ (⊤ : Submodule R M) = ⊥ := udimIn_eq_zero_iff

/-- **`udim = 1` characterises uniform modules.** -/
theorem udimIn_eq_one_iff (h : HasFiniteUniformDimension R M) {A : Submodule R M} :
    udimIn A = 1 ↔ IsUniformSubmodule A := by
  constructor
  · intro h1
    obtain ⟨n, E, hE, hEA⟩ := exists_isUniformSum_isEssentialIn h A
    rw [udimIn_eq_of_isUniformSum hE hEA, Nat.cast_eq_one] at h1
    subst h1
    obtain ⟨U, B, hU, hB, -, rfl⟩ := hE
    rw [isUniformSum_zero_iff] at hB
    subst hB
    rw [sup_bot_eq] at hEA
    exact hU.of_isEssentialIn hEA
  · intro hA
    simpa using udimIn_eq_of_isUniformSum (n := 1)
      ⟨A, ⊥, hA, rfl, disjoint_bot_right, (sup_bot_eq ..).symm⟩ (isEssentialIn_self A)

theorem udim_eq_one_iff (h : HasFiniteUniformDimension R M) :
    udim R M = 1 ↔ IsUniformSubmodule (⊤ : Submodule R M) := udimIn_eq_one_iff h

end Udim

section Map

/-! ### Transport along an injective linear map

Every predicate in this file is stated inside the lattice `Submodule R M` using only `≤`, `⊓`,
`⊔` and `⊥`, so all of them transport along `Submodule.map f` for an injective `f`, which
    is an
order isomorphism onto the interval below `range f`. -/

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

theorem map_ne_bot_iff {f : M →ₗ[R] N} (hf : Function.Injective f) {K : Submodule R M} :
    K.map f ≠ ⊥ ↔ K ≠ ⊥ := by
  constructor
  · exact fun hK hc => hK (by rw [hc, Submodule.map_bot])
  · exact fun hK hc =>
      hK (Submodule.map_injective_of_injective hf (by rw [hc, Submodule.map_bot]))

/-- A submodule of `A.map f` is the image of a submodule of `A`. -/
theorem map_comap_eq_of_le_map {f : M →ₗ[R] N} (hf : Function.Injective f)
    {A : Submodule R M} {K : Submodule R N} (hK : K ≤ A.map f) :
    (K.comap f).map f = K ∧ K.comap f ≤ A := by
  refine ⟨Submodule.map_comap_eq_of_le (hK.trans LinearMap.map_le_range), ?_⟩
  have hmono := Submodule.comap_mono (f := f) hK
  rwa [Submodule.comap_map_eq_of_injective hf] at hmono

theorem IsUniformSubmodule.map {f : M →ₗ[R] N} (hf : Function.Injective f) {A : Submodule R M}
    (h : IsUniformSubmodule A) : IsUniformSubmodule (A.map f) := by
  refine ⟨(map_ne_bot_iff hf).mpr h.1, fun K L hK hL hK0 hL0 hcon => ?_⟩
  obtain ⟨hKmap, hKA⟩ := map_comap_eq_of_le_map hf hK
  obtain ⟨hLmap, hLA⟩ := map_comap_eq_of_le_map hf hL
  have hKne : K.comap f ≠ ⊥ := (map_ne_bot_iff hf).mp (by simpa only [hKmap] using hK0)
  have hLne : L.comap f ≠ ⊥ := (map_ne_bot_iff hf).mp (by simpa only [hLmap] using hL0)
  refine h.2 (K.comap f) (L.comap f) hKA hLA hKne hLne ?_
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_inf _ hf, hKmap, hLmap, hcon, Submodule.map_bot]

theorem IsEssentialIn.map {f : M →ₗ[R] N} (hf : Function.Injective f) {X A : Submodule R M}
    (h : IsEssentialIn X A) : IsEssentialIn (X.map f) (A.map f) := by
  refine ⟨Submodule.map_mono h.le, fun K hK hK0 hcon => ?_⟩
  obtain ⟨hKmap, hKA⟩ := map_comap_eq_of_le_map hf hK
  refine h.2 (K.comap f) hKA ((map_ne_bot_iff hf).mp (by rw [hKmap]; exact hK0)) ?_
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_inf _ hf, hKmap, hcon, Submodule.map_bot]

theorem IsUniformSum.map {f : M →ₗ[R] N} (hf : Function.Injective f) :
    ∀ {n : ℕ} {E : Submodule R M}, IsUniformSum n E → IsUniformSum n (E.map f) := by
  intro n
  induction n with
  | zero =>
      intro E hE
      rw [isUniformSum_zero_iff] at hE ⊢
      rw [hE, Submodule.map_bot]
  | succ n ih =>
      rintro E ⟨U, A, hU, hA, hd, rfl⟩
      exact ⟨U.map f, A.map f, hU.map hf, ih hA, Submodule.disjoint_map hf hd,
        Submodule.map_sup ..⟩

theorem HasIndepChain.map {f : M →ₗ[R] N} (hf : Function.Injective f) :
    ∀ {m : ℕ} {A : Submodule R M}, HasIndepChain m A → HasIndepChain m (A.map f) := by
  intro m
  induction m with
  | zero => intros; trivial
  | succ m ih =>
      rintro A ⟨V, W, hV0, hVA, hWA, hd, hW⟩
      exact ⟨V.map f, W.map f, (map_ne_bot_iff hf).mpr hV0, Submodule.map_mono hVA,
        Submodule.map_mono hWA, Submodule.disjoint_map hf hd, ih hW⟩

/-- Finite uniform dimension transports along a linear equivalence. -/
theorem hasFiniteUniformDimension_congr (e : M ≃ₗ[R] N) (h : HasFiniteUniformDimension R M) :
    HasFiniteUniformDimension R N := by
  rintro ⟨f, h0, hi⟩
  set E : Submodule R M ≃o Submodule R N := Submodule.orderIsoMapComap e with hE
  refine h ⟨fun n => E.symm (f n), fun n hcon => h0 n ?_, hi.map_orderIso E.symm⟩
  simp only at hcon
  exact E.symm.injective (hcon.trans E.symm.map_bot.symm)

theorem udim_le_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    udim R M ≤ udim R N :=
  iSup₂_le fun _ hm => hasIndepChain_le_udim ((hm.map hf).mono le_top)

/-- `udim` is a linear-isomorphism invariant. -/
theorem udim_congr (e : M ≃ₗ[R] N) : udim R M = udim R N :=
  le_antisymm (udim_le_of_injective e.injective) (udim_le_of_injective e.symm.injective)

end Map

section Prod

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- **Additivity of uniform dimension over a direct sum**, in the form that carries all the
content: `M × N` has an essential direct sum of `udim M + udim N` uniform submodules. -/
theorem exists_isUniformSum_prod (hM : HasFiniteUniformDimension R M)
    (hN : HasFiniteUniformDimension R N) :
    ∃ (m n : ℕ) (E : Submodule R (M × N)), udim R M = m ∧ udim R N = n ∧
      IsUniformSum (m + n) E ∧ IsEssential E := by
  obtain ⟨m, E, hm, hE, hEess⟩ := exists_isUniformSum_udim hM
  obtain ⟨n, F, hn, hF, hFess⟩ := exists_isUniformSum_udim hN
  have hinl : Function.Injective (LinearMap.inl R M N) := LinearMap.inl_injective
  have hinr : Function.Injective (LinearMap.inr R M N) := LinearMap.inr_injective
  have hcompl := LinearMap.isCompl_range_inl_inr (R := R) (M := M) (M₂ := N)
  have h1 : IsEssentialIn (E.map (LinearMap.inl R M N))
      (LinearMap.range (LinearMap.inl R M N)) := by
    have hmap := (isEssentialIn_top_iff.mpr hEess).map hinl
    rwa [Submodule.map_top] at hmap
  have h2 : IsEssentialIn (F.map (LinearMap.inr R M N))
      (LinearMap.range (LinearMap.inr R M N)) := by
    have hmap := (isEssentialIn_top_iff.mpr hFess).map hinr
    rwa [Submodule.map_top] at hmap
  refine ⟨m, n, E.map (LinearMap.inl R M N) ⊔ F.map (LinearMap.inr R M N), hm, hn,
    (hE.map hinl).sup (hF.map hinr) (hcompl.disjoint.mono h1.le h2.le), ?_⟩
  have hess := h1.sup_disjoint h2 hcompl.disjoint
  rw [hcompl.sup_eq_top] at hess
  exact isEssentialIn_top_iff.mp hess

/-- **`udim (M × N) = udim M + udim N`.** -/
theorem udim_prod (hM : HasFiniteUniformDimension R M) (hN : HasFiniteUniformDimension R N) :
    udim R (M × N) = udim R M + udim R N := by
  obtain ⟨m, n, E, hm, hn, hE, hess⟩ := exists_isUniformSum_prod hM hN
  rw [udim_eq_of_isUniformSum hE hess, hm, hn, Nat.cast_add]

/-- **Finite uniform dimension is preserved by finite direct sums.** -/
theorem hasFiniteUniformDimension_prod (hM : HasFiniteUniformDimension R M)
    (hN : HasFiniteUniformDimension R N) : HasFiniteUniformDimension R (M × N) := by
  obtain ⟨_, _, E, -, -, hE, hess⟩ := exists_isUniformSum_prod hM hN
  exact hasFiniteUniformDimension_of_isUniformSum hE hess

theorem hasFiniteUniformDimension_of_subsingleton [Subsingleton M] :
    HasFiniteUniformDimension R M := by
  rintro ⟨f, h0, -⟩
  exact h0 0 (by
    refine le_bot_iff.mp fun x _ => ?_
    rw [Submodule.mem_bot, Subsingleton.elim x 0])

theorem udim_eq_zero_of_subsingleton [Subsingleton M] : udim R M = 0 := by
  refine (udim_eq_of_isUniformSum (n := 0) (E := ⊥) rfl (fun K hK hc => hK ?_)).trans
    Nat.cast_zero
  refine le_bot_iff.mp fun x _ => ?_
  rw [Submodule.mem_bot, Subsingleton.elim x 0]

/-- **The `n`-fold iterate**: `udim (Mⁿ) = n · udim M`, with finite uniform dimension
    preserved.
This is the form `T113` needs (`u.dim (Rⁿ) = n · u.dim R < ∞`, whence `Mₙ(R) ≅ End(Rⁿ)` is
Dedekind finite). -/
theorem hasFiniteUniformDimension_pi_fin_and_udim (h : HasFiniteUniformDimension R M) (k
    : ℕ) :
    HasFiniteUniformDimension R (Fin k → M) ∧ udim R (Fin k → M) = k * udim R M := by
  induction k with
  | zero =>
      have : Subsingleton (Fin 0 → M) := inferInstance
      exact ⟨hasFiniteUniformDimension_of_subsingleton, by
        rw [udim_eq_zero_of_subsingleton, Nat.cast_zero, zero_mul]⟩
  | succ k ih =>
      obtain ⟨ihfin, ihdim⟩ := ih
      have e : (M × (Fin k → M)) ≃ₗ[R] (Fin (k + 1) → M) :=
        Fin.consLinearEquiv R (fun _ : Fin (k + 1) => M)
      have hprod := hasFiniteUniformDimension_prod h ihfin
      refine ⟨hasFiniteUniformDimension_congr e hprod, ?_⟩
      rw [← udim_congr e, udim_prod h ihfin, ihdim]
      push_cast
      ring

theorem hasFiniteUniformDimension_pi_fin (h : HasFiniteUniformDimension R M) (k : ℕ) :
    HasFiniteUniformDimension R (Fin k → M) := (hasFiniteUniformDimension_pi_fin_and_udim
      h k).1

theorem udim_pi_fin (h : HasFiniteUniformDimension R M) (k : ℕ) :
    udim R (Fin k → M) = k * udim R M := (hasFiniteUniformDimension_pi_fin_and_udim h k).2

end Prod

section ACC

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **ACC on closed submodules ⟹ finite uniform dimension**, the converse of
`wellFoundedGT_isClosedSubmodule` (`DartLean/Slop/ChainConditions/UniformDimension.lean`).

From an infinite independent family `f` build essential closures recursively: `D₀ = cl (f
    0)` and
`Dₙ₊₁ = cl (Dₙ ⊔ f (n+1))`.  The partial sum `f 0 ⊔ ⋯ ⊔ f n` stays essential in `Dₙ`, so `Dₙ`
misses `f (n+1)` (a nonzero intersection would meet the partial sum, contradicting
    independence);
hence `Dₙ < Dₙ₊₁`, a strictly increasing `ℕ`-chain of closed submodules. -/
theorem hasFiniteUniformDimension_of_wellFoundedGT_isClosedSubmodule
    (hacc : WellFoundedGT {N : Submodule R M // IsClosedSubmodule N}) :
    HasFiniteUniformDimension R M := by
  classical
  have := hacc
  rintro ⟨f, h0, hi⟩
  choose cl hcl hclosed using fun X : Submodule R M =>
    exists_isEssentialIn_isClosedSubmodule X
  set D : ℕ → Submodule R M :=
    fun n => Nat.rec (cl (f 0)) (fun n Dn => cl (Dn ⊔ f (n + 1))) n with hD
  have hDs : ∀ n, D (n + 1) = cl (D n ⊔ f (n + 1)) := fun _ => rfl
  set S : ℕ → Submodule R M := fun n => (Finset.range (n + 1)).sup f with hS
  have hS0 : S 0 = f 0 := by rw [hS]; simp
  have hSs : ∀ n, S (n + 1) = f (n + 1) ⊔ S n := by
    intro n
    simp only [hS]
    rw [Finset.range_add_one (n := n + 1), Finset.sup_insert]
  -- `f (n+1)` is disjoint from the partial sum `S n`
  have hindep : ∀ n, Disjoint (f (n + 1)) (S n) := by
    intro n
    refine (hi (n + 1)).mono_right ?_
    simp only [hS]
    refine Finset.sup_le fun j hj => ?_
    exact le_iSup₂ (f := fun j (_ : j ≠ n + 1) => f j) j
      (by simp only [Finset.mem_range] at hj; omega)
  -- an essential partial sum keeps `Dₙ` away from the next member
  have hdisj : ∀ n, IsEssentialIn (S n) (D n) → Disjoint (D n) (f (n + 1)) := by
    intro n hess
    rw [disjoint_iff]
    by_contra hne
    refine hess.2 (D n ⊓ f (n + 1)) inf_le_left hne (le_bot_iff.mp ?_)
    calc S n ⊓ (D n ⊓ f (n + 1)) ≤ f (n + 1) ⊓ S n :=
          le_inf (inf_le_right.trans inf_le_right) inf_le_left
      _ ≤ ⊥ := (disjoint_iff.mp (hindep n)).le
  have hmain : ∀ n, IsEssentialIn (S n) (D n) ∧ IsClosedSubmodule (D n) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hS0]; exact hcl (f 0), hclosed _⟩
    | succ n ih =>
        refine ⟨?_, by rw [hDs]; exact hclosed _⟩
        rw [hSs, hDs, sup_comm (f (n + 1)) (S n)]
        exact (ih.1.sup_right (hdisj n ih.1)).trans (hcl _)
  have hlt : ∀ n, D n < D (n + 1) := by
    intro n
    have hle : D n ≤ D (n + 1) := by rw [hDs]; exact le_sup_left.trans (hcl _).le
    refine lt_of_le_of_ne hle fun hcon => ?_
    have hf : f (n + 1) ≤ D (n + 1) := by rw [hDs]; exact le_sup_right.trans (hcl _).le
    refine h0 (n + 1) (le_bot_iff.mp ?_)
    have := hdisj n (hmain n).1
    rw [disjoint_iff] at this
    calc f (n + 1) ≤ D n ⊓ f (n + 1) := le_inf (hcon ▸ hf) le_rfl
      _ ≤ ⊥ := this.le
  exact not_strictMono_of_wellFoundedGT (α := {N : Submodule R M // IsClosedSubmodule N})
    (fun n => ⟨D n, (hmain n).2⟩) (strictMono_nat_of_lt_succ fun n => hlt n)

/-- **Finite uniform dimension ↔ ACC on closed (complement) submodules.**  The `→`
    direction is
`wellFoundedGT_isClosedSubmodule` in `DartLean/Slop/ChainConditions/UniformDimension.lean`. -/
theorem hasFiniteUniformDimension_iff_wellFoundedGT_isClosedSubmodule :
    HasFiniteUniformDimension R M ↔ WellFoundedGT {N : Submodule R M // IsClosedSubmodule
      N} :=
  ⟨wellFoundedGT_isClosedSubmodule,
    hasFiniteUniformDimension_of_wellFoundedGT_isClosedSubmodule⟩

/-- **A Noetherian module has finite uniform dimension.**  ACC on *all* submodules
    restricts to
ACC on the closed ones, which is
    `hasFiniteUniformDimension_of_wellFoundedGT_isClosedSubmodule`. -/
theorem hasFiniteUniformDimension_of_wellFoundedGT
    (h : WellFoundedGT (Submodule R M)) : HasFiniteUniformDimension R M :=
  have := h
  hasFiniteUniformDimension_of_wellFoundedGT_isClosedSubmodule inferInstance

/-- **A Noetherian module has finite uniform dimension**, in the `IsNoetherian` spelling.

This is the form the reduced-rank development
    (`DartLean/Slop/ChainConditions/ReducedRank.lean`)
    and the
Osofsky-Smith development (`DartLean/Slop/Injectivity/OsofskySmith.lean`) both want; it lives
    here, in the
file that owns `hasFiniteUniformDimension_of_wellFoundedGT`, so that there is exactly one
declaration of this name in the tree (two files used to declare it independently, which
    made them
un-importable together). -/
theorem hasFiniteUniformDimension_of_isNoetherian [IsNoetherian R M] :
    HasFiniteUniformDimension R M :=
  hasFiniteUniformDimension_of_wellFoundedGT (isNoetherian_iff.mp ‹_›)

end ACC

end DartLean
