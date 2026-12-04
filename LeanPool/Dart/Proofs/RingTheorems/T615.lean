/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P71.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingProperties.P77.Def
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.Modules.PrincipalProjective
public import LeanPool.Dart.Proofs.RingTheorems.T59
public import LeanPool.Dart.Proofs.RingTheorems.T61
public import TauCeti.Algebra.Module.Projective.Complement

/-! # `T615` — right serial: right nonsingular ↔ right semihereditary

DART `LOG_000615`: *"ring is serial on the right AND ring is nonsingular on the right <==> ring
is serial on the right AND ring is semihereditary on the right"* (`CITE_000726`: A. A. Tuganbaev,
*Distributive Modules and Related Topics*, Gordon and Breach (1999), 3.57, p. 89).

Side codes are all `3`, transcribed literally as `.right`.  The forward direction is
`P71_left_of_P73_left_of_P77_left` at `Rᵐᵒᵖ` (Warfield's argument as written in C. Faith,
*Algebra II: Ring Theory*, Grundlehren 191 (1976), proof of Corollary 25.3.6, p. 234; one-sided
seriality suffices).  The backward direction needs no seriality: semihereditary ⟹ Rickart
(`T59`) ⟹ nonsingular (`T61`).

Proof of the forward direction (left-handed).  Write `R = U₁ ⊕ ⋯ ⊕ Uₙ` with `Uᵢ` uniserial left
ideals and `1 = a₁ + ⋯ + aₙ`, `aᵢ ∈ Uᵢ` (so `x aᵢ = x` or `0` for `x ∈ Uⱼ`, by uniqueness of
decompositions).
* A cyclic `R z ≤ Uᵢ` is projective (`projective_span_of_mem`): the submodules `R aⱼ z` of the
  uniserial `R z` form a chain whose sum is `R z`, so `R z = R x` with `x = aⱼ z`; if some nonzero
  `k ∈ R aⱼ` killed `x`, then (uniseriality of `R aⱼ ≤ Uⱼ`) `l(x)` would be essential, so `x = 0`
  by nonsingularity.  Hence `l(x) = R(1 - aⱼ)` and `R x ≅ R aⱼ` is projective.
* A finitely generated `L ≤ Uᵢ ⊕ W` (`W` the sum of the other summands): its image `L aᵢ ≤ Uᵢ`
  is finitely generated, hence cyclic, hence projective, so `L = (section) ⊕ (L ∩ ker(·aᵢ))`,
  and `L ∩ ker(·aᵢ) ≤ W` is finitely generated; induct on the number of summands. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

namespace T615Aux

/-- Uniqueness of decompositions along `R = ⨁ fᵢ`, `1 = ∑_{i ∈ s} aᵢ`: for `x ∈ fⱼ`, right
multiplication by `aᵢ` is the projection to `fᵢ`. -/
theorem mul_eq_of_mem {ι : Type*} [DecidableEq ι] {f : ι → Ideal R} (hindep : iSupIndep f) {s :
    Finset ι}
    {a : ι → R} (ha : ∀ i, a i ∈ f i) (hsum : ∑ i ∈ s, a i = 1) {j : ι} {x : R}
    (hx : x ∈ f j) : (∀ i ∈ s, x * a i = if i = j then x else 0) ∧ (j ∉ s → x = 0) := by
  have hs : ∑ i ∈ insert j s, (if i ∈ s then x * a i else 0) = x := by
    rw [← Finset.sum_subset (Finset.subset_insert j s) (fun i _ hi => by simp [hi]),
      Finset.sum_congr rfl (g := fun i => x * a i) (fun i hi => by simp [hi]), ← Finset.mul_sum,
      hsum, mul_one]
  have key := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero f).mp hindep (insert j s)
    (fun i => (if i ∈ s then x * a i else 0) - if i = j then x else 0) (fun i _ => by
      refine Submodule.sub_mem _ ?_ ?_
      · split_ifs
        · exact (f i).smul_mem x (ha i)
        · exact (f i).zero_mem
      · split_ifs with h
        · subst h; exact hx
        · exact (f i).zero_mem) (by
      rw [Finset.sum_sub_distrib, hs, Finset.sum_ite_eq' (insert j s) j]
      simp)
  refine ⟨fun i hi => ?_, fun hj => ?_⟩
  · have := key i (Finset.mem_insert_of_mem hi)
    simpa [hi, sub_eq_zero] using this
  · have := key j (Finset.mem_insert_self j s)
    simpa [hj] using this

/-- A finitely generated submodule of a uniserial left ideal is cyclic. -/
theorem exists_eq_span_of_fg {U : Ideal R}
    (hU : ∀ J K : Ideal R, J ≤ U → K ≤ U → J ≤ K ∨ K ≤ J) (K : Ideal R) (hK : K.FG) :
    K ≤ U → ∃ z, K = Ideal.span {z} := by
  induction K, hK using Submodule.fg_induction with
  | singleton x => exact fun _ => ⟨x, rfl⟩
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    intro hle
    obtain ⟨z₁, rfl⟩ := ih₁ (le_sup_left.trans hle)
    obtain ⟨z₂, rfl⟩ := ih₂ (le_sup_right.trans hle)
    rcases hU _ _ (le_sup_left.trans hle) (le_sup_right.trans hle) with h | h
    · exact ⟨z₂, sup_eq_right.mpr h⟩
    · exact ⟨z₁, sup_eq_left.mpr h⟩

/-- A pairwise comparable finite family of ideals has a largest member. -/
theorem exists_max_of_chain {ι : Type*} (g : ι → Ideal R) (s : Finset ι) (hs : s.Nonempty)
    (hc : ∀ i ∈ s, ∀ k ∈ s, g i ≤ g k ∨ g k ≤ g i) : ∃ j ∈ s, ∀ k ∈ s, g k ≤ g j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨i, by simp, by simp⟩
    obtain ⟨j, hj, hjmax⟩ := ih hne fun a ha b hb =>
      hc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    rcases hc i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) with h | h
    · refine ⟨j, Finset.mem_insert_of_mem hj, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact h
      · exact hjmax k hk
    · refine ⟨i, Finset.mem_insert_self i s, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · exact (hjmax k hk).trans h

/-- The nonsingularity step: if `e` is idempotent with `R e` uniserial, `x = e z ≠ 0`, then no
nonzero element of `R e` kills `x`. -/
theorem eq_zero_of_mul_eq_zero (hns : IsLeftNonsingular R) {U : Ideal R}
    (hU : ∀ J K : Ideal R, J ≤ U → K ≤ U → J ≤ K ∨ K ≤ J) {e z k : R} (heU : e ∈ U)
    (he : IsIdempotentElem e) (hx : e * z ≠ 0) (hk : k * e = k) (hkx : k * (e * z) = 0) :
    k = 0 := by
  by_contra hk0
  refine hx (hns _ fun N hN hbot => ?_)
  obtain ⟨n, hnN, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  -- produce a nonzero `m ∈ N` with `m * (e * z) = 0`
  suffices ∃ m ∈ N, m ≠ 0 ∧ m * (e * z) = 0 by
    obtain ⟨m, hmN, hm0, hmx⟩ := this
    have : m ∈ leftAnnihilator {e * z} ⊓ N := ⟨mem_leftAnnihilator_singleton.mpr hmx, hmN⟩
    rw [hbot, Submodule.mem_bot] at this
    exact hm0 this
  have hez : ∀ y : R, y * (e * z) = y * e * (e * z) := fun y => by
    rw [mul_assoc y e, ← mul_assoc e e, he.eq]
  by_cases hne : n * e = 0
  · exact ⟨n, hnN, hn0, by rw [hez, hne, zero_mul]⟩
  have hkU : k ∈ U := hk ▸ U.smul_mem k heU
  have hneU : n * e ∈ U := U.smul_mem n heU
  rcases hU (Ideal.span {k}) (Ideal.span {n * e})
      ((Ideal.span_singleton_le_iff_mem _).mpr hkU)
      ((Ideal.span_singleton_le_iff_mem _).mpr hneU) with h | h
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      ((Ideal.span_singleton_le_iff_mem _).mp h)
    refine ⟨r * n, N.smul_mem r hnN, fun h0 => hk0 ?_, ?_⟩
    · rw [← hr, ← mul_assoc, h0, zero_mul]
    · rw [hez, mul_assoc r n e, hr, hkx]
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      ((Ideal.span_singleton_le_iff_mem _).mp h)
    exact ⟨n, hnN, hn0, by rw [hez, ← hr, mul_assoc, hkx, mul_zero]⟩

end T615Aux

open T615Aux

/-- Left nonsingular ∧ left serial ⟹ left semihereditary (the left form of `T615`'s forward
direction). -/
theorem P71_left_of_P73_left_of_P77_left : P73.left R ∧ P77.left R → P71.left R := by
  classical
  rintro ⟨hns, ι, f, hindep, hsup, hchain⟩
  obtain ⟨s, a, ha, -, hsum⟩ := exists_idempotents_of_iSupIndep hindep hsup
  have hdec : ∀ {j : ι} {x : R}, x ∈ f j →
      (∀ i ∈ s, x * a i = if i = j then x else 0) ∧ (j ∉ s → x = 0) :=
    fun hx => mul_eq_of_mem hindep ha hsum hx
  have hidem : ∀ j ∈ s, IsIdempotentElem (a j) := fun j hj => by
    have := (hdec (ha j)).1 j hj
    exact (by simpa using this : a j * a j = a j)
  -- cyclic submodules of a summand are projective
  have hcyc : ∀ (i : ι) (z : R), z ∈ f i → Module.Projective R (Ideal.span {z}) := by
    intro i z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine projective_span_singleton_of_ker_eq_span (e := 1) IsIdempotentElem.one ?_
      ext y; simp
    have hsne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | h
      · rw [Finset.sum_empty] at hsum
        exact absurd (by rw [← mul_one z, ← hsum, mul_zero]) hz0
      · exact h
    have hle : ∀ k, Ideal.span {a k * z} ≤ f i := fun k =>
      (Ideal.span_singleton_le_iff_mem _).mpr ((f i).smul_mem (a k) hz)
    obtain ⟨j, hj, hjmax⟩ := exists_max_of_chain (fun k => Ideal.span {a k * z}) s hsne
      fun k _ l _ => hchain i _ _ (hle k) (hle l)
    have hspan : Ideal.span {z} = Ideal.span {a j * z} := by
      refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      have hz' : z = ∑ k ∈ s, a k * z := by rw [← Finset.sum_mul, hsum, one_mul]
      have hmem : ∑ k ∈ s, a k * z ∈ Ideal.span {a j * z} :=
        Ideal.sum_mem _ fun k hk => hjmax k hk (Ideal.subset_span rfl)
      rwa [← hz'] at hmem
    have hx0 : a j * z ≠ 0 := fun h => hz0 (by
      have : z ∈ Ideal.span {a j * z} := hspan ▸ Ideal.subset_span rfl
      rwa [h, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this)
    rw [hspan]
    refine projective_span_singleton_of_ker_eq_span (hidem j hj).one_sub ?_
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mulRight_apply, Ideal.mem_span_singleton']
    constructor
    · intro hy
      have hk0 := eq_zero_of_mul_eq_zero hns (hchain j) (ha j) (hidem j hj) hx0
        (k := y * a j) (by rw [mul_assoc, (hidem j hj).eq])
        (by rw [mul_assoc, ← mul_assoc (a j), (hidem j hj).eq]; exact hy)
      exact ⟨y, by rw [mul_sub, mul_one, hk0, sub_zero]⟩
    · rintro ⟨r, rfl⟩
      rw [mul_assoc, sub_mul, one_mul, ← mul_assoc, (hidem j hj).eq, sub_self, mul_zero]
  -- the induction on the number of summands
  have hmain : ∀ S : Finset ι, S ⊆ s → ∀ L : Ideal R, L.FG → L ≤ ⨆ i ∈ S, f i →
      Module.Projective R L := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ L _ hL
      have : L = ⊥ := by simpa using hL
      subst this
      exact Module.Projective.of_isCompl isCompl_bot_top
    | insert i S hiS ih =>
      intro hsub L hLfg hL
      have his : i ∈ s := hsub (Finset.mem_insert_self _ _)
      set π := LinearMap.mulRight R (a i) with hπ
      have hWker : (⨆ j ∈ S, f j) ≤ LinearMap.ker π := iSup₂_le fun j hj x hx => by
        have := (hdec hx).1 i his
        have hij : i ≠ j := fun h => hiS (by rw [h]; exact hj)
        simp only [hij, ite_false] at this
        exact LinearMap.mem_ker.mpr this
      -- the image `L aᵢ` is cyclic, hence projective
      set K : Ideal R := Submodule.map π L with hK
      have hKfi : K ≤ f i := Submodule.map_le_iff_le_comap.mpr fun y _ =>
        Submodule.mem_comap.mpr ((f i).smul_mem y (ha i))
      obtain ⟨z, hz⟩ := exists_eq_span_of_fg (hchain i) K (Submodule.FG.map π hLfg) hKfi
      have hzf : z ∈ f i := hKfi (hz ▸ Ideal.subset_span rfl)
      have : Module.Projective R K := hz ▸ hcyc i z hzf
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (π.submoduleMap L) LinearMap.id
        (LinearMap.submoduleMap_surjective π L)
      have hπσ : ∀ k : K, π (σ k : R) = (k : R) := fun k =>
        congrArg Subtype.val (LinearMap.congr_fun hσ k)
      set τ : K →ₗ[R] R := L.subtype ∘ₗ σ with hτ
      have hτinj : Function.Injective τ := fun k₁ k₂ h => Subtype.ext (by
        rw [← hπσ k₁, ← hπσ k₂]; exact congrArg π h)
      have hτL : ∀ k, τ k ∈ L := fun k => (σ k).property
      set g : L →ₗ[R] R := L.subtype - τ ∘ₗ π.submoduleMap L with hg
      set Q : Ideal R := LinearMap.range g with hQ
      have hgQ : ∀ y : L, π (g y) = 0 := fun y => by
        simp only [hg, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hτ]
        rw [show π ((L.subtype) (σ ((π.submoduleMap L) y))) = _ from hπσ _]
        simp [LinearMap.submoduleMap]
      have hQL : Q ≤ L := by
        rintro _ ⟨y, rfl⟩
        exact L.sub_mem y.property (hτL _)
      have hQfg : Q.FG := by
        have : Module.Finite R L := Module.Finite.iff_fg.mpr hLfg
        rw [hQ, LinearMap.range_eq_map]
        exact Submodule.FG.map g Module.Finite.fg_top
      have hQle : Q ≤ ⨆ j ∈ S, f j := by
        rintro _ ⟨y, rfl⟩
        have hyL : g y ∈ L := hQL ⟨y, rfl⟩
        have hy := hL hyL
        rw [Finset.iSup_insert] at hy
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hy
        have hu' : u * a i = u := by
          have := (hdec hu).1 i his
          simpa using this
        have hw' : w * a i = 0 := hWker hw
        have h0 := hgQ y
        rw [← huw, hπ, LinearMap.mulRight_apply, add_mul, hu', hw', add_zero] at h0
        rw [← huw, h0, zero_add]
        exact hw
      have hQproj : Module.Projective R Q :=
        ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) Q hQfg hQle
      have hPproj : Module.Projective R (LinearMap.range τ) :=
        Module.Projective.of_equiv (LinearEquiv.ofInjective τ hτinj)
      refine projective_of_sup_of_inf_eq_bot (P := LinearMap.range τ) (Q := Q) ?_ ?_
      · refine le_antisymm (sup_le ?_ hQL) fun y hy => ?_
        · rintro _ ⟨k, rfl⟩; exact hτL k
        · have : y = τ (π.submoduleMap L ⟨y, hy⟩) + g ⟨y, hy⟩ := by
            simp [hg]
          rw [this]
          exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
      · refine eq_bot_iff.mpr fun y ⟨⟨k, hk⟩, hyQ⟩ => ?_
        obtain ⟨y', rfl⟩ := hyQ
        have h1 := hgQ y'
        rw [← hk] at h1
        have h2 : (k : R) = 0 := by rw [← hπσ k]; exact h1
        rw [Submodule.mem_bot, ← hk, show k = 0 from Subtype.ext h2, map_zero]
  intro L hL
  refine hmain s subset_rfl L hL ?_
  have h1 : (1 : R) ∈ ⨆ i ∈ s, f i := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun i hi => (le_biSup f hi) (ha i)
  rw [(Ideal.eq_top_iff_one _).mpr h1]
  exact le_top

/-- DART `LOG_000615`: *right serial ∧ right nonsingular ↔ right serial ∧ right semihereditary*. -/
@[dart_ring_theorem]
theorem T615 : P77.right R ∧ P73.right R ↔ P77.right R ∧ P71.right R :=
  ⟨fun ⟨h77, h73⟩ => ⟨h77, P71_left_of_P73_left_of_P77_left (R := Rᵐᵒᵖ) ⟨h73, h77⟩⟩,
    fun ⟨h77, h71⟩ => ⟨h77, T61 (R := Rᵐᵒᵖ) (T59 (R := Rᵐᵒᵖ) h71)⟩⟩

end DartLean
