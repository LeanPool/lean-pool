/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Length
public import LeanPool.Dart.Proofs.ChainConditions.BassTheoremP

/-!
# Jonah's theorem: a left perfect ring has ACC on principal left ideals

D. Jonah, *Rings with the minimum condition for principal right ideals have the maximum condition
for principal left ideals*, Math. Z. **113** (1970), 106–112.  By Bass's Theorem P the minimum
condition on principal **right** ideals is exactly *left* perfectness (`R ⧸ J(R)` semisimple and
`J(R)` left T-nilpotent, i.e. index-order products `r₀r₁⋯rₙ` vanish), so in this repo's
left-handed convention Jonah's theorem reads

  `IsLeftPerfectRing R → WellFoundedGT {I : Ideal R // I.IsPrincipal}`

(`Ideal R = Submodule R R` is a *left* ideal).  Note the pairing: left perfect gives ACC on
principal **left** ideals.  The crossed statement "left perfect ⟹ ACC on principal *right*
ideals" is **false**; see `T162_crossed_is_false` in `DartLean/Slop/RingTheorems/T162.lean`.

The proof given here is the short modern one.  Let `M = ⨆ₙ Iₙ` be the union of an ascending chain
of principal left ideals `Iₙ = R aₙ` and let `J = J(R)`.

* In `R ⧸ J • M` the images `c n` of `Iₙ` are *cyclic* modules annihilated by `J`, hence quotients
  of `R ⧸ J`, hence of length at most `length R (R ⧸ J) < ∞` (`R ⧸ J` is semisimple and cyclic).
  A bounded ascending chain of finite lengths stabilizes, so `c m = c N` for `m ≥ N`
  (`exists_forall_eq_of_length_le`).
* Hence `M = R a_N ⊔ J • M`, and Nakayama's lemma for a left T-nilpotent ideal — valid for
  *arbitrary*, not necessarily finitely generated, modules (`smul_top_ne_top_of_isLeftTNilpotent`)
  — upgrades this to `M = R a_N` (`eq_of_le_sup_smul`).

The orientation of that last step is the whole story: for right ideals one would need Nakayama for
*right* modules, i.e. *right* T-nilpotence, which a left perfect ring need not have.
-/

@[expose] public section



namespace DartLean

universe u v

variable {R : Type u} [Ring R]

section Chain

variable {X : Type v} [AddCommGroup X] [Module R X]

/-- An ascending chain of submodules whose lengths are bounded by a fixed natural number
stabilizes. -/
theorem exists_forall_eq_of_length_le (c : ℕ →o Submodule R X) (B : ℕ)
    (hB : ∀ n, Module.length R (c n) ≤ (B : ℕ∞)) :
    ∃ N, ∀ m, N ≤ m → c m = c N := by
  have hne : ∀ n, Module.length R (c n) ≠ ⊤ := fun n =>
    ((hB n).trans_lt (by exact_mod_cast ENat.natCast_lt_top B)).ne
  set g : ℕ → ℕ := fun n => (Module.length R (c n)).toNat with hgdef
  have hg : ∀ n, (g n : ℕ∞) = Module.length R (c n) := fun n => ENat.natCast_toNat (hne n)
  have hmono : Monotone g := by
    intro n m hnm
    have := Module.length_le_of_injective (Submodule.inclusion (c.monotone hnm))
      (Submodule.inclusion_injective _)
    rw [← hg n, ← hg m] at this
    exact_mod_cast this
  have hbdd : ∀ n, g n ≤ B := by
    intro n
    have := hB n
    rw [← hg n] at this
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, g n ≤ g N := by
    have h1 : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
    have h2 : BddAbove (Set.range g) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
    obtain ⟨N, hN⟩ := Nat.sSup_mem h1 h2
    exact ⟨N, fun n => hN ▸ le_csSup h2 ⟨n, rfl⟩⟩
  refine ⟨N, fun m hm => ?_⟩
  have hle : c N ≤ c m := c.monotone hm
  have hlen : Module.length R (c N) = Module.length R (c m) := by
    rw [← hg N, ← hg m]
    exact_mod_cast le_antisymm (hmono hm) (hN m)
  -- inside `c m`, the submodule corresponding to `c N` has full length, hence is everything
  have hfin : IsFiniteLength R (c m) := Module.length_ne_top_iff.mp (hne m)
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hfin
  obtain ⟨hnoeth, hart⟩ := hfin
  set p : Submodule R (c m) := Submodule.comap (c m).subtype (c N) with hp
  have hpeq : Module.length R p = Module.length R (c m) := by
    rw [(Submodule.comapSubtypeEquivOfLe hle).length_eq, hlen]
  have hptop : p = ⊤ := by
    by_contra hcon
    exact absurd hpeq (Submodule.length_lt hcon).ne
  refine le_antisymm ?_ hle
  rwa [hp, Submodule.comap_subtype_eq_top] at hptop

end Chain

section Nakayama

variable {X : Type v} [AddCommGroup X] [Module R X]

/-- **Nakayama for a left T-nilpotent ideal, submodule form.** If `N ≤ M` and
`M ≤ N ⊔ J • M` with `J` left T-nilpotent, then `M = N` — no finite generation needed. -/
theorem eq_of_le_sup_smul {J : Ideal R} (hT : IsLeftTNilpotent J) {M N : Submodule R X}
    (hNM : N ≤ M) (h : M ≤ N ⊔ J • M) : M = N := by
  refine le_antisymm ?_ hNM
  set P : Submodule R M := Submodule.comap M.subtype N with hP
  by_contra hcon
  have hPtop : P ≠ ⊤ := by
    rw [hP, Ne, Submodule.comap_subtype_eq_top]
    exact hcon
  have hnt : Nontrivial (M ⧸ P) := Submodule.Quotient.nontrivial_iff.mpr hPtop
  refine smul_top_ne_top_of_isLeftTNilpotent hT (M := M ⧸ P) ?_
  -- `J • ⊤ = ⊤` in `M ⧸ P`
  have hsub : ∀ z ∈ J • M, ∀ hz : z ∈ M, (⟨z, hz⟩ : M) ∈ J • (⊤ : Submodule R M) := by
    intro z hz hzM
    have hmap : Submodule.map M.subtype (J • (⊤ : Submodule R M)) = J • M := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rw [← hmap] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have : (⟨z, hzM⟩ : M) = w := Subtype.ext hwz.symm
    rw [this]
    exact hw
  refine top_le_iff.mp fun q _ => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective P q
  obtain ⟨n, hn, z, hz, hnz⟩ := Submodule.mem_sup.mp (h y.property)
  have hnM : n ∈ M := hNM hn
  have hzM : z ∈ M := by
    have : (n : X) + z = y := hnz
    have hy : (y : X) ∈ M := y.property
    have : z = (y : X) - n := by rw [← hnz]; abel
    rw [this]
    exact Submodule.sub_mem _ hy hnM
  have hy : y = (⟨n, hnM⟩ : M) + ⟨z, hzM⟩ := by
    apply Subtype.ext
    simpa using hnz.symm
  have h1 : P.mkQ ⟨n, hnM⟩ = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hn
  have h2 : P.mkQ ⟨z, hzM⟩ ∈ J • (⊤ : Submodule R (M ⧸ P)) := by
    have : Submodule.map P.mkQ (J • (⊤ : Submodule R M)) = J • (⊤ : Submodule R (M ⧸ P)) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [← this]
    exact Submodule.mem_map_of_mem (hsub z hz hzM)
  rw [hy, map_add, h1, zero_add]
  exact h2

end Nakayama

section Length

/-- A cyclic module annihilated by `J` is a quotient of `R ⧸ J`, so its length is at most
`length R (R ⧸ J)`. -/
theorem length_span_singleton_le {X : Type v} [AddCommGroup X] [Module R X] (J : Submodule R R)
    {x : X} (hx : ∀ j ∈ J, j • x = 0) :
    Module.length R (R ∙ x) ≤ Module.length R (R ⧸ J) := by
  have hker : J ≤ LinearMap.ker (LinearMap.toSpanSingleton R X x) := by
    intro j hj
    simpa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] using hx j hj
  set g : (R ⧸ J) →ₗ[R] X := J.liftQ (LinearMap.toSpanSingleton R X x) hker with hg
  have hrange : LinearMap.range g = R ∙ x := by
    rw [hg, Submodule.range_liftQ, ← LinearMap.span_singleton_eq_range]
  have := Module.length_le_of_surjective g.rangeRestrict (LinearMap.surjective_rangeRestrict g)
  rwa [hrange] at this

/-- The Jacobson radical, as a submodule, is `J • ⊤`. -/
theorem jacobson_smul_top_eq (J : Ideal R) [J.IsTwoSided] :
    J • (⊤ : Submodule R R) = J := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr n _ => ?_) fun x hx => ?_
  · simpa using J.mul_mem_right n hr
  · simpa using Submodule.smul_mem_smul hx (Submodule.mem_top (R := R) (x := (1 : R)))

/-- If `R ⧸ J(R)` is semisimple then `R ⧸ J(R) • ⊤` has finite length as an `R`-module: it is a
cyclic semisimple module. -/
theorem length_quotient_jacobson_smul_top_ne_top
    (h : IsSemisimpleRing (R ⧸ Ring.jacobson R)) :
    Module.length R (R ⧸ (Ring.jacobson R • (⊤ : Submodule R R))) ≠ ⊤ := by
  have hss : IsSemisimpleModule R (R ⧸ (Ring.jacobson R • (⊤ : Submodule R R))) :=
    isSemisimpleModule_quotient_jacobson_smul_top h R
  have hfin : Module.Finite R (R ⧸ (Ring.jacobson R • (⊤ : Submodule R R))) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact Module.length_ne_top

end Length

/-- **Jonah's theorem**, left-handed form: a left perfect ring satisfies the ascending chain
condition on principal *left* ideals.

D. Jonah, Math. Z. **113** (1970), 106–112 (the minimum condition on principal right ideals is
left perfectness, by Bass's Theorem P; see `IsLeftPerfectRing.isDCCPrincipalRight` in
`DartLean/Slop/ChainConditions/BassTheoremP.lean`).

The *crossed* statement — left perfect ⟹ ACC on principal **right** ideals — is false; see
`T162_crossed_is_false` in `DartLean/Slop/RingTheorems/T162.lean`. -/
theorem IsLeftPerfectRing.wellFoundedGT_isPrincipal (h : IsLeftPerfectRing R) :
    WellFoundedGT {I : Ideal R // I.IsPrincipal} := by
  obtain ⟨hss, hT⟩ := h
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  set J : Ideal R := Ring.jacobson R with hJ
  set I : ℕ → Ideal R := fun n => (a n).val with hI
  have hImono : Monotone I := fun n m hnm => a.monotone hnm
  set M : Ideal R := ⨆ n, I n with hM
  have hIM : ∀ n, I n ≤ M := fun n => le_iSup I n
  set K : Ideal R := J • M with hK
  have hKM : K ≤ M := by
    rw [hK]
    exact Submodule.smul_le_right
  -- the chain of images in `R ⧸ K`
  set c : ℕ →o Submodule R (R ⧸ K) :=
    ⟨fun n => Submodule.map K.mkQ (I n), fun n m hnm => Submodule.map_mono (hImono hnm)⟩ with hc
  -- each `c n` is cyclic and killed by `J`
  have hcyc : ∀ n, ∃ z : R ⧸ K, c n = R ∙ z ∧ ∀ j ∈ J, j • z = 0 := by
    intro n
    obtain ⟨x, hx⟩ := (a n).property
    refine ⟨K.mkQ x, ?_, ?_⟩
    · change Submodule.map K.mkQ (I n) = _
      rw [hI]
      simp only
      rw [hx, Submodule.map_span, Set.image_singleton]
    · intro j hj
      have hxM : x ∈ M := by
        refine hIM n ?_
        rw [hI]
        simp only
        rw [hx]
        exact Submodule.mem_span_singleton_self x
      have : j * x ∈ K := by
        rw [hK]
        exact Submodule.smul_mem_smul hj hxM
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact this
  -- lengths are bounded by that of `R ⧸ J`
  have hJtop : J • (⊤ : Submodule R R) = J := jacobson_smul_top_eq J
  set B : ℕ := (Module.length R (R ⧸ (J • (⊤ : Submodule R R)))).toNat with hB
  have hBcoe : (B : ℕ∞) = Module.length R (R ⧸ (J • (⊤ : Submodule R R))) :=
    ENat.natCast_toNat (length_quotient_jacobson_smul_top_ne_top hss)
  have hbound : ∀ n, Module.length R (c n) ≤ (B : ℕ∞) := by
    intro n
    obtain ⟨z, hz, hzJ⟩ := hcyc n
    rw [hz, hBcoe]
    exact length_span_singleton_le _ (fun j hj => hzJ j (hJtop ▸ hj))
  obtain ⟨N, hN⟩ := exists_forall_eq_of_length_le c B hbound
  -- the chain of images has already reached its supremum at `N`
  have hsup : (⨆ n, c n) = c N := by
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup c N)
    rcases le_total n N with hn | hn
    · exact c.monotone hn
    · exact (hN n hn).le
  have hmapM : Submodule.map K.mkQ M = Submodule.map K.mkQ (I N) := by
    rw [hM, Submodule.map_iSup]
    exact hsup
  -- pull back along `K.mkQ`
  have hMsup : M = I N ⊔ K := by
    have := congrArg (Submodule.comap K.mkQ) hmapM
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at this
    rw [sup_eq_right.mpr hKM] at this
    rw [this, sup_comm]
  -- Nakayama
  have hfinal : M = I N := eq_of_le_sup_smul hT (hIM N) hMsup.le
  exact ⟨N, fun m hm => Subtype.ext (le_antisymm (hImono hm) ((hIM m).trans_eq hfinal))⟩

end DartLean
