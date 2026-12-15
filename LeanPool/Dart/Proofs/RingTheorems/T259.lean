/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.RingProperties.P77.Def
public import LeanPool.Dart.Proofs.RingTheorems.T258

/-! # Database of Ring Theory logic entry 000259 -/

@[expose] public section

universe u

namespace DartLean

open IsArtinianRing

section Helper

variable {R : Type u} [CommRing R] [IsArtinianRing R] [IsPrincipalIdealRing R]

/-- **A commutative Artinian principal ideal ring is serial.**

The decomposition is the classical one: with `m₁, …, m_k` the (finitely many) maximal ideals of
`R` and `N` an exponent with `nilradical R ^ N = ⊥`, the ideals `aᵢ := mᵢ ^ N` are pairwise
coprime with `⨅ᵢ aᵢ = ⊥`, and the summands are `fᵢ := ⨅_{j ≠ i} aⱼ`.

* `fᵢ ⊓ aᵢ = ⊥` because `fᵢ ⊓ aᵢ ≤ ⨅ⱼ aⱼ = ⊥`;
* `fᵢ ⊔ aᵢ = ⊤` by pairwise coprimality (`Ideal.isCoprime_biInf`);
* independence follows since `⨆_{j ≠ i} fⱼ ≤ aᵢ`;
* `⨆ᵢ fᵢ = ⊤` since a proper `⨆ᵢ fᵢ` would sit inside some maximal `m = m_k`, but then
  `⊤ = f_k ⊔ a_k ≤ m`;
* uniseriality of `fᵢ`: `R ⧸ aᵢ` is a *local* principal ideal ring (every maximal ideal of
  `R ⧸ aᵢ` pulls back to a maximal ideal of `R` containing `mᵢ ^ N`, hence to `mᵢ`), so its
  ideals form a chain by `T258`. Ideals `J, K ≤ fᵢ` are then compared through their images in
  `R ⧸ aᵢ`, and modularity of the ideal lattice turns `J ⊔ aᵢ ≤ K ⊔ aᵢ` back into `J ≤ K`, using
  `aᵢ ⊓ fᵢ = ⊥`. -/
theorem exists_serial_decomposition_of_isArtinianRing_of_isPrincipalIdealRing :
    ∃ (ι : Type u) (f : ι → Ideal R),
      iSupIndep f ∧ (⨆ i, f i) = ⊤ ∧
        ∀ (i : ι) (J K : Ideal R), J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J := by
  classical
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  -- Use `N = n + 1` so that `N ≠ 0`, which makes `mᵢ ^ N ≤ mᵢ` and keeps `R ⧸ mᵢ ^ N` nontrivial.
  set N := n + 1 with hNdef
  have hNne : N ≠ 0 := by omega
  have hnilN : nilradical R ^ N = ⊥ := by
    rw [hNdef, pow_succ]
    rw [show nilradical R ^ n = ⊥ from hn]
    simp
  set a : MaximalSpectrum R → Ideal R := fun I => I.asIdeal ^ N with hadef
  have haleI : ∀ I : MaximalSpectrum R, a I ≤ I.asIdeal := fun I => Ideal.pow_le_self hNne
  have hinf : (⨅ I, a I) = ⊥ := by
    rw [← IsArtinianRing.nilradical_pow_eq_iInf R N]
    exact hnilN
  set f : MaximalSpectrum R → Ideal R :=
    fun I => ⨅ J ∈ Finset.univ.erase I, a J with hfdef
  have hfle : ∀ {I J : MaximalSpectrum R}, J ≠ I → f I ≤ a J := by
    intro I J hne
    exact iInf₂_le J (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ J⟩)
  have hdisj : ∀ I : MaximalSpectrum R, f I ⊓ a I = ⊥ := by
    intro I
    refine le_antisymm ?_ bot_le
    rw [← hinf]
    refine le_iInf fun K => ?_
    by_cases h : K = I
    · subst h; exact inf_le_right
    · exact le_trans inf_le_left (hfle h)
  have hsup : ∀ I : MaximalSpectrum R, f I ⊔ a I = ⊤ := by
    intro I
    have hcop : IsCoprime (a I) (f I) := by
      refine Ideal.isCoprime_biInf ?_
      intro J hJ
      exact IsCoprime.pow (MaximalSpectrum.isCoprime_of_ne (Ne.symm (Finset.mem_erase.mp hJ).1))
    have := hcop.sup_eq
    rwa [sup_comm] at this
  refine ⟨MaximalSpectrum R, f, ?_, ?_, ?_⟩
  · -- independence
    intro I
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    have hle : (⨆ J, ⨆ (_ : J ≠ I), f J) ≤ a I := by
      refine iSup₂_le fun J hJ => hfle (Ne.symm hJ)
    calc f I ⊓ (⨆ J, ⨆ (_ : J ≠ I), f J) ≤ f I ⊓ a I := inf_le_inf_left _ hle
      _ = ⊥ := hdisj I
  · -- the summands span `R`
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : f ⟨m, hm⟩ ⊔ a ⟨m, hm⟩ ≤ m :=
      sup_le ((le_iSup f ⟨m, hm⟩).trans hle) (haleI ⟨m, hm⟩)
    rw [hsup] at this
    exact hm.ne_top (top_le_iff.mp this)
  · -- each summand is uniserial
    intro I J K hJ hK
    have hqsurj : Function.Surjective (Ideal.Quotient.mk (a I)) := Ideal.Quotient.mk_surjective
    have haItop : a I ≠ ⊤ := by
      intro h
      exact I.isMaximal.ne_top (top_le_iff.mp (h ▸ haleI I))
    have : Nontrivial (R ⧸ a I) := Ideal.Quotient.nontrivial_iff.mpr haItop
    have : IsPrincipalIdealRing (R ⧸ a I) :=
      IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (a I)) hqsurj
    have : IsArtinianRing (R ⧸ a I) := hqsurj.isArtinianRing
    -- every maximal ideal of `R ⧸ a I` pulls back to `I.asIdeal`
    have key : ∀ S : Ideal (R ⧸ a I), S.IsMaximal → Ideal.comap (Ideal.Quotient.mk (a I)) S =
        I.asIdeal := by
      intro S hS
      have := hS
      have hmax : (Ideal.comap (Ideal.Quotient.mk (a I)) S).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ hqsurj
      have := hmax.isPrime
      have hkerle : a I ≤ Ideal.comap (Ideal.Quotient.mk (a I)) S := by
        intro x hx
        have hx0 : (Ideal.Quotient.mk (a I)) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
        rw [Ideal.mem_comap, hx0]
        exact S.zero_mem
      have hIle : I.asIdeal ≤ Ideal.comap (Ideal.Quotient.mk (a I)) S :=
        (Ideal.IsPrime.pow_le_iff hNne).mp hkerle
      exact (I.isMaximal.eq_of_le hmax.ne_top hIle).symm
    have : IsLocalRing (R ⧸ a I) := by
      refine IsLocalRing.of_unique_max_ideal ?_
      obtain ⟨P, hP, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (R ⧸ a I)) bot_ne_top
      refine ⟨P, hP, fun Q hQ => ?_⟩
      exact Ideal.comap_injective_of_surjective _ hqsurj ((key Q hQ).trans (key P hP).symm)
    have hchain : ∀ X Y : Ideal (R ⧸ a I), X ≤ Y ∨ Y ≤ X :=
      T258 (R := R ⧸ a I) ⟨‹IsLocalRing (R ⧸ a I)›, ‹IsPrincipalIdealRing (R ⧸ a I)›,
        (inferInstance : IsSemiprimaryRing (R ⧸ a I))⟩
    have transport : ∀ X Y : Ideal R, X ≤ f I → Y ≤ f I →
        Ideal.map (Ideal.Quotient.mk (a I)) X ≤ Ideal.map (Ideal.Quotient.mk (a I)) Y → X ≤ Y := by
      intro X Y hX hY hmap
      have h2 : X ⊔ a I ≤ Y ⊔ a I := by
        have := Ideal.comap_mono (f := Ideal.Quotient.mk (a I)) hmap
        rwa [Ideal.comap_map_of_surjective _ hqsurj, Ideal.comap_map_of_surjective _ hqsurj,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
      calc X ≤ (Y ⊔ a I) ⊓ f I := le_inf (le_sup_left.trans h2) hX
        _ = Y ⊔ a I ⊓ f I := sup_inf_assoc_of_le _ hY
        _ = Y := by rw [inf_comm, hdisj I, sup_bot_eq]
    rcases hchain (Ideal.map (Ideal.Quotient.mk (a I)) J)
        (Ideal.map (Ideal.Quotient.mk (a I)) K) with h | h
    · exact Or.inl (transport J K hJ hK h)
    · exact Or.inr (transport K J hK hJ h)

end Helper

variable {R : Type u} [Ring R]

/-- Left-handed half of `T259`: a commutative, semiprimary principal ideal ring is left serial.

A principal ideal ring is Noetherian, so Hopkins–Levitzki
(`IsSemiprimaryRing.isNoetherian_iff_isArtinian`) upgrades semiprimary to Artinian, and
`exists_serial_decomposition_of_isArtinianRing_of_isPrincipalIdealRing` supplies the
decomposition into uniserial ideals. -/
theorem T259_left : P1 R ∧ P66.left R ∧ P20 R → P77.left R := by
  rintro ⟨hcomm, hpir, hsemi⟩
  have hcomm' : IsMulCommutative R := hcomm
  have hpir' : IsPrincipalIdealRing R := hpir
  have hsp : IsSemiprimaryRing R := hsemi
  let : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := inferInstance
  have : IsArtinianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp ‹_›
  dsimp [P77, RingProperty.left]
  exact exists_serial_decomposition_of_isArtinianRing_of_isPrincipalIdealRing (R := R)

/-- DART `LOG_000259`: "ring is commutative AND ring is principal ideal ring on the right AND
ring is semiprimary ===> ring is serial on the left and right".

`PROP_000066` (principal ideal ring) carries side code 3 and `PROP_000077` (serial) side code 1
("left and right"), so the conclusion is `P77.left R ∧ P77.right R`. `P1` forces
commutativity, so
the sided hypothesis and the right-handed half of the conclusion are both equivalent to their
left-handed mirrors (`RingProperty.left_iff_right_of_isMulCommutative`); all the content is in
`T259_left`.

The `semiprimary`
hypothesis is not redundant: it is used (via Hopkins–Levitzki, on the Noetherianity a principal
ideal ring already supplies) to produce `IsArtinianRing R`, and *some* chain condition really is
required — `ℤ` is a commutative principal ideal ring whose ideals `(2)` and `(3)` are
incomparable inside the only possible summand `⊤`, so `ℤ` is not serial. Over a principal ideal
ring `semiprimary` and `Artinian` are in fact equivalent (Hopkins–Levitzki in one direction,
`IsArtinianRing.instIsSemiprimaryRing` in the other), so the hypothesis is sharp as stated. -/
@[dart_ring_theorem]
theorem T259 : P1 R ∧ P66.left R ∧ P20 R → P77.left R ∧ P77.right R :=
  fun h => ⟨T259_left h, RingProperty.right_of_isMulCommutative h.1 (T259_left h)⟩

end DartLean
