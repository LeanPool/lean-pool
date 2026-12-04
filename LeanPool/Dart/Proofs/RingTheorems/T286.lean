/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P122.Def
public import LeanPool.Dart.Proofs.RingProperties.P130.Def

/-! ## Krull ⟹ Mori

The proof of `LOG_000286` needs far less than the classical divisor theory of a Krull domain:
no valuations `v_P`, no divisor group, no approximation theorem. Two of DART's three Krull
conditions do all the work, and the third is used only through "`R_P` is Noetherian":

* **(int)** `R = ⋂_{P ∈ X¹} R_P` (`IsKrullDomainPred`'s second clause) gives, for a *divisorial*
  ideal `I`, the local-to-global membership test
  `(∀ P ∈ X¹, x/1 ∈ I·R_P) → x ∈ I` (`mem_of_forall_mem_map` below). This is the only place
  divisoriality is used, and the proof is three lines of fraction arithmetic: if `x` is locally
  in `I` then for any `y ∈ I⁻¹` the element `x·y` is locally in `R`, hence in `R`.
* **(fin)** a fixed nonzero `c ∈ I` lies in only finitely many height-one primes, so
  `I·R_P = R_P` for all but finitely many `P` once `c ∈ I`.
* **(dvr)** `R_P` is a DVR, hence Noetherian, so each of the finitely many remaining chains
  `Iₙ·R_P` stabilises.

Given an ascending chain `I₀ ⊆ I₁ ⊆ …` of nonzero divisorial ideals, fix `0 ≠ c ∈ I₀`. Off the
finite set `S = {P ∈ X¹ : c ∈ P}` every `Iₙ·R_P` is already `R_P`; on `S` — finitely many
Noetherian rings — the chains stabilise, simultaneously past the maximum of the finitely many
stabilisation indices `N`. At that index `Iₙ·R_P = Iₙ₊₁·R_P` for **every** `P ∈ X¹`, so the
membership test forces `Iₙ₊₁ ⊆ Iₙ`. Hence no strictly ascending chain exists.
-/

@[expose] public section

namespace DartLean

namespace KrullMori



open scoped Classical in
/-- `WellFoundedGT` from the absence of a strictly increasing `ℕ`-chain (the converse of
Mathlib's `not_strictMono_of_wellFoundedGT`; also stated in
    `DartLean/Slop/ChainConditions/UniformDimension.lean`, repeated
here to keep this file's imports small). -/
private theorem wellFoundedGT_of_forall_not_strictMono {α : Type*} [Preorder α]
    (h : ∀ f : ℕ → α, ¬ StrictMono f) : WellFoundedGT α := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  exact ⟨fun e => h (fun n => e n) fun _ _ hab => e.map_rel_iff.mpr hab⟩

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Local-to-global membership for a divisorial ideal**, from Krull's intersection condition
`R = ⋂_{P ∈ X¹} R_P`.

If `x : R` lies in `I·R_P` for every height-one prime `P`, then `x ∈ I`.

Proof: let `y = a/b ∈ I⁻¹`, i.e. `b ∣ a·i` for all `i ∈ I`. Fix `P`; by
`IsLocalization.algebraMap_mem_map_algebraMap_iff` there is `s ∉ P` with `s·x ∈ I`, so
`b ∣ a·s·x`, i.e. `(a·x/b)·s ∈ R`. Thus `a·x/b ∈ R_P` for every `P`, so `a·x/b ∈ R` by the
intersection condition, i.e. `b ∣ x·a`. As `y` was arbitrary this says `x ∈ Iᵥ`, and `I` is
divisorial. -/
theorem mem_of_forall_mem_map
    (hint : ∀ x : FractionRing R,
      (∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → ∃ a s : R, s ∉ P ∧
        x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a) →
      ∃ r : R, algebraMap R (FractionRing R) r = x)
    {I : Ideal R} (hI : IsDivisorialIdeal I) {x : R}
    (hx : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 →
      algebraMap R (Localization.AtPrime P) x ∈
        I.map (algebraMap R (Localization.AtPrime P))) :
    x ∈ I := by
  classical
  refine hI x ?_
  intro a b hb hdvd
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have hbK : algebraMap R (FractionRing R) b ≠ 0 := fun h => hb (hinj (by simpa using h))
  set ξ : FractionRing R :=
    algebraMap R (FractionRing R) (a * x) / algebraMap R (FractionRing R) b with hξ
  have hcond : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → ∃ a' s : R, s ∉ P ∧
      ξ * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a' := by
    intro P hP hht
    obtain ⟨m, hm, hmx⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := P.primeCompl)
        (S := Localization.AtPrime P) I x).mp (hx P hP hht)
    obtain ⟨r, hr⟩ := hdvd _ hmx
    refine ⟨r, m, hm, ?_⟩
    rw [hξ, div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination hr)
  obtain ⟨r, hr⟩ := hint ξ hcond
  have hrb : r * b = a * x := by
    apply hinj
    have : algebraMap R (FractionRing R) r * algebraMap R (FractionRing R) b =
        algebraMap R (FractionRing R) (a * x) := by
      rw [hr, hξ, div_mul_cancel₀ _ hbK]
    simpa using this
  exact ⟨r, by linear_combination -hrb⟩

/-- **Krull ⟹ ACC on nonzero divisorial ideals** (the whole content of `LOG_000286`). -/
theorem wellFoundedGT_divisorial
    (hdvr : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 →
      IsDiscreteValuationRing (Localization.AtPrime P))
    (hint : ∀ x : FractionRing R,
      (∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → ∃ a s : R, s ∉ P ∧
        x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a) →
      ∃ r : R, algebraMap R (FractionRing R) r = x)
    (hfin : ∀ r : R, r ≠ 0 → {P : Ideal R | P.IsPrime ∧ P.height = 1 ∧ r ∈ P}.Finite) :
    WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := by
  classical
  refine wellFoundedGT_of_forall_not_strictMono fun f hf => ?_
  obtain ⟨c, hcI, hc0⟩ := Submodule.ne_bot_iff _ |>.mp (f 0).property.1
  have hmono : Monotone fun n => (f n).val := fun i j h => hf.monotone h
  have hcmem : ∀ n, c ∈ (f n).val := fun n => hmono (Nat.zero_le n) hcI
  set S : Set (Ideal R) := {P | P.IsPrime ∧ P.height = 1 ∧ c ∈ P} with hSdef
  have hS : S.Finite := hfin c hc0
  -- On `S` the chains of extended ideals stabilise, `R_P` being Noetherian.
  have key : ∀ (P : Ideal R) (_ : P.IsPrime), P.height = 1 → ∃ N : ℕ, ∀ m, N ≤ m →
      (f N).val.map (algebraMap R (Localization.AtPrime P)) =
        (f m).val.map (algebraMap R (Localization.AtPrime P)) := by
    intro P hP hht
    have := hdvr P hP hht
    have hnoeth : IsNoetherianRing (Localization.AtPrime P) := inferInstance
    exact monotone_stabilizes_iff_noetherian.mpr hnoeth
      ⟨fun n => (f n).val.map (algebraMap R (Localization.AtPrime P)),
        fun i j h => Ideal.map_mono (hmono h)⟩
  choose! N hN using key
  set M : ℕ := hS.toFinset.sup N with hMdef
  have hMge : ∀ P ∈ S, N P ≤ M := fun P hP =>
    Finset.le_sup (f := N) (hS.mem_toFinset.mpr hP)
  have heq : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 →
      (f M).val.map (algebraMap R (Localization.AtPrime P)) =
        (f (M + 1)).val.map (algebraMap R (Localization.AtPrime P)) := by
    intro P hP hht
    by_cases hcP : c ∈ P
    · have hPS : P ∈ S := ⟨hP, hht, hcP⟩
      rw [← hN P hP hht M (hMge P hPS),
        ← hN P hP hht (M + 1) ((hMge P hPS).trans (Nat.le_succ M))]
    · have hcu : IsUnit (algebraMap R (Localization.AtPrime P) c) :=
        IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P)
          (⟨c, hcP⟩ : P.primeCompl)
      have htop : ∀ n, (f n).val.map (algebraMap R (Localization.AtPrime P)) = ⊤ := fun n =>
        Ideal.eq_top_of_isUnit_mem _
          (Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime P)) (hcmem n)) hcu
      rw [htop, htop]
  have hsub : (f (M + 1)).val ≤ (f M).val := by
    intro x hx
    refine mem_of_forall_mem_map hint (f M).property.2 ?_
    intro P hP hht
    rw [heq P hP hht]
    exact Ideal.mem_map_of_mem _ hx
  have hlt : (f M).val < (f (M + 1)).val := hf (Nat.lt_succ_self M)
  exact absurd hsub (not_le_of_gt hlt)

end KrullMori

variable {R : Type*} [Ring R]

/-- DART `LOG_000286`: "ring is Krull domain ===> ring is Mori domain".

Both `P130` (Krull domain) and `P122` (Mori domain) are `commutative_only`, so commutativity and
domainhood transfer verbatim; the entire content is

  Krull ⟹ ACC on the nonzero *divisorial* integral ideals,

which is `KrullMori.wellFoundedGT_divisorial` above. -/
@[dart_ring_theorem]
theorem T286 : P130 R → P122 R := by
  dsimp [P130, P122]
  rintro ⟨hcomm, hdom, hdvr, hint, hfin⟩
  refine ⟨hcomm, hdom, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hdom
  exact KrullMori.wellFoundedGT_divisorial hdvr hint hfin

end DartLean
