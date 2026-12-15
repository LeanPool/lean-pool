/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import TauCeti.RingTheory.SimpleModule.Socle
public import LeanPool.Dart.Proofs.Socle.Socle
public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.Proofs.RingTheorems.T96
public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.RingProperties.P24.Def

/-!
# Loewy length (DaRT's `DIM_000007`)

DaRT defines the *(right) Loewy series* of `R` transfinitely: `M₀ = 0`,
`M_{α+1} / M_α = Soc(M / M_α)`, and `M_α = ⋃_{β<α} M_β` at limit ordinals `α`; the Loewy length is
the least `α` with `M_α = R`. DaRT gives no value when the series never reaches `R` (`R` not
semi-Artinian); there the Loewy length is undefined, and this file uses `⊤`, exported to DaRT as
`undefined`. It is not `$\infty$`: semi-Artinian rings can have infinite (ordinal) Loewy length.

## Definitions

* `DartLean.socleSucc R M N`: the preimage in `M` of `Soc(M ⧸ N)` (TauCeti's `TauCeti.socle`),
  i.e. the next Loewy layer above `N`.
* `DartLean.loewySeries R M α`: the Loewy series, defined *uniformly* by well-founded recursion as
  `⨆ β < α, socleSucc (loewySeries β)`. This one formula specialises to DaRT's three clauses:
  `loewySeries_zero` (`= ⊥`), `loewySeries_succ` (`= socleSucc (loewySeries α)`), and
  `loewySeries_limit` (`= ⨆ β < α, loewySeries β` at a limit).
* `DartLean.loewyLength R M : WithTop Ordinal`: the least `α` with `loewySeries α = ⊤`, or `⊤`
  (undefined, exported as `undefined`) if there is none. Characterised by `loewyLength_le_iff` and
  `loewyLength_eq_top_iff`.
* `DartLean.loewyLengthLeft R := loewyLength R R` and `loewyLengthRight R := loewyLengthLeft Rᵐᵒᵖ`,
  mirroring `RingProperty.left`/`.right`: a `.left` theorem transports to `.right` by applying it to
  `Rᵐᵒᵖ`. DaRT side `2` ↦ `loewyLengthLeft`, side `3` ↦ `loewyLengthRight`.

## Universe choice

For `M : Type v` the series is indexed by `Ordinal.{v}`. This is large enough: the series is
monotone and strictly increasing until it stabilises, and there is no injection
`Ordinal.{v} → Submodule R M` (`Ordinal.not_injective_of_ordinal`), so it stabilises below some
`α : Ordinal.{v}` — see `loewyLength_ne_top_iff`, the semi-Artinian characterisation.

## Main results

* `loewyLength_eq_zero_iff`, `loewyLength_le_one_iff`, `loewyLength_eq_one_iff`,
  `loewyLength_le_two_iff`: small values.
* `socleSucc_eq_sup_sSup_covBy`: a purely lattice-theoretic description of `socleSucc`, whence
  invariance of the whole series under order isomorphisms of submodule lattices
  (`loewySeries_orderIso`, `loewyLength_orderIso`, `loewyLength_linearEquiv`,
  `loewyLengthLeft_ringEquiv`).
* `loewyLength_ne_top_iff`: finite or transfinite length iff every nonzero quotient has nonzero
  socle; ring version `loewyLengthLeft_ne_top_iff : loewyLengthLeft R ≠ ⊤ ↔ P177.left R`.
* Radical bridge: `jacobson_mul_jacobson_eq_bot_of_loewyLengthLeft_le_two` (`J² = 0` from Loewy
  length `≤ 2`, any ring) and its converse for semilocal rings,
  `loewyLengthLeft_le_two_iff_of_isSemisimpleRing_quotient`, with `P24`/local/semiprimary and
  right-handed versions.
-/

@[expose] public section



universe u v w

namespace DartLean

section Module

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- The next Loewy layer above `N`: the preimage in `M` of the socle of `M ⧸ N`, so that
`socleSucc N / N = Soc(M / N)`. -/
def socleSucc (N : Submodule R M) : Submodule R M :=
  (TauCeti.socle R (M ⧸ N)).comap N.mkQ

variable {R M}

theorem mem_socleSucc {N : Submodule R M} {x : M} :
    x ∈ socleSucc R M N ↔ N.mkQ x ∈ TauCeti.socle R (M ⧸ N) := Iff.rfl

theorem le_socleSucc (N : Submodule R M) : N ≤ socleSucc R M N := fun x hx => by
  rw [mem_socleSucc, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 hx]
  exact zero_mem _

/-- A linear map carries the socle into the socle (the image of a semisimple module is
semisimple). -/
theorem socle_map_le {M' : Type w} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') :
    (TauCeti.socle R M).map f ≤ TauCeti.socle R M' := by
  have h := IsSemisimpleModule.range (f ∘ₗ (TauCeti.socle R M).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  exact TauCeti.le_socle_iff_isSemisimpleModule.mpr h

theorem socleSucc_mono {N N' : Submodule R M} (h : N ≤ N') :
    socleSucc R M N ≤ socleSucc R M N' := by
  intro x hx
  have := socle_map_le (N.mapQ N' LinearMap.id h) (Submodule.mem_map_of_mem hx)
  simpa [mem_socleSucc] using this

theorem monotone_socleSucc : Monotone (socleSucc R M) := fun _ _ h => socleSucc_mono h

theorem socleSucc_eq_self_iff {N : Submodule R M} :
    socleSucc R M N = N ↔ TauCeti.socle R (M ⧸ N) = ⊥ := by
  constructor
  · intro h
    rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective (TauCeti.socle R (M ⧸ N))]
    change (socleSucc R M N).map N.mkQ = ⊥
    rw [h, Submodule.mkQ_map_self]
  · intro h
    rw [socleSucc, h, ← LinearMap.ker, Submodule.ker_mkQ]

theorem socleSucc_eq_top_iff {N : Submodule R M} :
    socleSucc R M N = ⊤ ↔ IsSemisimpleModule R (M ⧸ N) := by
  rw [← TauCeti.socle_eq_top_iff]
  constructor
  · intro h
    rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective (TauCeti.socle R (M ⧸ N))]
    change (socleSucc R M N).map N.mkQ = ⊤
    rw [h, Submodule.map_top, Submodule.range_mkQ]
  · intro h
    rw [socleSucc, h, Submodule.comap_top]

/-- Simple submodules of `M ⧸ N` are exactly the covers of `N`, read through `comap N.mkQ`. -/
theorem isAtom_iff_covBy_comap {N : Submodule R M} {a : Submodule R (M ⧸ N)} :
    IsAtom a ↔ N ⋖ a.comap N.mkQ := by
  rw [← (Submodule.comapMkQRelIso N).isAtom_iff, Set.Ici.isAtom_iff]
  rfl

/-- **Lattice-theoretic description of `socleSucc`**: it is `N` together with all submodules
covering `N`. In particular it depends only on the submodule lattice of `M`. -/
theorem socleSucc_eq_sup_sSup_covBy (N : Submodule R M) :
    socleSucc R M N = N ⊔ sSup {K | N ⋖ K} := by
  apply le_antisymm
  · set X := N ⊔ sSup {K | N ⋖ K}
    have hX : TauCeti.socle R (M ⧸ N) ≤ X.map N.mkQ := by
      refine TauCeti.socle_le fun m hm => ?_
      rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective m]
      refine Submodule.map_mono (le_sup_of_le_right (le_sSup ?_))
      exact isAtom_iff_covBy_comap.1 (isSimpleModule_iff_isAtom.1 hm)
    calc socleSucc R M N ≤ (X.map N.mkQ).comap N.mkQ := Submodule.comap_mono hX
      _ = X := by rw [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem]
  · refine sup_le (le_socleSucc N) (sSup_le fun K hK => ?_)
    have hKeq : (K.map N.mkQ).comap N.mkQ = K := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.2 hK.le]
    have hat : IsAtom (K.map N.mkQ) := isAtom_iff_covBy_comap.2 (by rw [hKeq]; exact hK)
    rw [← hKeq]
    exact Submodule.comap_mono (TauCeti.le_socle (isSimpleModule_iff_isAtom.2 hat))

/-- `M ⧸ N` has a nonzero socle exactly when some submodule covers `N`. -/
theorem socle_quotient_ne_bot_iff {N : Submodule R M} :
    TauCeti.socle R (M ⧸ N) ≠ ⊥ ↔ ∃ K, N ⋖ K := by
  rw [Ne, ← socleSucc_eq_self_iff, socleSucc_eq_sup_sSup_covBy]
  constructor
  · intro h
    by_contra hK
    push Not at hK
    apply h
    have : {K | N ⋖ K} = ∅ := Set.eq_empty_iff_forall_notMem.2 hK
    rw [this, sSup_empty, sup_bot_eq]
  · rintro ⟨K, hK⟩ h
    have : K ≤ N := h ▸ le_sup_of_le_right (le_sSup hK)
    exact hK.lt.not_ge this

/-- The image of the socle under a linear equivalence is the socle. -/
theorem socle_comap_linearEquiv {M' : Type w} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    (TauCeti.socle R M').comap (e : M →ₗ[R] M') = TauCeti.socle R M := by
  apply le_antisymm
  · intro x hx
    have := socle_map_le (e.symm : M' →ₗ[R] M) (Submodule.mem_map_of_mem hx)
    simpa using this
  · exact Submodule.map_le_iff_le_comap.1 (socle_map_le _)

variable (R M)

/-- The **Loewy series** of `M`, defined uniformly by well-founded recursion:
`loewySeries α = ⨆ β < α, socleSucc (loewySeries β)`. This gives `⊥` at `0`, `socleSucc` of the
previous term at successors (`loewySeries_succ`) and the union at limits (`loewySeries_limit`). -/
noncomputable def loewySeries (α : Ordinal.{v}) : Submodule R M :=
  ⨆ β : Set.Iio α, socleSucc R M (loewySeries β.val)
termination_by α
decreasing_by exact β.property

theorem loewySeries_eq (α : Ordinal.{v}) :
    loewySeries R M α = ⨆ β : Set.Iio α, socleSucc R M (loewySeries R M β.val) := by
  rw [loewySeries]

variable {R M}

theorem socleSucc_loewySeries_le {α β : Ordinal.{v}} (h : β < α) :
    socleSucc R M (loewySeries R M β) ≤ loewySeries R M α := by
  rw [loewySeries_eq R M α]
  exact le_iSup (fun γ : Set.Iio α => socleSucc R M (loewySeries R M γ.val)) ⟨β, h⟩

theorem loewySeries_mono {α α' : Ordinal.{v}} (h : α ≤ α') :
    loewySeries R M α ≤ loewySeries R M α' := by
  rw [loewySeries_eq R M α]
  exact iSup_le fun β => socleSucc_loewySeries_le (lt_of_lt_of_le β.property h)

theorem monotone_loewySeries : Monotone (loewySeries R M) := fun _ _ h => loewySeries_mono h

theorem loewySeries_le_socleSucc (α : Ordinal.{v}) :
    loewySeries R M α ≤ socleSucc R M (loewySeries R M α) :=
  le_socleSucc _

@[simp]
theorem loewySeries_zero : loewySeries R M 0 = ⊥ := by
  rw [loewySeries_eq]
  exact iSup_eq_bot.2 fun β => absurd β.property (not_lt_zero (a := (β : Ordinal.{v})))

theorem loewySeries_succ (α : Ordinal.{v}) :
    loewySeries R M (Order.succ α) = socleSucc R M (loewySeries R M α) := by
  apply le_antisymm
  · rw [loewySeries_eq R M (Order.succ α)]
    exact iSup_le fun β => socleSucc_mono (loewySeries_mono (Order.lt_succ_iff.1 β.property))
  · exact socleSucc_loewySeries_le (Order.lt_succ α)

theorem loewySeries_add_one (α : Ordinal.{v}) :
    loewySeries R M (α + 1) = socleSucc R M (loewySeries R M α) := by
  rw [← Order.succ_eq_add_one, loewySeries_succ]

theorem loewySeries_natCast_succ (n : ℕ) :
    loewySeries R M ((n + 1 : ℕ) : Ordinal.{v}) = socleSucc R M (loewySeries R M n) := by
  rw [Nat.cast_succ, loewySeries_add_one]

theorem loewySeries_limit {α : Ordinal.{v}} (hα : Order.IsSuccLimit α) :
    loewySeries R M α = ⨆ β : Set.Iio α, loewySeries R M β.val := by
  apply le_antisymm
  · rw [loewySeries_eq R M α]
    refine iSup_le fun β => ?_
    rw [← loewySeries_succ]
    exact le_iSup (fun γ : Set.Iio α => loewySeries R M γ.val) ⟨_, hα.succ_lt β.property⟩
  · exact iSup_le fun β => loewySeries_mono β.property.le

@[simp]
theorem loewySeries_one : loewySeries R M 1 = TauCeti.socle R M := by
  rw [← zero_add (1 : Ordinal.{v}), ← Order.succ_eq_add_one, loewySeries_succ, loewySeries_zero]
  have := socle_comap_linearEquiv (R := R) (Submodule.quotEquivOfEqBot (⊥ : Submodule R M) rfl).symm
  rw [← this]
  rfl

theorem loewySeries_two : loewySeries R M 2 = socleSucc R M (TauCeti.socle R M) := by
  rw [show (2 : Ordinal.{v}) = 1 + 1 from one_add_one_eq_two.symm, loewySeries_add_one,
    loewySeries_one]

/-- If `M ⧸ N` has zero socle, the Loewy series never leaves `N`. -/
theorem loewySeries_le_of_socleSucc_eq {N : Submodule R M} (hN : socleSucc R M N = N)
    (α : Ordinal.{v}) : loewySeries R M α ≤ N := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rw [loewySeries_eq]
    exact iSup_le fun β => (socleSucc_mono (ih β β.property)).trans hN.le

/-- Above a term that is not yet `⊤`, the Loewy series strictly increases, provided every proper
submodule has a quotient with nonzero socle. -/
theorem loewySeries_lt_succ
    (hsa : ∀ N : Submodule R M, N ≠ ⊤ → TauCeti.socle R (M ⧸ N) ≠ ⊥) {α : Ordinal.{v}}
    (hα : loewySeries R M α ≠ ⊤) :
    loewySeries R M α < loewySeries R M (Order.succ α) := by
  rw [loewySeries_succ]
  exact lt_of_le_of_ne (le_socleSucc _) fun h => hsa _ hα (socleSucc_eq_self_iff.1 h.symm)

/-! ### Invariance under order isomorphisms of submodule lattices -/

section Transport

variable {S : Type w} {M' : Type v} [Ring S] [AddCommGroup M'] [Module S M']

theorem socleSucc_orderIso (e : Submodule R M ≃o Submodule S M') (N : Submodule R M) :
    e (socleSucc R M N) = socleSucc S M' (e N) := by
  rw [socleSucc_eq_sup_sSup_covBy, socleSucc_eq_sup_sSup_covBy, e.map_sup,
    e.map_sSup_eq_sSup_symm_preimage]
  congr 2
  ext K
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← apply_covBy_apply_iff e, OrderIso.apply_symm_apply]

/-- The Loewy series depends only on the submodule lattice. -/
theorem loewySeries_orderIso (e : Submodule R M ≃o Submodule S M') (α : Ordinal.{v}) :
    e (loewySeries R M α) = loewySeries S M' α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rw [loewySeries_eq, loewySeries_eq, e.map_iSup]
    exact iSup_congr fun β => by rw [socleSucc_orderIso, ih β β.property]

end Transport

variable (R M)

/-- The **Loewy length** of `M`: the least ordinal `α` with `loewySeries R M α = ⊤`, or `⊤`
(undefined, exported as `undefined`) if the series never reaches `M`. -/
noncomputable def loewyLength : WithTop Ordinal.{v} :=
  open Classical in
  if ∃ α, loewySeries R M α = ⊤ then ((sInf {α | loewySeries R M α = ⊤} : Ordinal.{v}) :
    WithTop Ordinal.{v}) else ⊤

variable {R M}

theorem loewyLength_le_iff {α : Ordinal.{v}} :
    loewyLength R M ≤ α ↔ loewySeries R M α = ⊤ := by
  unfold loewyLength
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    refine ⟨fun hle => eq_top_iff.2 ?_, fun hα => csInf_le' hα⟩
    have hmem : loewySeries R M (sInf {α | loewySeries R M α = ⊤}) = ⊤ := by
      obtain ⟨a, ha⟩ := h
      exact csInf_mem (s := {α | loewySeries R M α = ⊤}) ⟨a, ha⟩
    exact hmem ▸ loewySeries_mono hle
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hα => h ⟨α, hα⟩

theorem loewyLength_le_nat_iff (n : ℕ) :
    loewyLength R M ≤ n ↔ loewySeries R M n = ⊤ := by
  rw [← loewyLength_le_iff, WithTop.coe_natCast]

theorem loewyLength_eq_top_iff :
    loewyLength R M = ⊤ ↔ ∀ α, loewySeries R M α ≠ ⊤ := by
  unfold loewyLength
  split_ifs with h
  · simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
    exact h
  · simp only [true_iff]
    exact fun α hα => h ⟨α, hα⟩

theorem loewyLength_ne_top_iff_exists :
    loewyLength R M ≠ ⊤ ↔ ∃ α, loewySeries R M α = ⊤ := by
  simp [loewyLength_eq_top_iff]

theorem loewyLength_eq_zero_iff : loewyLength R M = 0 ↔ Subsingleton M := by
  have h0 : loewyLength R M = 0 ↔ loewyLength R M ≤ ((0 : Ordinal.{v}) : WithTop Ordinal.{v}) := by
    rw [WithTop.coe_zero]
    exact ⟨le_of_eq, fun h => le_antisymm h zero_le⟩
  rw [h0, loewyLength_le_iff, loewySeries_zero, ← Submodule.subsingleton_iff R,
    subsingleton_iff_bot_eq_top]

theorem loewyLength_le_one_iff : loewyLength R M ≤ 1 ↔ IsSemisimpleModule R M := by
  rw [← WithTop.coe_one, loewyLength_le_iff, loewySeries_one, TauCeti.socle_eq_top_iff]

theorem loewyLength_eq_one_iff :
    loewyLength R M = 1 ↔ IsSemisimpleModule R M ∧ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, ← loewyLength_eq_zero_iff (R := R), ←
    loewyLength_le_one_iff]
  constructor
  · rintro h
    exact ⟨h.le, by rw [h]; exact one_ne_zero⟩
  · rintro ⟨h1, h0⟩
    refine le_antisymm h1 ?_
    induction h : loewyLength R M using WithTop.recTopCoe with
    | top => exact le_top
    | coe a =>
      rw [h] at h0
      rw [← WithTop.coe_one, WithTop.coe_le_coe, Order.one_le_iff_ne_zero]
      rintro rfl
      exact h0 rfl

theorem loewyLength_le_two_iff :
    loewyLength R M ≤ 2 ↔ IsSemisimpleModule R (M ⧸ TauCeti.socle R M) := by
  rw [← WithTop.coe_ofNat, loewyLength_le_iff, loewySeries_two, socleSucc_eq_top_iff]

/-- **Semi-Artinian characterisation.** The Loewy series reaches `M` (at some ordinal) exactly
when every nonzero quotient `M ⧸ N` has a nonzero socle. The reverse direction is the
stabilisation argument: otherwise the series would be a strictly increasing, hence injective, map
`Ordinal.{v} → Submodule R M`, contradicting `Ordinal.not_injective_of_ordinal`. -/
theorem loewyLength_ne_top_iff :
    loewyLength R M ≠ ⊤ ↔ ∀ N : Submodule R M, N ≠ ⊤ → TauCeti.socle R (M ⧸ N) ≠ ⊥ := by
  rw [loewyLength_ne_top_iff_exists]
  constructor
  · rintro ⟨α, hα⟩ N hN hsoc
    have := loewySeries_le_of_socleSucc_eq (socleSucc_eq_self_iff.2 hsoc) α
    rw [hα, top_le_iff] at this
    exact hN this
  · intro hsa
    by_contra hne
    push Not at hne
    refine not_injective_of_ordinal (loewySeries R M) (StrictMono.injective ?_)
    intro a b hab
    exact (loewySeries_lt_succ hsa (hne a)).trans_le (loewySeries_mono (Order.succ_le_of_lt hab))

/-- `loewyLength_ne_top_iff`, phrased with covers: every proper submodule is covered by some
submodule. -/
theorem loewyLength_ne_top_iff_covBy :
    loewyLength R M ≠ ⊤ ↔ ∀ N : Submodule R M, N ≠ ⊤ → ∃ K, N ⋖ K := by
  simp only [loewyLength_ne_top_iff, socle_quotient_ne_bot_iff]

/-- The Loewy length depends only on the submodule lattice. -/
theorem loewyLength_orderIso {S : Type w} {M' : Type v} [Ring S] [AddCommGroup M'] [Module S M']
    (e : Submodule R M ≃o Submodule S M') : loewyLength R M = loewyLength S M' := by
  refine eq_of_forall_ge_iff fun c => ?_
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe α => rw [loewyLength_le_iff, loewyLength_le_iff, ← loewySeries_orderIso e, map_eq_top_iff]

theorem loewyLength_linearEquiv {M' : Type v} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    loewyLength R M = loewyLength R M' :=
  loewyLength_orderIso (Submodule.orderIsoMapComap e)

end Module

/-! ### Ring level -/

section Ring

variable (R : Type u) [Ring R]

/-- DaRT's left Loewy length (`DIM_000007`, side `2`): the Loewy length of `R` as a left module
over itself (`Ideal R = Submodule R R`, this project's left-handed convention). -/
noncomputable abbrev loewyLengthLeft : WithTop Ordinal.{u} := loewyLength R R

/-- DaRT's right Loewy length (`DIM_000007`, side `3`): by definition the left Loewy length of
`Rᵐᵒᵖ`, mirroring `RingProperty.right`. -/
noncomputable abbrev loewyLengthRight : WithTop Ordinal.{u} := loewyLengthLeft Rᵐᵒᵖ

variable {R}

theorem loewyLengthLeft_ringEquiv {S : Type u} [Ring S] (φ : R ≃+* S) :
    loewyLengthLeft R = loewyLengthLeft S :=
  (loewyLength_orderIso φ.idealComapOrderIso).symm

theorem loewyLengthRight_ringEquiv {S : Type u} [Ring S] (φ : R ≃+* S) :
    loewyLengthRight R = loewyLengthRight S :=
  loewyLengthLeft_ringEquiv (RingEquiv.op φ)

theorem loewyLengthRight_eq_loewyLengthLeft_op : loewyLengthRight R = loewyLengthLeft Rᵐᵒᵖ := rfl

/-- `P177`'s clause for one ideal `N` is exactly "some ideal covers `N`". -/
theorem exists_covBy_iff_P177_clause (N : Ideal R) :
    (∃ K, N ⋖ K) ↔
      ∃ M : Ideal R, N ≤ M ∧ M ≠ N ∧ ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, hK.le, hK.ne', fun M' h1 h2 => ?_⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inr (h2.lt_or_eq.resolve_left (hK.2 h1))
    · exact Or.inl h1.symm
  · rintro ⟨K, hNK, hKN, hmin⟩
    refine ⟨K, lt_of_le_of_ne hNK hKN.symm, fun c hNc hcK => ?_⟩
    rcases hmin c hNc.le hcK.le with h | h
    · exact hNc.ne' h
    · exact hcK.ne h

/-- **Finite or transfinite left Loewy length is left semi-Artinian** (`P177.left`). -/
theorem loewyLengthLeft_ne_top_iff : loewyLengthLeft R ≠ ⊤ ↔ P177.left R := by
  rw [loewyLengthLeft, loewyLength_ne_top_iff_covBy]
  exact forall_congr' fun N => imp_congr_right fun _ => exists_covBy_iff_P177_clause N

theorem loewyLengthRight_ne_top_iff : loewyLengthRight R ≠ ⊤ ↔ P177.right R :=
  loewyLengthLeft_ne_top_iff

theorem loewyLengthLeft_eq_top_iff : loewyLengthLeft R = ⊤ ↔ ¬ P177.left R := by
  rw [← loewyLengthLeft_ne_top_iff, not_not]

theorem loewyLengthLeft_le_one_iff : loewyLengthLeft R ≤ 1 ↔ IsSemisimpleRing R :=
  loewyLength_le_one_iff

theorem loewyLengthLeft_eq_one_iff : loewyLengthLeft R = 1 ↔ IsSemisimpleRing R ∧ Nontrivial R :=
  loewyLength_eq_one_iff

theorem loewyLengthRight_eq_one_iff :
    loewyLengthRight R = 1 ↔ IsSemisimpleRing R ∧ Nontrivial R := by
  rw [loewyLengthRight, loewyLengthLeft_eq_one_iff]
  exact and_congr (SymmetricRingProperty.symmetric_iff' R P5).symm
    ⟨fun _ => MulOpposite.unop_injective.nontrivial, fun _ => inferInstance⟩

/-! ### Loewy length `≤ 2` and the Jacobson radical -/

/-- The Jacobson radical kills the socle (every simple module is killed by `J(R)`). -/
theorem jacobson_mul_mem_socle_eq_zero {j s : R} (hj : j ∈ Ring.jacobson R)
    (hs : s ∈ TauCeti.socle R R) : j * s = 0 := by
  have h := Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator R (TauCeti.socle R R) hj) ⟨s, hs⟩
  simpa [Subtype.ext_iff] using h

/-- If `R ⧸ Soc(R)` is semisimple (left Loewy length `≤ 2`), the Jacobson radical lies in the
socle: `J(R)` acts as zero on the semisimple module `R ⧸ Soc(R)`, so `j = j • 1 ∈ Soc(R)`. -/
theorem jacobson_le_socle_of_loewyLengthLeft_le_two (h : loewyLengthLeft R ≤ 2) :
    Ring.jacobson R ≤ TauCeti.socle R R := by
  have := loewyLength_le_two_iff.1 h
  intro j hj
  have h1 := Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator R (R ⧸ TauCeti.socle R R) hj)
    (Submodule.Quotient.mk 1)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h1
  exact h1

theorem jacobson_mul_jacobson_eq_bot_iff :
    Ring.jacobson R * Ring.jacobson R = ⊥ ↔
      ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R, a * b = 0 := by
  rw [eq_bot_iff, Ideal.mul_le]
  simp only [Ideal.mem_bot]

/-- **Left Loewy length `≤ 2` forces `J(R)² = 0`**, for any ring: `J ≤ Soc(R)` and `J · Soc(R) =
    0`. -/
theorem jacobson_mul_jacobson_eq_bot_of_loewyLengthLeft_le_two (h : loewyLengthLeft R ≤ 2) :
    Ring.jacobson R * Ring.jacobson R = ⊥ :=
  jacobson_mul_jacobson_eq_bot_iff.2 fun _a ha _b hb =>
    jacobson_mul_mem_socle_eq_zero ha (jacobson_le_socle_of_loewyLengthLeft_le_two h hb)

/-- `J(R) ^ 2 = J(R) * J(R)` (`Ideal R` is not a monoid for noncommutative `R`, so `sq` does not
apply). -/
theorem jacobson_sq_eq_mul : Ring.jacobson R ^ 2 = Ring.jacobson R * Ring.jacobson R := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one]

theorem jacobson_sq_eq_bot_of_loewyLengthLeft_le_two (h : loewyLengthLeft R ≤ 2) :
    Ring.jacobson R ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul]
  exact jacobson_mul_jacobson_eq_bot_of_loewyLengthLeft_le_two h

/-- **Converse for semilocal rings**: if `R ⧸ J(R)` is semisimple and `J(R)² = 0`, then the left
Loewy length is `≤ 2`. Every `j ∈ J` is killed by `J`, so the `J`-torsion left ideal it lies in is
an `R ⧸ J`-module, hence semisimple, hence in the socle; then `J ≤ Soc(R)`, so `R ⧸ Soc(R)` is
`J`-torsion (`J` is two-sided), hence again a semisimple `R ⧸ J`-module. -/
theorem loewyLengthLeft_le_two_of_jacobson_mul_eq_bot [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (h : Ring.jacobson R * Ring.jacobson R = ⊥) : loewyLengthLeft R ≤ 2 := by
  have hJ : Ring.jacobson R ≤ TauCeti.socle R R := by
    have hT := isTorsionBySet_rightAnnihilatorIdeal (Ring.jacobson R)
    let _ := hT.module
    have : IsSemisimpleModule R (rightAnnihilatorIdeal (Ring.jacobson R)) :=
      hT.isSemisimpleModule_iff.mp inferInstance
    refine le_trans (fun x hx => ?_) (TauCeti.le_socle_iff_isSemisimpleModule.mpr this)
    exact mem_rightAnnihilatorIdeal.2 fun a ha =>
      jacobson_mul_jacobson_eq_bot_iff.1 h a ha x hx
  have hT : Module.IsTorsionBySet R (R ⧸ TauCeti.socle R R) (Ring.jacobson R) := by
    rintro x ⟨a, ha⟩
    induction x using Submodule.Quotient.induction_on with
    | H r =>
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact hJ (Ideal.mul_mem_right r _ ha)
  let _ := hT.module
  exact loewyLength_le_two_iff.2 (hT.isSemisimpleModule_iff.mp inferInstance)

/-- **Semilocal rings: left Loewy length `≤ 2` iff `J(R)² = 0`.** -/
theorem loewyLengthLeft_le_two_iff_of_isSemisimpleRing_quotient
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    loewyLengthLeft R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  ⟨jacobson_mul_jacobson_eq_bot_of_loewyLengthLeft_le_two,
    loewyLengthLeft_le_two_of_jacobson_mul_eq_bot⟩

theorem isSemisimpleRing_quotient_jacobson_of_P24 (h : P24 R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)

/-- Semilocal (`P24`) form. -/
theorem loewyLengthLeft_le_two_iff_of_P24 (h : P24 R) :
    loewyLengthLeft R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  have := isSemisimpleRing_quotient_jacobson_of_P24 h
  loewyLengthLeft_le_two_iff_of_isSemisimpleRing_quotient

/-- Local form. -/
theorem loewyLengthLeft_le_two_iff_of_isLocalRing [IsLocalRing R] :
    loewyLengthLeft R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  loewyLengthLeft_le_two_iff_of_P24 (T96 (R := R) ‹_›).1

/-- Semiprimary form. -/
theorem loewyLengthLeft_le_two_iff_of_isSemiprimaryRing [IsSemiprimaryRing R] :
    loewyLengthLeft R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  loewyLengthLeft_le_two_iff_of_isSemisimpleRing_quotient

/-- `J(R)² = 0` is left-right symmetric. -/
theorem jacobson_mul_jacobson_op_eq_bot_iff :
    Ring.jacobson Rᵐᵒᵖ * Ring.jacobson Rᵐᵒᵖ = ⊥ ↔ Ring.jacobson R * Ring.jacobson R = ⊥ := by
  simp only [jacobson_mul_jacobson_eq_bot_iff, MulOpposite.op_surjective.forall,
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h a ha b hb => h b hb a ha⟩

theorem jacobson_mul_jacobson_eq_bot_of_loewyLengthRight_le_two (h : loewyLengthRight R ≤ 2) :
    Ring.jacobson R * Ring.jacobson R = ⊥ :=
  jacobson_mul_jacobson_op_eq_bot_iff.1 (jacobson_mul_jacobson_eq_bot_of_loewyLengthLeft_le_two h)

/-- Semilocal (`P24`) form, right-handed. -/
theorem loewyLengthRight_le_two_iff_of_P24 (h : P24 R) :
    loewyLengthRight R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  (loewyLengthLeft_le_two_iff_of_P24 ((SymmetricRingProperty.symmetric_iff' R P24).1 h)).trans
    jacobson_mul_jacobson_op_eq_bot_iff

theorem loewyLengthRight_le_two_iff_of_isLocalRing [IsLocalRing R] :
    loewyLengthRight R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  loewyLengthRight_le_two_iff_of_P24 (T96 (R := R) ‹_›).1

theorem loewyLengthRight_le_two_iff_of_isSemiprimaryRing [IsSemiprimaryRing R] :
    loewyLengthRight R ≤ 2 ↔ Ring.jacobson R * Ring.jacobson R = ⊥ :=
  loewyLengthRight_le_two_iff_of_P24 (inferInstanceAs (IsArtinianRing (R ⧸ Ring.jacobson R)))

/-- Every linear endomorphism of `_R R` carries each Loewy term into itself. -/
theorem map_loewySeries_le_self (f : R →ₗ[R] R) (α : Ordinal.{u}) :
    (loewySeries R R α).map f ≤ loewySeries R R α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rw [loewySeries_eq R R α, Submodule.map_iSup]
    refine iSup_mono fun β => ?_
    rintro y ⟨x, hx, rfl⟩
    have hmap : loewySeries R R β.val ≤ (loewySeries R R β.val).comap f :=
      Submodule.map_le_iff_le_comap.mp (ih β β.property)
    rw [SetLike.mem_coe, mem_socleSucc] at hx
    rw [mem_socleSucc]
    have := socle_map_le ((loewySeries R R β.val).mapQ (loewySeries R R β.val) f hmap)
      (Submodule.mem_map_of_mem hx)
    simpa using this

/-- Every Loewy term of `_R R` is a right ideal as well. -/
theorem mul_mem_loewySeries {α : Ordinal.{u}} {x : R} (hx : x ∈ loewySeries R R α) (r : R) :
    x * r ∈ loewySeries R R α :=
  map_loewySeries_le_self (LinearMap.toSpanSingleton R R r) α ⟨x, hx, rfl⟩

end Ring

end DartLean
