/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-! # Faith's theorem in mixed handedness: right Noetherian + left self-injective

The classical development in `DartLean/Slop/RingProperties/P19/Def.lean` runs the chain condition
and the injectivity on the *same* side.  This file runs them on *opposite* sides, which is what
DaRT's `LOG_000078` asserts. Lam, *Lectures on Modules and Rings*, Theorem 15.1, p. 409,
condition (2) states left Noetherianity and right self-injectivity. Applied to the opposite
ring, it gives the characterization used here:

> a **right** Noetherian, **left** self-injective ring is quasi-Frobenius,

so in particular it is **left** Noetherian.  That last implication is the entire content of
`T78` (`DartLean/Slop/RingTheorems/T78.lean`); everything else there is bookkeeping.

## The route

Throughout, `hN : IsNoetherianRing Rᵐᵒᵖ` (right Noetherian) and `inj : Module.Injective R R`
(left self-injective).  Write `J = Ring.jacobson R`, `l(-)`/`r(-)` for the left/right
annihilators, and recall Lam's two double-annihilator conditions

* **(3a)** `r(l(T)) = T` for every *right* ideal `T`, and
* **(3b)** `l(r(𝔄)) = 𝔄` for every *left* ideal `𝔄` — which is DART's `PROP_000091`, i.e.
  `P91.left R`.

**(3a) is free** in this setting: `exists_sum_of_leftAnn_le` (Nicholson–Yousif Lemma 1.1) proves
it for finitely generated right ideals from `inj` alone, and `hN` makes every right ideal
finitely generated.  It is used below only through the explicit finite-family form.

1. `isNilpotent_jacobson_of_isNoetherianRing_op` — **`J` is nilpotent** (Lam's Step 3, mirrored).
   Each `l(Jⁿ)` is a *two-sided* ideal, so `l(J) ⊆ l(J²) ⊆ ⋯` is an ascending chain of **right**
   ideals and `hN` stabilises it; (3a) applied to the right ideals `Jⁿ`, `Jⁿ⁺¹` turns
   `l(Jⁿ) = l(Jⁿ⁺¹)` into `Jⁿ = Jⁿ⁺¹`, and Nakayama for the finitely generated right module `Jⁿ`
   (`Submodule.FG.eq_bot_of_le_jacobson_smul`, run in `Rᵐᵒᵖ`) gives `Jⁿ = 0`.
   This deliberately bypasses Mewborn–Winton (`isNilpotent_of_forall_isEssential_leftAnnihilator`),
   which wants ACC on *left* annihilators — not available here.
2. `isSemisimpleRing_quotient_jacobson_of_injective` — **`R ⧸ J` is semisimple**.  Utumi's
   `Z(_R R) = J` (`DartLean/Slop/Annihilators/Singular.lean`) makes `R ⧸ J` von Neumann regular
     using `inj` only, and
   von Neumann regularity is left-right symmetric, so `hN` and
   `isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular` applied to `Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)` finish,
   transported back by `TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff`.
3. `isSemiprimaryRing_of_injective_of_isNoetherianRing_op` — **`R` is semiprimary**, from 1 and 2.
4. `kasch_of_injective_of_isNoetherianRing_op` — **`R` is left Kasch**, i.e. every simple left
   module embeds in `_R R`.  This is the **Nakayama permutation**, and by the generalization
   carried out in `DartLean/Slop/Injectivity/NakayamaPermutation.lean` it needs only semiprimarity
     (not left
   Artinian-ness) plus `inj`.
5. `P91_left_of_isNoetherianRing_op_of_injective` — **(3b)**, i.e. `P91.left R`.  With the left
   Kasch condition in hand this is `P19.mem_of_forall_mul_eq_zero`, whose Noetherian hypothesis
   has been removed (the "maximal left ideal avoiding `b`" it needs comes from Zorn, not ACC —
   see `P19.exists_le_maximal_notMem`).
6. `isNoetherianRing_of_isNoetherianRing_op_of_injective` — the goal.  Given (3b), `𝔄 ↦ r(𝔄)` is
   a strictly antitone injection `Ideal R → Ideal Rᵐᵒᵖ`, so `hN`'s ACC on right ideals becomes DCC
   on left ideals (`isArtinianRing_of_P91_left`, shared with `T79`), and Hopkins–Levitzki returns
   left Noetherian-ness.

-/

@[expose] public section

namespace DartLean

universe u



section OpIdeal

variable {R : Type u} [Ring R]

/-- A **right** ideal of `R` — i.e. a left ideal `I` that is also closed under right
multiplication — read as a left ideal of `Rᵐᵒᵖ`.  The arguments below need this transport across
`MulOpposite` repeatedly (for `Jⁿ` and for `l(Jⁿ)`). -/
def opRightIdeal (I : Ideal R) (hI : ∀ a ∈ I, ∀ r : R, a * r ∈ I) : Ideal Rᵐᵒᵖ where
  carrier := {y : Rᵐᵒᵖ | y.unop ∈ I}
  zero_mem' := I.zero_mem
  add_mem' hx hy := I.add_mem hx hy
  smul_mem' c _ hx := hI _ hx c.unop

@[simp] theorem mem_opRightIdeal {I : Ideal R} {hI : ∀ a ∈ I, ∀ r : R, a * r ∈ I} {y : Rᵐᵒᵖ} :
    y ∈ opRightIdeal I hI ↔ y.unop ∈ I := Iff.rfl

theorem opRightIdeal_mono {I I' : Ideal R} {hI hI'} (h : I ≤ I') :
    opRightIdeal I hI ≤ opRightIdeal I' hI' :=
  fun _ hy => h hy

end OpIdeal

section Semiprimary

variable {R : Type u} [Ring R]

/-- The powers of a two-sided ideal are closed under right multiplication. -/
private theorem mul_mem_pow_jacobson (n : ℕ) :
    ∀ a ∈ (Ring.jacobson R) ^ n, ∀ r : R, a * r ∈ (Ring.jacobson R) ^ n :=
  fun _ ha r => Ideal.mul_mem_right r _ ha

/-- The left annihilator of a two-sided ideal is again two-sided, in particular a right ideal. -/
private theorem mul_mem_leftAnnihilator_pow (n : ℕ) :
    ∀ a ∈ leftAnnihilator (((Ring.jacobson R) ^ n : Ideal R) : Set R), ∀ r : R,
      a * r ∈ leftAnnihilator (((Ring.jacobson R) ^ n : Ideal R) : Set R) :=
  fun a ha r => mem_leftAnnihilator.mpr fun z hz => by
    rw [mul_assoc]
    exact mem_leftAnnihilator.mp ha _ (Ideal.mul_mem_left _ _ hz)

/-- **The Jacobson radical of a right Noetherian, left self-injective ring is nilpotent.**

This is Lam, *Lectures on Modules and Rings*, (15.1), Step 3, mirrored.  Because `Jⁿ` is
two-sided, so is `l(Jⁿ)`; hence `n ↦ l(Jⁿ)` is an ascending chain of **right** ideals, which `hN`
stabilises.  The double-annihilator condition `r(l(T)) = T` — available for every right ideal `T`
because `hN` makes `T` finitely generated and `exists_sum_of_leftAnn_le` handles the finitely
generated case from `inj` alone — converts `l(Jⁿ) = l(Jⁿ⁺¹)` into `Jⁿ = Jⁿ⁺¹`.  Nakayama for the
finitely generated right module `Jⁿ` then gives `Jⁿ = 0`.

Note that Faith's own argument (`P19.isSemiprimaryRing_of_injective`) is *not* available here: it
runs Mewborn–Winton on ACC for **left** annihilators, which right Noetherian-ness does not
supply. -/
theorem isNilpotent_jacobson_of_isNoetherianRing_op (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) : IsNilpotent (Ring.jacobson R) := by
  have hnoeth : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ := isNoetherianRing_iff.mp hN
  -- The ascending chain `l(J) ⊆ l(J²) ⊆ ⋯` of right ideals.
  let A : ℕ →o Ideal Rᵐᵒᵖ :=
    ⟨fun n => opRightIdeal _ (mul_mem_leftAnnihilator_pow (R := R) n), by
      intro m n hmn
      exact opRightIdeal_mono (leftAnnihilator_antitone (by
        simpa using (Ideal.pow_le_pow_right (I := Ring.jacobson R) hmn : _ ≤ _)))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth A
  have hstab : A n = A (n + 1) := hn (n + 1) (Nat.le_succ n)
  -- `Jⁿ⁺¹` is a finitely generated right ideal.
  set T : Ideal Rᵐᵒᵖ := opRightIdeal _ (mul_mem_pow_jacobson (R := R) (n + 1)) with hT
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hnoeth.noetherian T)
  set a : Fin k → R := fun i => (s i).unop with ha
  have hsmem : ∀ i, s i ∈ T := fun i => hs ▸ Submodule.subset_span (Set.mem_range_self i)
  have hamem : ∀ i, a i ∈ (Ring.jacobson R) ^ (n + 1) := fun i => hsmem i
  -- `Jⁿ ⊆ Jⁿ⁺¹`, by the double annihilator applied to the two right ideals.
  have hle : ((Ring.jacobson R) ^ n : Ideal R) ≤ (Ring.jacobson R) ^ (n + 1) := by
    intro b hb
    have hkill : ∀ x : R, (∀ i, x * a i = 0) → x * b = 0 := by
      intro x hx
      -- `x` annihilates `Jⁿ⁺¹`, hence (by stabilization) `Jⁿ`, hence `b`.
      have hxT : ∀ z : R, z ∈ (Ring.jacobson R) ^ (n + 1) → x * z = 0 := by
        intro z hz
        have hzT : MulOpposite.op z ∈ T := hz
        rw [← hs] at hzT
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Rᵐᵒᵖ).mp hzT
        have hzeq : z = ∑ i, a i * (c i).unop := by
          have := congrArg MulOpposite.unop hc
          simpa [ha, Finset.unop_sum, MulOpposite.smul_eq_mul_unop] using this.symm
        rw [hzeq, Finset.mul_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hx i, zero_mul]
      have hmemA : MulOpposite.op x ∈ A (n + 1) := mem_leftAnnihilator.mpr fun z hz => hxT z hz
      rw [← hstab] at hmemA
      exact mem_leftAnnihilator.mp hmemA b hb
    obtain ⟨c, hc⟩ := exists_sum_of_leftAnn_le inj hkill
    rw [hc]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hamem i)
  -- Nakayama, in `Rᵐᵒᵖ`: `Jⁿ = Jⁿ⁺¹ = Jⁿ · J`, and `Jⁿ` is a finitely generated right ideal.
  set N : Ideal Rᵐᵒᵖ := opRightIdeal _ (mul_mem_pow_jacobson (R := R) n) with hNdef
  have hfg : N.FG := hnoeth.noetherian N
  have hsmul : N ≤ Ring.jacobson Rᵐᵒᵖ • N := by
    intro y hy
    have hy' : y.unop ∈ (Ring.jacobson R) ^ n := hy
    have hy'' : y.unop ∈ ((Ring.jacobson R) ^ n : Ideal R) * Ring.jacobson R := by
      rw [← Submodule.pow_succ]
      exact hle hy'
    have hgoal : ∀ w : R, w ∈ ((Ring.jacobson R) ^ n : Ideal R) * Ring.jacobson R →
        MulOpposite.op w ∈ Ring.jacobson Rᵐᵒᵖ • N := by
      intro w hw
      refine Submodule.mul_induction_on hw (fun p hp q hq => ?_) (fun x z hx hz => ?_)
      · have hq' : MulOpposite.op q ∈ Ring.jacobson Rᵐᵒᵖ :=
          TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hq
        have hp' : MulOpposite.op p ∈ N := hp
        have hmem := Submodule.smul_mem_smul (r := MulOpposite.op q) hq' hp'
        rwa [show MulOpposite.op q • MulOpposite.op p = MulOpposite.op (p * q) by
          rw [smul_eq_mul, ← MulOpposite.op_mul]] at hmem
      · rw [MulOpposite.op_add]
        exact Submodule.add_mem _ hx hz
    have := hgoal y.unop hy''
    rwa [MulOpposite.op_unop] at this
  have hbot : N = ⊥ := Submodule.FG.eq_bot_of_le_jacobson_smul hfg hsmul
  refine ⟨n, ?_⟩
  rw [Submodule.zero_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  have : MulOpposite.op z ∈ N := hz
  rw [hbot, Submodule.mem_bot] at this
  simpa using congrArg MulOpposite.unop this

/-- **`R ⧸ J` is semisimple for a right Noetherian, left self-injective ring.**

The Utumi core (`exists_isEssential_leftAnnihilator_sub` together with `Z(_R R) ⊆ J`,
`mem_jacobson_of_isEssential_leftAnnihilator`) makes `R ⧸ J` von Neumann regular using `inj`
alone, with no chain condition at all.  Von Neumann regularity is a left-right symmetric
condition, so the same computation exhibits `Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)` as von Neumann regular; it is
Noetherian by `hN`, hence semisimple, and semisimplicity of the quotient by the radical transports
back across `MulOpposite`. -/
theorem isSemisimpleRing_quotient_jacobson_of_injective (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  rw [← TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff]
  have := hN
  have _hnoeth : IsNoetherianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isNoetherianRing_of_surjective Rᵐᵒᵖ _ (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ))
      Ideal.Quotient.mk_surjective
  refine isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular fun w => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨x, hx⟩ := exists_isEssential_leftAnnihilator_sub inj y.unop
  have hmem : y.unop - y.unop * x * y.unop ∈ Ring.jacobson R :=
    mem_jacobson_of_isEssential_leftAnnihilator inj hx
  refine ⟨Ideal.Quotient.mk _ (MulOpposite.op x), ?_⟩
  have hop : y - y * MulOpposite.op x * y ∈ Ring.jacobson Rᵐᵒᵖ := by
    have : MulOpposite.op (y.unop - y.unop * x * y.unop) ∈ Ring.jacobson Rᵐᵒᵖ :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hmem
    simpa [MulOpposite.op_mul, MulOpposite.op_sub, mul_assoc] using this
  have h0 : Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) (y - y * MulOpposite.op x * y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hop
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  exact h0

/-- **A right Noetherian, left self-injective ring is semiprimary** — the mixed-handed form of
Faith's theorem, Lam (15.1), Step 3, applied to the opposite ring. This supplies the input in
place of
`P19.isSemiprimaryRing_of_injective`, which needs the chain condition on the same side as the
injectivity. -/
theorem isSemiprimaryRing_of_injective_of_isNoetherianRing_op (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) : IsSemiprimaryRing R where
  isSemisimpleRing := isSemisimpleRing_quotient_jacobson_of_injective hN inj
  isNilpotent := isNilpotent_jacobson_of_isNoetherianRing_op hN inj

end Semiprimary

section Kasch

variable {R : Type u} [Ring R]

/-- **The left Kasch condition for a right Noetherian, left self-injective ring**: every maximal
left ideal has a nonzero right annihilator, equivalently every simple left module embeds in
`_R R`.

This is the Nakayama permutation of `DartLean/Slop/Injectivity/NakayamaPermutation.lean`, which
    needs only
semiprimarity (supplied by `isSemiprimaryRing_of_injective_of_isNoetherianRing_op`) and left
self-injectivity — not left Artinian-ness, which at this point of the argument is still the thing
being proved. -/
theorem kasch_of_injective_of_isNoetherianRing_op (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) (m : Ideal R) (hm : m.IsMaximal) :
    ∃ c : R, c ≠ 0 ∧ ∀ x ∈ m, x * c = 0 :=
  have : IsSemiprimaryRing R := isSemiprimaryRing_of_injective_of_isNoetherianRing_op hN inj
  exists_ne_zero_forall_mul_eq_zero_of_injective inj m hm

/-- **`l(r(𝔄)) = 𝔄` for every left ideal `𝔄` of a right Noetherian, left self-injective ring** —
Lam (15.1)'s condition (3b), i.e. DART's `PROP_000091` on the left.

Given the left Kasch condition this is the classical "`_R R` is a cogenerator" argument
(`P19.mem_of_forall_mul_eq_zero`), which uses no chain condition at all once the maximal left
ideal avoiding a given element is produced by Zorn's lemma rather than by ACC. -/
theorem P91_left_of_isNoetherianRing_op_of_injective (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) : P91.left R := by
  intro L
  ext b
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun hb => P19.mem_of_forall_mul_eq_zero inj
      (kasch_of_injective_of_isNoetherianRing_op hN inj) hb,
    fun hb y hy => hy b hb⟩

/-- **Right Noetherian + left self-injective ⟹ left Artinian.**

By `P91_left_of_isNoetherianRing_op_of_injective` the map `𝔄 ↦ r(𝔄)` from left ideals to right
ideals is injective (it is undone by `l`) and antitone, hence strictly antitone; so `hN`'s ACC on
right ideals transports to DCC on left ideals.  This is `isArtinianRing_of_P91_left`, shared
verbatim with `T79`. -/
theorem isArtinianRing_of_isNoetherianRing_op_of_injective (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) : IsArtinianRing R :=
  isArtinianRing_of_P91_left hN (P91_left_of_isNoetherianRing_op_of_injective hN inj)

/-- **Faith's mixed-handed theorem: a right Noetherian, left self-injective ring is left
Noetherian.** Apply (2) ⟹ (1) of Lam, *Lectures on Modules and Rings*, Theorem 15.1, p. 409,
to the opposite ring. This is DaRT's `CITE_000010` for `LOG_000078`. Left Artinianity
comes from the double-annihilator
condition, and Hopkins–Levitzki converts it back to left Noetherian-ness. -/
theorem isNoetherianRing_of_isNoetherianRing_op_of_injective (hN : IsNoetherianRing Rᵐᵒᵖ)
    (inj : Module.Injective R R) : IsNoetherianRing R :=
  have : IsArtinianRing R := isArtinianRing_of_isNoetherianRing_op_of_injective hN inj
  inferInstance

end Kasch

end DartLean
