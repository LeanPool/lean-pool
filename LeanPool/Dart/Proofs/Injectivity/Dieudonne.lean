/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.QuasiFrobenius.DualRing
public import LeanPool.Dart.Proofs.RingProperties.P18.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import Mathlib.RingTheory.Length
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-! # Dieudonné's length count for rings with simple socles on both sides

The result formalized here is the specialization to *simple* socles of Dieudonné's characterization
of quasi-Frobenius rings, Lam, *Lectures on Modules and Rings*, GTM 189, (16.2) p. 423:

> An artinian ring `R` is QF iff the dual of any simple 1-sided `R`-module is either `(0)` or
> simple.

It is the engine behind Lam's Exercise (16.1), p. 453 — *a local artinian ring is QF iff both of its
socles are simple* — which is DART's `LOG_000564` (`T564`).

**The formalization drops the locality hypothesis.**  Nothing below uses `IsLocalRing`: all that is
needed is that `R` is artinian on both sides and that `soc(_R R)` and `soc(R_R)` are simple.  (This
is not a strengthening of DART's rule, which is an *equivalence*: its other direction — Frobenius ⟹
simple socles — genuinely needs locality, `M₂(k)` being Frobenius with socle `M₂(k)`.  It does mean
that "local" is redundant in the forward direction.)

## The argument

Write `l(-)`/`r(-)` for the one-sided annihilators (`lAnn`/`rAnn` of
`DartLean/Slop/QuasiFrobenius/DualRing.lean`) and `J = J(R)`.

1. **The two socles coincide** (`socle_eq_socleRight`).  Both `soc(_R R) = r(J)` and
   `soc(R_R) = l(J)` are two-sided ideals, and their intersection is nonzero because it contains
   `J^{n-1}` for the least `n` with `J^n = 0` (`J` is nilpotent, `R` being semiprimary).  A nonzero
   two-sided ideal inside `r(J)` is all of it when `r(J)` is left simple, and likewise on the right;
   hence `r(J) = l(J)`.  This is where *both* simplicity hypotheses enter, and it is the only place
   the argument could fail: Lam's Exercise (16.2), p. 454, exhibits a local artinian ring with
   `soc(_R R)` simple and `soc(R_R)` of length `n > 1`.

2. **The Dieudonné inequality** (`length_lAnn_add_length_le`).
   `φ(A) := length(_R l(A)) + length(A_R)` is monotone on right ideals.  It suffices to check this
   when `A ⋖ C`; writing `C = A + cR`, the map `x ↦ x c` sends `l(A)` into `l(J) = soc(_R R)`
   (because `c J ⊆ A`) with kernel `l(C)`, so `length(l(A)) ≤ length(l(C)) + 1` by simplicity of the
   socle, while `length(A) + 1 ≤ length(C)`.  This is Lam's Lemma (16.1) p. 422 with the dual
   `(C/A)^* ≅ soc(R_R)` computed by hand.  `length_rAnn_add_length_le` is the mirror statement.

3. **Both double-annihilator conditions** (`isLeftDualRing_of_isSimpleModule_socle`,
   `isRightDualRing_of_isSimpleModule_socle`).  Monotonicity of `φ` between `⊥` and `⊤` gives
   `length(_R R) ≤ length(R_R)`, its mirror `ψ` gives the reverse, so both are a common `n` and
   `φ ≡ ψ ≡ n`.  Then `length(r(l(T))) = n - length(l(T)) = length(T)` forces `r(l(T)) = T`, and
   symmetrically `l(r(L)) = L`.

`P19_of_isNoetherianRing_of_dual` (Lam (15.1), already formalized in
`DartLean/Slop/RingProperties/P19/Def.lean`) then upgrades this to quasi-Frobenius:
`P19_of_isSimpleModule_socle`.
-/

@[expose] public section

namespace DartLean

universe u



namespace Dieudonne

variable {R : Type u} [Ring R]

/-! ### Right modules of `R` as `Rᵐᵒᵖ`-modules -/

theorem isArtinian_op_self [IsArtinianRing Rᵐᵒᵖ] : IsArtinian Rᵐᵒᵖ R :=
  isArtinian_of_linearEquiv (unopLinearEquiv R)

theorem isNoetherian_op_self [IsArtinianRing Rᵐᵒᵖ] : IsNoetherian Rᵐᵒᵖ R :=
  isNoetherian_of_linearEquiv (unopLinearEquiv R)

/-- A two-sided ideal of `R`, read as a left ideal of `Rᵐᵒᵖ`. -/
def opOfTwoSided (I : Ideal R) (h : ∀ x ∈ I, ∀ a : R, x * a ∈ I) : Ideal Rᵐᵒᵖ where
  carrier := {y : Rᵐᵒᵖ | y.unop ∈ I}
  zero_mem' := I.zero_mem
  add_mem' ha hb := I.add_mem ha hb
  smul_mem' c _x hx := h _ hx c.unop

@[simp] theorem mem_opOfTwoSided {I : Ideal R} {h} {y : Rᵐᵒᵖ} :
    y ∈ opOfTwoSided I h ↔ y.unop ∈ I := Iff.rfl

/-- The socle of `R` as a *right* module, as a submodule of `R` over `Rᵐᵒᵖ`. -/
def socleR (R : Type u) [Ring R] : Submodule Rᵐᵒᵖ R :=
  Submodule.map (unopLinearEquiv R : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R) (Ring.socle Rᵐᵒᵖ)

@[simp] theorem mem_socleR {x : R} : x ∈ socleR R ↔ MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ := by
  rw [socleR, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro h
    exact ⟨MulOpposite.op x, h, rfl⟩

theorem isSimpleModule_socleR (h : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ)) :
    IsSimpleModule Rᵐᵒᵖ ↥(socleR R) := by
  have := h
  exact IsSimpleModule.congr
    (Submodule.equivMapOfInjective (unopLinearEquiv R : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R)
      (unopLinearEquiv R).injective (Ring.socle Rᵐᵒᵖ)).symm

/-! ### Annihilators of principal one-sided ideals -/

theorem mem_lAnn_span_singleton {c x : R} :
    x ∈ lAnn (Submodule.span Rᵐᵒᵖ {c}) ↔ x * c = 0 := by
  refine ⟨fun h => h c (Submodule.subset_span rfl), fun h t ht => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ht
  change x * (c * r.unop) = 0
  rw [← mul_assoc, h, zero_mul]

theorem mem_rAnn_span_singleton {c y : R} :
    y ∈ rAnn (Ideal.span {c} : Ideal R) ↔ c * y = 0 := by
  refine ⟨fun h => h c (Ideal.subset_span rfl), fun h a ha => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [mul_assoc, h, mul_zero]

/-! ### Step 1: the two socles coincide -/

/-- **The two-sided socle is nonzero**: for the least `n` with `J(R)ⁿ = 0`, any nonzero element of
`J(R)ⁿ⁻¹` is annihilated by `J(R)` on both sides.  (`J(R)` is nilpotent because an artinian ring is
semiprimary.) -/
theorem exists_ne_zero_jacobson_mul_and_mul_jacobson [Nontrivial R] [IsArtinianRing R] :
    ∃ z : R, z ≠ 0 ∧ (∀ j ∈ Ring.jacobson R, j * z = 0) ∧ (∀ j ∈ Ring.jacobson R, z * j = 0) := by
  suffices h : ∀ n : ℕ, (Ring.jacobson R) ^ n = ⊥ →
      ∃ z : R, z ≠ 0 ∧ (∀ j ∈ Ring.jacobson R, j * z = 0) ∧
        (∀ j ∈ Ring.jacobson R, z * j = 0) by
    obtain ⟨n, hn⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
    exact h n (by rw [← Submodule.zero_eq_bot]; exact hn)
  intro n
  induction n with
  | zero =>
    intro hn
    rw [Submodule.pow_zero, Ideal.one_eq_top] at hn
    have h1 : (1 : R) ∈ (⊥ : Ideal R) := hn ▸ Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact absurd h1 one_ne_zero
  | succ m ih =>
    intro hn
    by_cases hm : (Ring.jacobson R) ^ m = ⊥
    · exact ih hm
    · obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hm
      refine ⟨z, hz0, fun j hj => ?_, fun j hj => ?_⟩
      · have hmem : j * z ∈ (Ring.jacobson R) ^ (m + 1) := by
          rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hj hz
        rw [hn, Ideal.mem_bot] at hmem
        exact hmem
      · have hmem : z * j ∈ (Ring.jacobson R) ^ (m + 1) := by
          rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hz hj
        rw [hn, Ideal.mem_bot] at hmem
        exact hmem

variable (R) in
/-- The right socle `l(J(R)) = {x | x·J(R) = 0}`, as a *left* ideal of `R`. -/
def socleRight : Ideal R := leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)

theorem mem_socleRight {x : R} : x ∈ socleRight R ↔ ∀ j ∈ Ring.jacobson R, x * j = 0 := Iff.rfl

theorem op_mem_socle_op_iff_mem_socleRight [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {x : R} :
    MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ ↔ x ∈ socleRight R :=
  P18.op_mem_socle_op_iff R

theorem socle_mul_mem [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {x : R} (hx : x ∈ Ring.socle R)
    (a : R) : x * a ∈ Ring.socle R := by
  rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal] at hx ⊢
  intro j hj
  rw [← mul_assoc, hx j hj, zero_mul]

theorem socleRight_mul_mem {x : R} (hx : x ∈ socleRight R) (a : R) : x * a ∈ socleRight R := by
  intro j hj
  rw [mul_assoc, hx _ (Ideal.mul_mem_left _ _ hj)]

/-- **The left and the right socle of `R` coincide** as soon as both are simple.

Their intersection is a two-sided ideal, nonzero by
`exists_ne_zero_jacobson_mul_and_mul_jacobson`; being nonzero inside the *left*-simple `soc(_R R)`
it is all of it, and being nonzero inside the *right*-simple `soc(R_R)` it is all of that too. -/
theorem socle_eq_socleRight [Nontrivial R] [IsArtinianRing R]
    (hS : IsSimpleModule R ↥(Ring.socle R)) (hSop : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ)) :
    Ring.socle R = socleRight R := by
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  obtain ⟨z, hz0, hzl, hzr⟩ := exists_ne_zero_jacobson_mul_and_mul_jacobson (R := R)
  have hzS : z ∈ Ring.socle R := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal]
    exact hzl
  set N : Ideal R := Ring.socle R ⊓ socleRight R with hN
  have hzN : z ∈ N := ⟨hzS, hzr⟩
  have hNne : N ≠ ⊥ := fun h => hz0 (by rw [h, Ideal.mem_bot] at hzN; exact hzN)
  have hN2 : ∀ x ∈ N, ∀ a : R, x * a ∈ N := fun x hx a =>
    ⟨socle_mul_mem hx.1 a, socleRight_mul_mem hx.2 a⟩
  -- `N = soc(_R R)`, by simplicity on the left.
  have hNleft : N = Ring.socle R := by
    rcases lt_or_eq_of_le (inf_le_left : N ≤ Ring.socle R) with hlt | heq
    · exact absurd ((isSimpleModule_iff_isAtom.mp hS).2 N hlt) hNne
    · exact heq
  -- `N = soc(R_R)`, by simplicity on the right.
  have hNright : N = socleRight R := by
    set Nop : Ideal Rᵐᵒᵖ := opOfTwoSided N hN2 with hNop
    have hle : Nop ≤ Ring.socle Rᵐᵒᵖ := by
      intro y hy
      have : y.unop ∈ socleRight R := (hy : y.unop ∈ N).2
      rw [← MulOpposite.op_unop y]
      exact op_mem_socle_op_iff_mem_socleRight.mpr this
    have hNopne : Nop ≠ ⊥ := by
      intro h
      refine hz0 ?_
      have : MulOpposite.op z ∈ Nop := hzN
      rw [h, Ideal.mem_bot] at this
      simpa using this
    have hNopeq : Nop = Ring.socle Rᵐᵒᵖ := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact absurd ((isSimpleModule_iff_isAtom.mp hSop).2 Nop hlt) hNopne
      · exact heq
    refine le_antisymm inf_le_right fun y hy => ?_
    have : MulOpposite.op y ∈ Ring.socle Rᵐᵒᵖ := op_mem_socle_op_iff_mem_socleRight.mpr hy
    rw [← hNopeq] at this
    exact this
  rw [← hNleft, hNright]

theorem mem_socleR_iff [Nontrivial R] [IsArtinianRing R]
    (hS : IsSimpleModule R ↥(Ring.socle R)) (hSop : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ)) {x :
      R} :
    x ∈ socleR R ↔ x ∈ Ring.socle R := by
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  rw [mem_socleR, op_mem_socle_op_iff_mem_socleRight, ← socle_eq_socleRight hS hSop]

/-! ### Step 2: the Dieudonné inequality -/

/-- **Lam (16.1)/(16.2), right-hand form.**  `A ↦ length(_R l(A)) + length(A_R)` is monotone on the
lattice of right ideals of a two-sided artinian ring with simple socles. -/
theorem length_lAnn_add_length_le [Nontrivial R] [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hS : IsSimpleModule R ↥(Ring.socle R)) (hSop : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ))
    {A B : Submodule Rᵐᵒᵖ R} (hAB : A ≤ B) :
    Module.length R ↥(lAnn A) + Module.length Rᵐᵒᵖ ↥A ≤
      Module.length R ↥(lAnn B) + Module.length Rᵐᵒᵖ ↥B := by
  have : IsArtinian Rᵐᵒᵖ R := isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_op_self
  have hsoc : Ring.socle R = socleRight R := socle_eq_socleRight hS hSop
  revert hAB
  refine IsNoetherian.induction (R := Rᵐᵒᵖ) (M := R)
    (P := fun A => A ≤ B → Module.length R ↥(lAnn A) + Module.length Rᵐᵒᵖ ↥A ≤
      Module.length R ↥(lAnn B) + Module.length Rᵐᵒᵖ ↥B) (fun A ih hAB => ?_) A
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · exact le_rfl
  obtain ⟨C, hCmem, hmin⟩ :=
    IsArtinian.set_has_minimal (R := Rᵐᵒᵖ) (M := R) {D | A < D ∧ D ≤ B} ⟨B, hlt, le_rfl⟩
  obtain ⟨hAC, hCB⟩ := hCmem
  obtain ⟨c, hcC, hcA⟩ := IsConcreteLE.exists_of_lt hAC
  -- `C = A + cR`
  have hspan : A ⊔ Submodule.span Rᵐᵒᵖ {c} = C := by
    have hle : A ⊔ Submodule.span Rᵐᵒᵖ {c} ≤ C :=
      sup_le hAC.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcC))
    have hlt' : A < A ⊔ Submodule.span Rᵐᵒᵖ {c} := by
      refine lt_of_le_of_ne le_sup_left fun h => hcA ?_
      have hmem : c ∈ A ⊔ Submodule.span Rᵐᵒᵖ {c} :=
        Submodule.mem_sup_right (Submodule.subset_span rfl)
      rwa [← h] at hmem
    rcases eq_or_lt_of_le hle with h | h
    · exact h
    · exact absurd h (hmin _ ⟨hlt', hle.trans hCB⟩)
  -- `c J ⊆ A`
  have hcJ : ∀ j ∈ Ring.jacobson R, c * j ∈ A := by
    intro j hj
    have hcjC : c * j ∈ C := C.smul_mem (MulOpposite.op j) hcC
    set D := A ⊔ Submodule.span Rᵐᵒᵖ {c * j} with hD
    have hDC : D ≤ C :=
      sup_le hAC.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcjC))
    have hAD : ¬ A < D := by
      intro hADlt
      have hDeqC : D = C := by
        rcases eq_or_lt_of_le hDC with h | h
        · exact h
        · exact absurd h (hmin _ ⟨hADlt, hDC.trans hCB⟩)
      have hcD : c ∈ D := hDeqC ▸ hcC
      obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp hcD
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hv' : (r • (c * j) : R) = c * (j * r.unop) := by
        change c * j * r.unop = c * (j * r.unop)
        rw [mul_assoc]
      have hkey : c * (1 - j * r.unop) = a := by
        rw [mul_sub, mul_one, ← hv']
        exact sub_eq_of_eq_add hav.symm
      have hunit : IsUnit (1 - j * r.unop) := by
        rw [sub_eq_add_neg]
        simpa using
          TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
            (neg_mem (Ideal.mul_mem_right _ _ hj)) 1
      obtain ⟨w, hw⟩ := hunit.exists_right_inv
      refine hcA ?_
      have hcw : c = a * w := by rw [← hkey, mul_assoc, hw, mul_one]
      rw [hcw]
      exact A.smul_mem (MulOpposite.op w) ha
    have hDA : D ≤ A := by
      rcases eq_or_lt_of_le (le_sup_left : A ≤ D) with h | h
      · exact h.ge
      · exact absurd h hAD
    exact hDA (Submodule.mem_sup_right (Submodule.subset_span rfl))
  -- the left-linear map `x ↦ x c` on `l(A)`
  set ξ : ↥(lAnn A) →ₗ[R] R := (LinearMap.mulRight R c).comp (lAnn A).subtype with hξ
  have hrange : LinearMap.range ξ ≤ Ring.socle R := by
    rintro _ ⟨x, rfl⟩
    rw [hsoc]
    intro j hj
    change (x : R) * c * j = 0
    rw [mul_assoc]
    exact x.property _ (hcJ j hj)
  have hCle : lAnn C ≤ lAnn A := lAnn_antitone hAC.le
  have hker : LinearMap.ker ξ = Submodule.comap (lAnn A).subtype (lAnn C) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, ← hspan, lAnn_sup]
    change (x : R) * c = 0 ↔ _
    exact ⟨fun h => ⟨x.property, mem_lAnn_span_singleton.mpr h⟩, fun h =>
      mem_lAnn_span_singleton.mp h.2⟩
  have hkerlen : Module.length R ↥(LinearMap.ker ξ) = Module.length R ↥(lAnn C) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hCle).length_eq
  have hsplit : Module.length R ↥(lAnn A)
      = Module.length R ↥(LinearMap.ker ξ) + Module.length R ↥(LinearMap.range ξ) :=
    Module.length_eq_add_of_exact (LinearMap.ker ξ).subtype ξ.rangeRestrict
      (Submodule.injective_subtype _) ξ.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hrangelen : Module.length R ↥(LinearMap.range ξ) ≤ 1 :=
    le_trans
      (Module.length_le_of_injective (Submodule.inclusion hrange)
        (Submodule.inclusion_injective _))
      (le_of_eq (Module.length_eq_one_iff.mpr hS))
  have hAClen : Module.length Rᵐᵒᵖ ↥A + 1 ≤ Module.length Rᵐᵒᵖ ↥C := by
    rw [Module.length_submodule, Module.length_submodule]
    exact Order.height_add_one_le hAC
  calc Module.length R ↥(lAnn A) + Module.length Rᵐᵒᵖ ↥A
      = Module.length R ↥(lAnn C) + Module.length R ↥(LinearMap.range ξ)
          + Module.length Rᵐᵒᵖ ↥A := by rw [hsplit, hkerlen]
    _ ≤ Module.length R ↥(lAnn C) + 1 + Module.length Rᵐᵒᵖ ↥A := by gcongr
    _ = Module.length R ↥(lAnn C) + (Module.length Rᵐᵒᵖ ↥A + 1) := by
        rw [add_assoc, add_comm (1 : ℕ∞)]
    _ ≤ Module.length R ↥(lAnn C) + Module.length Rᵐᵒᵖ ↥C := by gcongr
    _ ≤ Module.length R ↥(lAnn B) + Module.length Rᵐᵒᵖ ↥B := ih C hAC hCB

/-- The mirror of `length_lAnn_add_length_le`: `L ↦ length(r(L)_R) + length(_R L)` is monotone on
the lattice of left ideals. -/
theorem length_rAnn_add_length_le [Nontrivial R] [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hS : IsSimpleModule R ↥(Ring.socle R)) (hSop : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ))
    {L M : Ideal R} (hLM : L ≤ M) :
    Module.length Rᵐᵒᵖ ↥(rAnn L) + Module.length R ↥L ≤
      Module.length Rᵐᵒᵖ ↥(rAnn M) + Module.length R ↥M := by
  have : IsArtinian Rᵐᵒᵖ R := isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_op_self
  have hsimpR : IsSimpleModule Rᵐᵒᵖ ↥(socleR R) := isSimpleModule_socleR hSop
  revert hLM
  refine IsNoetherian.induction (R := R) (M := R)
    (P := fun L => L ≤ M → Module.length Rᵐᵒᵖ ↥(rAnn L) + Module.length R ↥L ≤
      Module.length Rᵐᵒᵖ ↥(rAnn M) + Module.length R ↥M) (fun L ih hLM => ?_) L
  rcases eq_or_lt_of_le hLM with rfl | hlt
  · exact le_rfl
  obtain ⟨C, hCmem, hmin⟩ :=
    IsArtinian.set_has_minimal (R := R) (M := R) {D | L < D ∧ D ≤ M} ⟨M, hlt, le_rfl⟩
  obtain ⟨hLC, hCM⟩ := hCmem
  obtain ⟨c, hcC, hcL⟩ := IsConcreteLE.exists_of_lt hLC
  have hspan : L ⊔ Ideal.span {c} = C := by
    have hle : L ⊔ Ideal.span {c} ≤ C :=
      sup_le hLC.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcC))
    have hlt' : L < L ⊔ Ideal.span {c} := by
      refine lt_of_le_of_ne le_sup_left fun h => hcL ?_
      have hmem : c ∈ L ⊔ Ideal.span {c} := Submodule.mem_sup_right (Ideal.subset_span rfl)
      rwa [← h] at hmem
    rcases eq_or_lt_of_le hle with h | h
    · exact h
    · exact absurd h (hmin _ ⟨hlt', hle.trans hCM⟩)
  have hJc : ∀ j ∈ Ring.jacobson R, j * c ∈ L := by
    intro j hj
    have hjcC : j * c ∈ C := C.smul_mem j hcC
    set D := L ⊔ Ideal.span {j * c} with hD
    have hDC : D ≤ C := sup_le hLC.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hjcC))
    have hLD : ¬ L < D := by
      intro hLDlt
      have hDeqC : D = C := by
        rcases eq_or_lt_of_le hDC with h | h
        · exact h
        · exact absurd h (hmin _ ⟨hLDlt, hDC.trans hCM⟩)
      have hcD : c ∈ D := hDeqC ▸ hcC
      obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp hcD
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      have hv' : r * (j * c) = r * j * c := (mul_assoc r j c).symm
      have hkey : (1 - r * j) * c = a := by
        rw [sub_mul, one_mul, ← hv']
        exact sub_eq_of_eq_add hav.symm
      have hunit : IsUnit (1 - r * j) := by
        rw [sub_eq_add_neg, ← neg_mul]
        exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-r)
      obtain ⟨w, hw⟩ := hunit.exists_left_inv
      refine hcL ?_
      have hcw : c = w * a := by rw [← hkey, ← mul_assoc, hw, one_mul]
      rw [hcw]
      exact L.smul_mem w ha
    have hDL : D ≤ L := by
      rcases eq_or_lt_of_le (le_sup_left : L ≤ D) with h | h
      · exact h.ge
      · exact absurd h hLD
    exact hDL (Submodule.mem_sup_right (Ideal.subset_span rfl))
  -- the right-linear map `y ↦ c y` on `r(L)`
  set ξ : ↥(rAnn L) →ₗ[Rᵐᵒᵖ] R :=
    { toFun := fun y => c * (y : R)
      map_add' := fun y z => by simp [mul_add]
      map_smul' := fun a y => (mul_assoc c (y : R) a.unop).symm } with hξ
  have hrange : LinearMap.range ξ ≤ socleR R := by
    rintro _ ⟨y, rfl⟩
    rw [mem_socleR_iff hS hSop, socle_eq_rightAnnihilatorIdeal_jacobson R,
      mem_rightAnnihilatorIdeal]
    intro j hj
    change j * (c * (y : R)) = 0
    rw [← mul_assoc]
    exact y.property _ (hJc j hj)
  have hCle : rAnn C ≤ rAnn L := rAnn_antitone hLC.le
  have hker : LinearMap.ker ξ = Submodule.comap (rAnn L).subtype (rAnn C) := by
    ext y
    rw [LinearMap.mem_ker, Submodule.mem_comap, ← hspan, rAnn_sup]
    change c * (y : R) = 0 ↔ _
    exact ⟨fun h => ⟨y.property, mem_rAnn_span_singleton.mpr h⟩, fun h =>
      mem_rAnn_span_singleton.mp h.2⟩
  have hkerlen : Module.length Rᵐᵒᵖ ↥(LinearMap.ker ξ) = Module.length Rᵐᵒᵖ ↥(rAnn C) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hCle).length_eq
  have hsplit : Module.length Rᵐᵒᵖ ↥(rAnn L)
      = Module.length Rᵐᵒᵖ ↥(LinearMap.ker ξ) + Module.length Rᵐᵒᵖ ↥(LinearMap.range ξ) :=
    Module.length_eq_add_of_exact (LinearMap.ker ξ).subtype ξ.rangeRestrict
      (Submodule.injective_subtype _) ξ.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hrangelen : Module.length Rᵐᵒᵖ ↥(LinearMap.range ξ) ≤ 1 :=
    le_trans
      (Module.length_le_of_injective (Submodule.inclusion hrange)
        (Submodule.inclusion_injective _))
      (le_of_eq (Module.length_eq_one_iff.mpr hsimpR))
  have hLClen : Module.length R ↥L + 1 ≤ Module.length R ↥C := by
    rw [Module.length_submodule, Module.length_submodule]
    exact Order.height_add_one_le hLC
  calc Module.length Rᵐᵒᵖ ↥(rAnn L) + Module.length R ↥L
      = Module.length Rᵐᵒᵖ ↥(rAnn C) + Module.length Rᵐᵒᵖ ↥(LinearMap.range ξ)
          + Module.length R ↥L := by rw [hsplit, hkerlen]
    _ ≤ Module.length Rᵐᵒᵖ ↥(rAnn C) + 1 + Module.length R ↥L := by gcongr
    _ = Module.length Rᵐᵒᵖ ↥(rAnn C) + (Module.length R ↥L + 1) := by
        rw [add_assoc, add_comm (1 : ℕ∞)]
    _ ≤ Module.length Rᵐᵒᵖ ↥(rAnn C) + Module.length R ↥C := by gcongr
    _ ≤ Module.length Rᵐᵒᵖ ↥(rAnn M) + Module.length R ↥M := ih C hLC hCM

/-! ### Step 3: the double-annihilator conditions -/

section Dual

variable (R) in
theorem length_lAnn_bot :
    Module.length R ↥(lAnn (⊥ : Submodule Rᵐᵒᵖ R)) = Module.length R R := by
  rw [Module.length_submodule, lAnn_bot, ← Module.length_eq_height]

variable (R) in
theorem length_lAnn_top : Module.length R ↥(lAnn (⊤ : Submodule Rᵐᵒᵖ R)) = 0 := by
  rw [Module.length_submodule, lAnn_top, ← Module.length_submodule, Module.length_bot]

variable (R) in
theorem length_rAnn_bot :
    Module.length Rᵐᵒᵖ ↥(rAnn (⊥ : Ideal R)) = Module.length Rᵐᵒᵖ R := by
  rw [Module.length_submodule, rAnn_bot, ← Module.length_eq_height]

variable (R) in
theorem length_rAnn_top : Module.length Rᵐᵒᵖ ↥(rAnn (⊤ : Ideal R)) = 0 := by
  rw [Module.length_submodule, rAnn_top, ← Module.length_submodule, Module.length_bot]

variable [Nontrivial R] [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
variable (hS : IsSimpleModule R ↥(Ring.socle R)) (hSop : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ))

include hS hSop

/-- The two one-sided lengths of `R` agree. -/
theorem length_eq_length_op : Module.length R R = Module.length Rᵐᵒᵖ R := by
  have h1 := length_lAnn_add_length_le hS hSop (bot_le : (⊥ : Submodule Rᵐᵒᵖ R) ≤ ⊤)
  have h2 := length_rAnn_add_length_le hS hSop (bot_le : (⊥ : Ideal R) ≤ ⊤)
  rw [length_lAnn_bot, length_lAnn_top, Module.length_bot, Module.length_top, add_zero,
    zero_add] at h1
  rw [length_rAnn_bot, length_rAnn_top, Module.length_bot, Module.length_top, add_zero,
    zero_add] at h2
  exact le_antisymm h1 h2

theorem length_lAnn_add_length_eq (T : Submodule Rᵐᵒᵖ R) :
    Module.length R ↥(lAnn T) + Module.length Rᵐᵒᵖ ↥T = Module.length R R := by
  have h1 := length_lAnn_add_length_le hS hSop (bot_le : (⊥ : Submodule Rᵐᵒᵖ R) ≤ T)
  have h2 := length_lAnn_add_length_le hS hSop (le_top : T ≤ ⊤)
  rw [length_lAnn_bot, Module.length_bot, add_zero] at h1
  rw [length_lAnn_top, Module.length_top, zero_add] at h2
  exact le_antisymm (h2.trans (length_eq_length_op hS hSop).ge) h1

theorem length_rAnn_add_length_eq (L : Ideal R) :
    Module.length Rᵐᵒᵖ ↥(rAnn L) + Module.length R ↥L = Module.length R R := by
  have h1 := length_rAnn_add_length_le hS hSop (bot_le : (⊥ : Ideal R) ≤ L)
  have h2 := length_rAnn_add_length_le hS hSop (le_top : L ≤ ⊤)
  rw [length_rAnn_bot, Module.length_bot, add_zero] at h1
  rw [length_rAnn_top, Module.length_top, zero_add] at h2
  exact le_antisymm h2 (h1.trans' (length_eq_length_op hS hSop).le)

/-- **`r(l(T)) = T` for every right ideal `T`.** -/
theorem isRightDualRing_of_isSimpleModule_socle : IsRightDualRing R := by
  have hart : IsArtinian Rᵐᵒᵖ R := isArtinian_op_self
  have hnoe : IsNoetherian Rᵐᵒᵖ R := isNoetherian_op_self
  intro T
  have hle : T ≤ rAnn (lAnn T) := le_rAnn_lAnn T
  have e1 := length_lAnn_add_length_eq hS hSop T
  have e2 := length_rAnn_add_length_eq hS hSop (lAnn T)
  have hfin : Module.length R ↥(lAnn T) ≠ ⊤ := Module.length_ne_top
  have e2' : Module.length R ↥(lAnn T) + Module.length Rᵐᵒᵖ ↥(rAnn (lAnn T))
      = Module.length R R := by rw [add_comm]; exact e2
  have hlen : Module.length Rᵐᵒᵖ ↥T = Module.length Rᵐᵒᵖ ↥(rAnn (lAnn T)) :=
    WithTop.add_left_cancel hfin (e1.trans e2'.symm)
  rcases eq_or_lt_of_le hle with h | h
  · exact h.symm
  · exfalso
    have hh : Order.height T < Order.height (rAnn (lAnn T)) := Submodule.height_strictMono h
    rw [← Module.length_submodule, ← Module.length_submodule] at hh
    exact absurd hlen (ne_of_lt hh)

/-- **`l(r(L)) = L` for every left ideal `L`.** -/
theorem isLeftDualRing_of_isSimpleModule_socle : IsLeftDualRing R := by
  have hart : IsArtinian Rᵐᵒᵖ R := isArtinian_op_self
  have hnoe : IsNoetherian Rᵐᵒᵖ R := isNoetherian_op_self
  intro L
  have hle : L ≤ lAnn (rAnn L) := le_lAnn_rAnn L
  have e1 := length_rAnn_add_length_eq hS hSop L
  have e2 := length_lAnn_add_length_eq hS hSop (rAnn L)
  have hfin : Module.length Rᵐᵒᵖ ↥(rAnn L) ≠ ⊤ := Module.length_ne_top
  have e2' : Module.length Rᵐᵒᵖ ↥(rAnn L) + Module.length R ↥(lAnn (rAnn L))
      = Module.length R R := by rw [add_comm]; exact e2
  have hlen : Module.length R ↥L = Module.length R ↥(lAnn (rAnn L)) :=
    WithTop.add_left_cancel hfin (e1.trans e2'.symm)
  rcases eq_or_lt_of_le hle with h | h
  · exact h.symm
  · exfalso
    have hh : Order.height L < Order.height (lAnn (rAnn L)) := Submodule.height_strictMono h
    rw [← Module.length_submodule, ← Module.length_submodule] at hh
    exact absurd hlen (ne_of_lt hh)

/-- **Lam, *Lectures on Modules and Rings*, Exercise (16.1), p. 453 — the substantive direction:**
a ring that is artinian on both sides and has a simple socle on both sides is quasi-Frobenius.

The two double-annihilator conditions are `isLeftDualRing_of_isSimpleModule_socle` and
`isRightDualRing_of_isSimpleModule_socle`; `P19_of_isNoetherianRing_of_dual` (Lam (15.1)) turns
them into `P19`.  Note that no locality hypothesis is needed here. -/
theorem P19_of_isSimpleModule_socle : P19 R :=
  P19_of_isNoetherianRing_of_dual inferInstance
    (isLeftDualRing_iff.mpr (isLeftDualRing_of_isSimpleModule_socle hS hSop))
    (isRightDualRing_iff.mpr (isRightDualRing_of_isSimpleModule_socle hS hSop))

end Dual

end Dieudonne

end DartLean
