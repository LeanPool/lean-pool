/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.Matrix.CornerMorita
public import LeanPool.Dart.Proofs.Matrix.Morita
public import LeanPool.Dart.Proofs.Products.PiModuleCoatom

/-! # Metaproperties of `P79` (finitely pseudo-Frobenius)

`P79` says: *every finitely generated faithful (left) module is a generator*.  All three of
"finitely generated", "faithful" and "generator" are Morita-invariant properties of a module, so
`P79` is a Morita-invariant property of a ring; `MP8` (full-idempotent corner) is the concrete
half of that, proved here directly through the corner equivalence
`Corner.equivalence : ModuleCat R ≌ ModuleCat eRe` of `DartLean/Slop/Matrix/CornerMorita.lean`.

DART records nothing for `METAPROP_000008`/`PROP_000079`.

## The argument

Let `e` be a full idempotent and `N` a finitely generated faithful `eRe`-module.  Put
`M := Corner.coind he N = Hom_{eRe}(eR, N)`, the quasi-inverse of `M ↦ e • M` on objects, so that
`Corner.subCoindEquiv : e • M ≃ₗ[eRe] N`.  Then

* `M` is finitely generated over `R` — `Corner.finite_of_sub_finite` (an `eRe`-generating set of
  `e • M` already generates `M` over `R`, because `1 = ∑ aᵢ e bᵢ`);
* `M` is **faithful** over `R` — `Corner.faithful_of_sub_faithful` below.  If `r` annihilates `M`
  then every truncation `e t r s e` annihilates `e • M`, hence vanishes; writing
  `r = (∑ aᵢ e bᵢ) r (∑ aⱼ e bⱼ) = ∑ᵢⱼ aᵢ (e bᵢ r aⱼ e) bⱼ` gives `r = 0`.  (This is the concrete
  form of "Morita equivalence matches up the two-sided ideal lattices, compatibly with
  annihilators": `ann_{eRe}(e • M) = e · ann_R(M) · e`.)

So `P79` for `R` gives a surjection `f : Mⁿ ↠ R` of `R`-modules.  Applying `e • -`
(`Corner.subMap_surjective_of_surjective`) and `Corner.subPiEquivGeneral` turns it into a
surjection `Nⁿ ↠ eR` of `eRe`-modules, and right multiplication by `e`
(`Corner.cornerOfSub`) is a further `eRe`-linear surjection `eR ↠ eRe`.  Composing exhibits `N` as
a generator of `eRe`-Mod.

The last step is the module-theoretic content of "a progenerator that is a generator of the
category detects the regular module": `eR` is the image of the regular module `R` under the
equivalence, and `eRe` is a *direct summand* of `eR` as a left `eRe`-module.
-/

@[expose] public section

universe u

namespace DartLean



namespace Corner

variable {R : Type u} [Ring R] {e : R}

section Faithful

variable (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤)

include he hfull in
/-- **Reverse transfer of faithfulness.**  If `e • M` is a faithful `eRe`-module (`e` a *full*
idempotent) then `M` is a faithful `R`-module.

Concretely `ann_{eRe}(e • M) = e · ann_R(M) · e`, and `e I e = 0` forces `I = R e I e R = 0` for a
two-sided ideal `I` when `ReR = R`.  Here that is spelled out with the finite fullness equation
`1 = ∑ aᵢ e bᵢ` (`Corner.exists_sum_mul_mul_eq_one`): if `r` annihilates `M` then
`proj he (t * r * s) = e t r s e` annihilates `e • M` for all `t, s`, hence is `0`, and
`r = (∑ᵢ aᵢ e bᵢ) · r · (∑ⱼ aⱼ e bⱼ) = ∑ᵢ ∑ⱼ aᵢ · (e bᵢ r aⱼ e) · bⱼ = 0`. -/
theorem faithful_of_sub_faithful {M : Type u} [AddCommGroup M] [Module R M]
    (h : FaithfulSMul he.Corner ↥(sub e M)) : FaithfulSMul R M := by
  classical
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  refine ⟨fun {r₁ r₂} hr => ?_⟩
  rw [← sub_eq_zero]
  set r : R := r₁ - r₂ with hrdef
  have hz : ∀ m : M, r • m = 0 := by
    intro m
    rw [hrdef, sub_smul, hr m, sub_self]
  -- every truncation `e t r s e` kills `e • M`, hence vanishes
  have key : ∀ t s : R, e * (t * r * s) * e = 0 := by
    intro t s
    have hq : proj he (t * r * s) = 0 := by
      refine FaithfulSMul.eq_of_smul_eq_smul (α := ↥(sub e M)) fun x => ?_
      refine Subtype.ext ?_
      rw [sub_smul_val, sub_smul_val, proj_val]
      have hstep : (e * (t * r * s) * e) • (x : M) = (e * t) • (r • ((s * e) • (x : M))) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        noncomm_ring
      rw [hstep, hz, smul_zero, show (0 : he.Corner).val = (0 : R) from rfl, zero_smul]
    have h0 : (proj he (t * r * s)).val = (0 : he.Corner).val :=
      congrArg (fun q : he.Corner => q.val) hq
    rw [proj_val] at h0
    rw [h0]
    rfl
  -- expand `r = 1 * r * 1` with the fullness equation on both sides
  have expand : r = ∑ i, ∑ j, a i * (e * (b i * r * a j) * e) * b j := by
    calc r = (∑ i, a i * e * b i) * r * (∑ j, a j * e * b j) := by
          rw [hsum, one_mul, mul_one]
      _ = ∑ i, ∑ j, a i * (e * (b i * r * a j) * e) * b j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by noncomm_ring
  rw [expand]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [key, mul_zero, zero_mul]

end Faithful

section Pi

variable (he : IsIdempotentElem e) {M : Type u} [AddCommGroup M] [Module R M]

/-- **`sub e` commutes with finite products** (the version of `Corner.subPiEquiv` for an
arbitrary module in place of `R`): `e • (Mⁿ) ≃ (e • M)ⁿ`, since both the `R`-module structure on
`Fin n → M` and the fixed-set description of `sub e` are pointwise. -/
def subPiEquivGeneral (n : ℕ) : ↥(sub e (Fin n → M)) ≃ₗ[he.Corner] (Fin n → ↥(sub e M)) where
  toFun x i := ⟨x.val i, congrFun (sub_smul_self x) i⟩
  invFun y := ⟨fun i => (y i).val, funext fun i => sub_smul_self (y i)⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext rfl

end Pi

section Regular

variable (he : IsIdempotentElem e)

/-- **`eRe` is a direct summand of `eR` as a left `eRe`-module**: right multiplication by `e`
is an `eRe`-linear retraction `eR ↠ eRe` (it is the identity on `eRe`). -/
def cornerOfSub : ↥(sub e R) →ₗ[he.Corner] he.Corner where
  toFun x := ⟨(x : R) * e, (Subsemigroup.mem_corner_iff he).2
    ⟨by rw [← mul_assoc, show e * (x : R) = (x : R) from x.property],
     by rw [mul_assoc, he.eq]⟩⟩
  map_add' x y := Subtype.ext (by
    change ((x : R) + (y : R)) * e = (x : R) * e + (y : R) * e
    rw [add_mul])
  map_smul' q x := Subtype.ext (by
    change ((q : he.Corner).val * (x : R)) * e = (q : he.Corner).val * ((x : R) * e)
    rw [mul_assoc])

theorem cornerOfSub_surjective : Function.Surjective (cornerOfSub he) := by
  intro q
  refine ⟨⟨q.val, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_sub_iff, smul_eq_mul, mul_val he q]
  · change q.val * e = q.val
    exact val_mul he q

end Regular

end Corner

/-- **`MP8` for `P79` (finitely pseudo-Frobenius).**  A full-idempotent corner `eRe` of a (left)
FPF ring is again FPF.

"Finitely generated", "faithful" and "generator" are all invariant under the corner equivalence
`M ↦ e • M`, in the three forms `Corner.finite_of_sub_finite`,
`Corner.faithful_of_sub_faithful` and
`Corner.subMap_surjective_of_surjective`+`Corner.cornerOfSub`; see the module docstring for the
detailed route.

Classically: FPF-ness is a Morita-invariant property of a ring.  Faith–Page, *FPF Ring Theory:
Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series **88** (1984), Ch. 1. -/
@[dart_metaproperty]
theorem MP8_P79 : MP8 P79 := by
  classical
  dsimp [MP8, P79, RingProperty.left]
  intro R _ e he hfull hR N _ _ hfin hfaith
  -- `M := Hom_{eRe}(eR, N)`, the quasi-inverse of `M ↦ e • M`
  have hcoind : ↥(Corner.sub e (Corner.coind he N)) ≃ₗ[he.Corner] N := Corner.subCoindEquiv he
  have hfinN : Module.Finite he.Corner N := hfin
  have hfinsub : Module.Finite he.Corner ↥(Corner.sub e (Corner.coind he N)) :=
    Module.Finite.equiv hcoind.symm
  have hfinM : Module.Finite R (Corner.coind he N) :=
    Corner.finite_of_sub_finite he hfull hfinsub
  have hfaithsub : FaithfulSMul he.Corner ↥(Corner.sub e (Corner.coind he N)) := by
    refine ⟨fun {q₁ q₂} hq => ?_⟩
    refine FaithfulSMul.eq_of_smul_eq_smul (α := N) fun x => ?_
    have := congrArg hcoind (hq (hcoind.symm x))
    rwa [map_smul, map_smul, hcoind.apply_symm_apply] at this
  have hfaithM : FaithfulSMul R (Corner.coind he N) :=
    Corner.faithful_of_sub_faithful he hfull hfaithsub
  obtain ⟨n, f, hf⟩ := hR (Corner.coind he N) hfinM hfaithM
  -- transport the surjection `Mⁿ ↠ R` along `e • -`, then retract `eR ↠ eRe`
  have hsurj : Function.Surjective (Corner.subMap he f) :=
    Corner.subMap_surjective_of_surjective he hfull f hf
  set piEquiv : (Fin n → N) ≃ₗ[he.Corner] (Fin n → ↥(Corner.sub e (Corner.coind he N))) :=
    LinearEquiv.piCongrRight (fun _ => hcoind.symm) with hpiEquiv
  refine ⟨n, (Corner.cornerOfSub he) ∘ₗ (Corner.subMap he f) ∘ₗ
    (Corner.subPiEquivGeneral he n).symm.toLinearMap ∘ₗ piEquiv.toLinearMap, ?_⟩
  exact (Corner.cornerOfSub_surjective he).comp
    (hsurj.comp ((Corner.subPiEquivGeneral he n).symm.surjective.comp piEquiv.surjective))

/-! ## Products (`MP5` / `MP6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000079`).

**`MP5` is TRUE.**  The proof is the module-splitting engine of
    `DartLean/Slop/Products/PiModuleCoatom.lean`
(the `MP5` engine for `P148`, reused for `P75`).  Write `A = ∏ᵢ Rᵢ` and let
`eᵢ = Pi.single i 1` be the coordinate central idempotents.  For an `A`-module `M`, the quotient
`Qᵢ = M ⧸ Ann(eᵢ)` carries an `R i`-module structure on which the two actions agree
(`PiCoatom.smul_eq`: `a • x = aᵢ • x`), and

* `Qᵢ` is finitely generated over `Rᵢ` because the `A`-span and the `Rᵢ`-span of a set of elements
  of `Qᵢ` coincide (`P79.finite_Q`);
* `Qᵢ` is faithful over `Rᵢ` because `rᵢ • Qᵢ = 0` forces `Pi.single i rᵢ` to annihilate `M`
  (`P79.faithful_Q`).

So each factor supplies `gᵢ : Qᵢ^{nᵢ} ↠ Rᵢ`.  Padding to the *uniform* arity
`N = supᵢ nᵢ` — this is the one step that needs `Finite ι` — the maps assemble into a single
`A`-linear `F : Mᴺ →ₗ[A] A`, `F x i = gᵢ (k ↦ [x k])`, which is `A`-linear precisely because `a`
acts on `Qᵢ` as `aᵢ`.  Surjectivity is the simultaneous lifting `x k = ∑ᵢ eᵢ • mᵢₖ`, whose class in
`Qⱼ` is `[mⱼₖ]` since `eᵢ` acts on `Qⱼ` as `δᵢⱼ`.

**`MP6` is FALSE** (infinite products): `not_MP6_P79`. -/

namespace P79

open PiCoatom

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, Ring (R i)]
variable (M : Type u) [AddCommGroup M] [Module (∀ j, R j) M] (i : ι)

/-- `Q R M i` is finitely generated over `R i` as soon as `M` is finitely generated over the
product: an `A`-generating set of `Q R M i` is an `R i`-generating set, because `a` acts as its
`i`-th coordinate. -/
theorem finite_Q (h : Module.Finite (∀ j, R j) M) : Module.Finite (R i) (Q R M i) := by
  have hQ : Module.Finite (∀ j, R j) (Q R M i) := Module.Finite.quotient _ _
  obtain ⟨s, hs⟩ := Module.finite_def.mp hQ
  refine Module.finite_def.mpr ⟨s, le_antisymm le_top fun x _ => ?_⟩
  have hx : x ∈ Submodule.span (∀ j, R j) (s : Set (Q R M i)) := by rw [hs]; trivial
  have hle : Submodule.span (∀ j, R j) (s : Set (Q R M i))
      ≤ toA (Submodule.span (R i) (s : Set (Q R M i))) :=
    Submodule.span_le.mpr fun y hy => Submodule.subset_span hy
  exact hle hx

/-- `Q R M i` is a faithful `R i`-module as soon as `M` is a faithful module over the product:
`rᵢ • Q R M i = 0` makes `Pi.single i rᵢ` annihilate `M`. -/
theorem faithful_Q (h : FaithfulSMul (∀ j, R j) M) : FaithfulSMul (R i) (Q R M i) := by
  refine ⟨fun {a b} hab => ?_⟩
  have hsingle : (Pi.single i a : ∀ j, R j) = Pi.single i b := by
    refine eq_of_smul_eq_smul (M := ∀ j, R j) (α := M) fun m => ?_
    have h1 : (a : R i) • (Submodule.Quotient.mk m : Q R M i)
        = (b : R i) • (Submodule.Quotient.mk m : Q R M i) := hab _
    rw [smul_def, smul_def, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq] at h1
    have h2 : (Pi.single i (1 : R i) : ∀ j, R j) •
        ((Pi.single i a : ∀ j, R j) • m - (Pi.single i b : ∀ j, R j) • m) = 0 := h1
    rw [smul_sub, smul_smul, smul_smul] at h2
    have hone : ∀ c : R i, (Pi.single i (1 : R i) : ∀ j, R j) * Pi.single i c
        = Pi.single i c := fun c => by rw [← piSingle_mul]; simp
    rw [hone, hone, sub_eq_zero] at h2
    exact h2
  simpa using congrFun hsingle i

end P79

/-- **`MP5` is TRUE for `P79`**: a finite product of finitely pseudo-Frobenius rings is finitely
pseudo-Frobenius. -/
@[dart_metaproperty]
theorem MP5_P79 : MP5.{u} P79 := by
  classical
  dsimp [MP5, P79, RingProperty.left]
  intro ι _ _ R _ hR M _ _ hfin hfaith
  cases nonempty_fintype ι
  choose n g hg using fun i =>
    hR i (PiCoatom.Q R M i) (P79.finite_Q R M i hfin) (P79.faithful_Q R M i hfaith)
  set N : ℕ := Finset.univ.sup n with hNdef
  have hle : ∀ i, n i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  set g' : ∀ i, (Fin N → PiCoatom.Q R M i) →ₗ[R i] R i :=
    fun i => (g i).comp (LinearMap.funLeft (R i) _ (Fin.castLE (hle i))) with hg'def
  have hg'surj : ∀ i, Function.Surjective (g' i) := fun i =>
    (hg i).comp (LinearMap.funLeft_surjective_of_injective (R i) _ _
      (Fin.castLE_injective (hle i)))
  -- the assembled map
  have hadd : ∀ (x y : Fin N → M) (i : ι),
      (fun k => (Submodule.Quotient.mk ((x + y) k) : PiCoatom.Q R M i))
        = (fun k => (Submodule.Quotient.mk (x k) : PiCoatom.Q R M i))
          + (fun k => (Submodule.Quotient.mk (y k) : PiCoatom.Q R M i)) := by
    intro x y i
    funext k
    change (Submodule.Quotient.mk (x k + y k) : PiCoatom.Q R M i)
      = Submodule.Quotient.mk (x k) + Submodule.Quotient.mk (y k)
    exact map_add (PiCoatom.ann R M i).mkQ (x k) (y k)
  have hsm : ∀ (a : ∀ j, R j) (x : Fin N → M) (i : ι),
      (fun k => (Submodule.Quotient.mk ((a • x) k) : PiCoatom.Q R M i))
        = (a i) • (fun k => (Submodule.Quotient.mk (x k) : PiCoatom.Q R M i)) := by
    intro a x i
    funext k
    change (Submodule.Quotient.mk (a • x k) : PiCoatom.Q R M i)
      = (a i) • (Submodule.Quotient.mk (x k) : PiCoatom.Q R M i)
    rw [Submodule.Quotient.mk_smul, PiCoatom.smul_eq]
  set F : (Fin N → M) →ₗ[∀ j, R j] (∀ j, R j) :=
    { toFun := fun x i => g' i (fun k => Submodule.Quotient.mk (x k))
      map_add' := fun x y => by funext i; rw [hadd x y i, map_add]; rfl
      map_smul' := fun a x => by funext i; rw [hsm a x i, map_smul]; rfl } with hFdef
  refine ⟨N, F, fun a => ?_⟩
  -- surjectivity, by simultaneous lifting
  choose y hy using fun i => hg'surj i (a i)
  choose m hm using fun (i : ι) (k : Fin N) =>
    Submodule.Quotient.mk_surjective (PiCoatom.ann R M i) (y i k)
  refine ⟨fun k => ∑ i : ι, (Pi.single i (1 : R i) : ∀ j, R j) • m i k, ?_⟩
  funext i
  have hclass : ∀ k : Fin N,
      (Submodule.Quotient.mk (∑ j : ι, (Pi.single j (1 : R j) : ∀ l, R l) • m j k)
        : PiCoatom.Q R M i) = y i k := by
    intro k
    have hsum : (Submodule.Quotient.mk
        (∑ j : ι, (Pi.single j (1 : R j) : ∀ l, R l) • m j k) : PiCoatom.Q R M i)
        = ∑ j : ι, (Submodule.Quotient.mk
            ((Pi.single j (1 : R j) : ∀ l, R l) • m j k) : PiCoatom.Q R M i) :=
      map_sum (PiCoatom.ann R M i).mkQ _ Finset.univ
    have hzero : ∀ j ∈ (Finset.univ : Finset ι), j ≠ i →
        (Submodule.Quotient.mk ((Pi.single j (1 : R j) : ∀ l, R l) • m j k)
          : PiCoatom.Q R M i) = 0 := by
      intro j _ hj
      rw [Submodule.Quotient.mk_smul, PiCoatom.smul_eq]
      simp [Ne.symm hj]
    rw [hsum, Finset.sum_eq_single i hzero (fun hj => absurd (Finset.mem_univ i) hj),
      Submodule.Quotient.mk_smul, PiCoatom.smul_eq]
    simp [hm i k]
  change g' i (fun k => Submodule.Quotient.mk _) = a i
  simp only [hclass]
  exact hy i

/-! ## Morita equivalence and matrix rings (`MP1` / `MP2`) — both **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000079`).

**The literature verdict.**  FPF *is* a Morita invariant, and this is stated and proved in the
standard reference: C. Faith & S. Page, *FPF Ring Theory: Faithful Modules and Generators of
Mod-R*, LMS Lecture Note Series **88**, CUP 1984, **Theorem 1.2D** (p. 1.5):

> A ring `R` is right FPF (FP²F) iff every ring `A` similar to `R` is right FPF (FP²F)

("similar" is Faith–Page's word for Morita equivalent, fixed on p. 1.3), immediately followed by
**Theorem 1.2E**: "The properties (C)FPF and (C)FP²F are Morita invariant."  Their proof is the
one-liner that "finitely generated", "faithful" and "generator" are all categorical: an
equivalence `S : mod-R ≃ mod-A` matches the two-sided ideal lattices compatibly with annihilators,
so `M` is faithful iff `SM` is, and f.g./f.p. are Morita invariant (Anderson–Fuller, *Rings and
Categories of Modules*, p. 92).  So this cell is **not** open — the concern that Morita invariance
of FPF might be an open problem is unfounded; what *is* open in the FPF literature is the
Faith–Menal conjecture and the structure of noncommutative FPF rings, not this.

**What is proved here.**  Both cells get real Lean theorems.  `MP8_P79` (above) is one half of
Morita invariance — the *descent* to a full corner `eRe`.  `Corner.fpf_of_corner` below is the
missing *ascent*: if a full corner `eRe` is FPF then so is `R`.  Together they give `MP2_P79`
(take `R = Mₙ(R₀)` and the full idempotent `E_{i₀i₀}`, whose corner is `R₀` —
`Corner.matrixUnit_full`, `Corner.matrixCornerEquiv`) and then `MP1_P79` for free through
`MP1_of_MP2_and_MP8`.

**The ascent argument** (`Corner.fpf_of_corner`), which is the only new mathematics:
let `e` be full, `S = eRe`, and `M` a finitely generated faithful `R`-module.

* `e • M` is finitely generated over `S` (`Corner.sub_finite_of_finite`) and **faithful** over `S`
  (`Corner.sub_faithful_of_faithful` below: `q · (e • M) = 0` gives `q m = (q e) m = q (e • m) = 0`
  for every `m`, so `q ∈ ann_R M = 0`).  Note this is the *easy* direction — the reverse transfer
  `Corner.faithful_of_sub_faithful` used by `MP8_P79` is the one that needs fullness.
* So FPF for `S` gives an `S`-linear surjection `g : (e • M)^k ↠ S`.  Compose with the inclusion
  `Corner.cornerToSub : S ↪ eR = e • R` and the identification
  `Corner.subPiEquivGeneral : e • (M^k) ≃ (e • M)^k`, and **fullness of the corner functor**
  (`Corner.functor_full`) lifts the result to an honest `R`-linear `f : M^k →ₗ[R] R` with
  `e • f = g`.  In particular `e` itself is in the range of `f`: `f v = e` for some `v`.
* Fullness of `e` in the *idempotent* sense now finishes: `1 = ∑_α aᵢ e bᵢ`
  (`Corner.exists_sum_mul_mul_eq_one`), so `F (u) := ∑_α f(u_α) · bᵢ` on `M^{m·k}` hits every
  `r ∈ R` at `u_{α,t} := (r aᵢ) • v_t`, since `F u = ∑_α (r aᵢ e) bᵢ = r · 1 = r`.

The last step is the concrete form of "the trace ideal is Morita invariant": `f` only exhibits
`Re` as a quotient of `M^k`, and `Re` generates `R` as a two-sided ideal precisely because `e` is
full.
-/

namespace Corner

variable {R : Type u} [Ring R] {e : R}

/-- **Forward transfer of faithfulness across a corner** (no fullness needed): if `M` is a
faithful `R`-module then `e • M` is a faithful `eRe`-module.  If `q ∈ eRe` kills `e • M` then for
any `m : M` we have `q m = (q e) m = q • (e • m) = 0`, so `q ∈ ann_R M = 0`.

Contrast `Corner.faithful_of_sub_faithful`, the reverse implication, which does need `e` full. -/
theorem sub_faithful_of_faithful (he : IsIdempotentElem e) {M : Type u} [AddCommGroup M]
    [Module R M] (h : FaithfulSMul R M) : FaithfulSMul he.Corner ↥(sub e M) := by
  have := h
  refine ⟨fun {q₁ q₂} hq => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_)⟩
  have hm : e • m ∈ sub e M := by rw [mem_sub_iff, smul_smul, he.eq]
  have hval := congrArg (fun x : ↥(sub e M) => (x : M)) (hq ⟨e • m, hm⟩)
  simp only [sub_smul_val] at hval
  change q₁.val • (e • m) = q₂.val • (e • m) at hval
  rwa [smul_smul, smul_smul, val_mul he q₁, val_mul he q₂] at hval

/-- **Ascent of `P79` (FPF) along a full corner** — the converse of `MP8_P79`, and the half of
Morita invariance that `MP2` needs.  If `e` is a full idempotent of `R` and the corner ring
`eRe` is (left) FPF, then so is `R`.

See the section docstring above for the argument.  Faith–Page, *FPF Ring Theory*, LMS Lecture Note
Series **88** (1984), Theorems 1.2D/1.2E. -/
theorem fpf_of_corner (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) (hS : P79.left he.Corner) :
    P79.left R := by
  classical
  intro M _ _ hfin hfaith
  have : Module.Finite R M := hfin
  have : Module.Finite he.Corner ↥(sub e M) := sub_finite_of_finite he hfull
  obtain ⟨k, g, hg⟩ := hS ↥(sub e M) inferInstance (sub_faithful_of_faithful he hfaith)
  -- Lift `g` through the corner equivalence to an honest `R`-linear map `M^k →ₗ[R] R`.
  obtain ⟨f, hf⟩ := (functor_full he hfull).map_surjective
    (X := ModuleCat.of R (Fin k → M)) (Y := ModuleCat.of R R)
    (ModuleCat.ofHom ((cornerToSub he).comp (g.comp (subPiEquivGeneral he k).toLinearMap)))
  have hsub : subMap he f.hom
      = (cornerToSub he).comp (g.comp (subPiEquivGeneral he k).toLinearMap) := by
    rw [← functor_map_hom, hf]; rfl
  have hval : ∀ y : ↥(sub e (Fin k → M)),
      f.hom (y : Fin k → M) = (g (subPiEquivGeneral (M := M) he k y)).val :=
    fun y => congrArg
      (fun φ : ↥(sub e (Fin k → M)) →ₗ[he.Corner] ↥(sub e R) => ((φ y : ↥(sub e R)) : R)) hsub
  -- `e` is in the range of `f`.
  obtain ⟨v, hv⟩ : ∃ v : Fin k → M, f.hom v = e := by
    obtain ⟨x, hx⟩ := hg 1
    refine ⟨((subPiEquivGeneral (M := M) he k).symm x : Fin k → M), ?_⟩
    rw [hval ((subPiEquivGeneral (M := M) he k).symm x),
      (subPiEquivGeneral (M := M) he k).apply_symm_apply, hx]
    rfl
  -- Spread out along the fullness equation `1 = ∑ aᵢ e bᵢ`.
  obtain ⟨m, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  set h₀ : (Fin m × Fin k → M) →ₗ[R] R :=
    ∑ α : Fin m, (rmulEnd (b α)).comp (f.hom.comp (LinearMap.funLeft R M fun t => (α, t)))
    with hh₀
  have h₀surj : Function.Surjective h₀ := by
    intro r
    refine ⟨fun p => (r * a p.1) • v p.2, ?_⟩
    rw [hh₀]
    rw [LinearMap.sum_apply]
    have hterm : ∀ α : Fin m,
        ((rmulEnd (b α)).comp (f.hom.comp (LinearMap.funLeft R M fun t => (α, t))))
            (fun p : Fin m × Fin k => (r * a p.1) • v p.2) = r * (a α * e * b α) := by
      intro α
      have hfun : (LinearMap.funLeft R M (fun t : Fin k => (α, t)))
          (fun p : Fin m × Fin k => (r * a p.1) • v p.2) = (r * a α) • v := rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hfun, map_smul, hv, rmulEnd_apply,
        smul_eq_mul, mul_assoc r (a α) e, mul_assoc r (a α * e) (b α)]
    rw [Finset.sum_congr rfl fun α _ => hterm α, ← Finset.mul_sum, hsum, mul_one]
  exact ⟨m * k, h₀.comp (LinearMap.funLeft R M finProdFinEquiv),
    h₀surj.comp (LinearMap.funLeft_surjective_of_injective R M _ finProdFinEquiv.injective)⟩

end Corner

/-- **`MP2` is TRUE for `P79`**: if `R` is (left) FPF then so is `Mₙ(R)` for every `n > 0`.

`E_{i₀i₀}` is a full idempotent of `Mₙ(R)` (`Corner.matrixUnit_full`) whose corner ring is `R`
(`Corner.matrixCornerEquiv`), so this is `Corner.fpf_of_corner` read backwards through the corner
equivalence.  DART-unrecorded (`METAPROP_000002` has no record for `PROP_000079`).  Faith–Page,
    *FPF Ring Theory*, LMS LNS **88** (1984), Theorem 1.2D. -/
@[dart_metaproperty]
theorem MP2_P79 : MP2.{u} P79 := by
  dsimp [MP2]
  intro R _ n hn hR
  have hcorner : P79.left (Corner.matrixUnit_idem (R := R) ⟨0, hn⟩).Corner :=
    P79.well_defined (Corner.matrixCornerEquiv (R := R) ⟨0, hn⟩).symm hR
  exact Corner.fpf_of_corner _ (Corner.matrixUnit_full ⟨0, hn⟩) hcorner

/-- **`MP1` is TRUE for `P79`**: FPF is a Morita invariant.  Free from `MP2_P79` and
`MP8_P79` via `MP1_of_MP2_and_MP8` (every ring Morita equivalent to `R` is a full corner of a
matrix ring over `R`).  DART-unrecorded (`METAPROP_000001` has no record for `PROP_000079`).
    Faith–Page, *FPF Ring Theory*, LMS LNS **88** (1984), Theorems 1.2D and 1.2E
("the properties (C)FPF and (C)FP²F are Morita invariant"). -/
@[dart_metaproperty]
theorem MP1_P79 : MP1.{u} P79 := MP1_of_MP2_and_MP8 MP2_P79 MP8_P79

end DartLean
