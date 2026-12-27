/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.Osofsky
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Tactic.Linter.HaveILetI

/-! # Corner rings `eRe`, and Faith's Lemma 10

For an idempotent `e` of a ring `R`, Mathlib's `IsIdempotentElem.Corner` is the **corner ring**
`eRe` — a ring with identity `e`, *not* a subring of `R`.  This file develops the small amount of
"Morita" theory that Faith's Lemma 10 needs, in a form that avoids tensor products over
noncommutative rings altogether.

## The dictionary

Write `Q = eRe` and fix a left ideal `K` of `Q`.  The left ideal

```
J = R ∙ K + R ∙ (1 - e)     (`Corner.toIdeal`)
```

of `R` is arranged so that the map `q + K ↦ ↑q + J` (`Corner.toQuot`) is an **injective**
`Q`-semilinear map `Q ⧸ K → R ⧸ J` whose image is exactly `e • (R ⧸ J)`.  Injectivity is the
elementary computation `eRe ∩ (R∙K + R∙(1-e)) = K`, which replaces Faith's canonical isomorphism
`eR ⊗_R Re ≅ eRe`.  Since `R = R ∙ e ⊕ R ∙ (1 - e)`, the module `R ⧸ J` is a quotient of `R ∙ e`;
so "every quotient of `R ∙ e` is injective" gives injectivity of every such `R ⧸ J`.

## The key transfer

`Corner.injective_quotient` — **if `Q = eRe` is von Neumann regular and `R ⧸ J` is an injective
`R`-module, then `Q ⧸ K` is an injective `Q`-module.**

The proof is Baer's criterion for `Q` together with one use of regularity.  Given a left ideal
`K'` of `Q` and a `Q`-map `f : K' → Q ⧸ K`, one wants to spread `f` out to an `R`-map on the left
ideal `R ∙ K'` of `R` with values in `R ⧸ J`.  The obstruction — well-definedness — is exactly
flatness of `Re` over `Q`, which Faith gets from "every module over a regular ring is flat".  Here
it is obtained directly: if `∑ rᵢ ↑kᵢ = 0` with `kᵢ ∈ K'`, then regularity of `Q` gives an
**idempotent** `c ∈ K'` generating `∑ Q kᵢ`, so `kᵢ * c = kᵢ` and hence
`f kᵢ = f (kᵢ • c) = kᵢ • f c`; the sum then collapses to `(∑ rᵢ ↑kᵢ) • (f c) = 0`.  Injectivity
of `R ⧸ J` extends the resulting map to `R`, and evaluating at `e` lands back in the image of
`Q ⧸ K`.

## Faith's Lemma 10

`Corner.isSemisimpleRing` — **if `Q = eRe` is von Neumann regular and every `R ⧸ J` with
`1 - e ∈ J` is injective (i.e. `R ∙ e` is *completely injective*), then `Q` is semisimple.**  Every
cyclic `Q`-module is injective by the transfer above, and Osofsky's theorem
(`isSemisimpleRing_of_forall_cyclic_injective`, `DartLean/Slop/Injectivity/Osofsky.lean`) finishes.

This is Faith, *When are proper cyclics injective?*, Pacific J. Math. **45** (1973) 97–112,
**Lemma 10**, mirrored to the left, minus the "and `eR` contains a minimal right ideal" clause.
Faith proves it with the Morita computation `eR ⊗_{eRe} Re ≅ eRe`; the route here is
tensor-product-free.

The PCI input — `R ∙ e` is completely injective whenever `e` lies in a proper two-sided ideal of a
left PCI ring — is `injective_quotient_of_one_sub_mem_of_isLeftPCIRing` in
    `DartLean/Slop/Injectivity/PCI.lean`.
-/

@[expose] public section

namespace DartLean

universe u



namespace Corner

variable {R : Type u} [Ring R] {e : R}

section Basic

variable (he : IsIdempotentElem e)

theorem mul_val (q : he.Corner) : e * q.val = q.val :=
  ((Subsemigroup.mem_corner_iff he).1 q.property).1

theorem val_mul (q : he.Corner) : q.val * e = q.val :=
  ((Subsemigroup.mem_corner_iff he).1 q.property).2

/-- **The value map commutes with finite (index-order) products, for a `Fin (n+1)`-indexed
family** — deliberately restricted to nonempty index sets, since `(1 : he.Corner).1 = e ≠ 1` in
general so the empty-list case fails. Used to transfer T-nilpotence of the Jacobson radical (a
sequence-of-products condition, `P97`/`P82`) across a corner. -/
theorem val_ofFn_succ_prod (f : ℕ → he.Corner) (n : ℕ) :
    ((List.ofFn (fun i : Fin (n + 1) => f i)).prod).val =
      (List.ofFn (fun i : Fin (n + 1) => (f i).val)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    conv_rhs => rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (((List.ofFn fun i : Fin (n + 1) => f i).prod : he.Corner) * f (n + 1)).val
        = ((List.ofFn fun i : Fin (n + 1) => f i).prod : he.Corner).val * (f (n + 1)).val := rfl
    rw [hmul, ih]

/-- The truncation `r ↦ e * r * e`, `R → eRe`.  It is additive, unital, and satisfies
`proj (↑q * r) = q * proj r`, but it is *not* a ring map. -/
def proj (r : R) : he.Corner := ⟨e * r * e, ⟨r, rfl⟩⟩

@[simp] theorem proj_val (r : R) : (proj he r).val = e * r * e := rfl

@[simp] theorem proj_apply_val (q : he.Corner) : proj he q.val = q :=
  Subtype.ext (by rw [proj_val, mul_val, val_mul])

@[simp] theorem proj_zero : proj he 0 = 0 :=
  Subtype.ext (by change e * 0 * e = 0; simp)

theorem proj_add (r r' : R) : proj he (r + r') = proj he r + proj he r' :=
  Subtype.ext (by change e * (r + r') * e = e * r * e + e * r' * e; noncomm_ring)

theorem proj_val_mul (q : he.Corner) (r : R) : proj he (q.val * r) = q * proj he r :=
  Subtype.ext (by
    change e * (q.val * r) * e = q.val * (e * r * e)
    rw [← mul_assoc e q.val, mul_val, ← mul_assoc, ← mul_assoc, val_mul])

theorem proj_mul_one_sub (r : R) : proj he (r * (1 - e)) = 0 :=
  Subtype.ext (by
    change e * (r * (1 - e)) * e = 0
    rw [mul_assoc, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero, mul_zero])

/-- **A corner of a von Neumann regular ring is von Neumann regular.** -/
theorem isVonNeumannRegular (hreg : IsVonNeumannRegular R) :
    IsVonNeumannRegular he.Corner := by
  intro q
  obtain ⟨y, hy⟩ := hreg q.val
  refine ⟨proj he y, Subtype.ext ?_⟩
  change q.val = q.val * (e * y * e) * q.val
  rw [← mul_assoc, ← mul_assoc, val_mul, mul_assoc, mul_assoc, mul_val, ← mul_assoc]
  exact hy

/-- **A corner ring `eRe` is anti-isomorphic to `End_R(Re)`, for *any* idempotent `e`** (no
fullness needed). An element `x ∈ eRe` corresponds to right-multiplication by `x`, a well-defined
`R`-linear self-map of `Re` (since `Re` is closed under left multiplication by anything, and
elements of `eRe` are in particular elements of `Re`). Composition of endomorphisms corresponds to
the *reverse* product in `eRe` (`(f ∘ g)(e) = g(e) * f(e)`), hence the `ᵐᵒᵖ`.

Pulled out of `DartLean/Slop/RingProperties/P5/Meta.lean`, where it was first used to show a
corner of a semisimple ring is semisimple — but the statement and proof never mention
semisimplicity at all, so it's reusable for any property whose corner-closure argument can be
phrased through an endomorphism ring (finiteness/chain conditions, self-injectivity, etc). -/
def equivEndOp : he.Corner ≃+* (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ := by
  letI hRing : Ring ↥(Subsemigroup.corner e) := (inferInstance : Ring he.Corner)
  suffices H : ↥(Subsemigroup.corner e) ≃+* (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ from H
  have hxM : ∀ x : ↥(Subsemigroup.corner e), x.val ∈ Ideal.span ({e} : Set R) :=
    fun x => Ideal.mem_span_singleton'.mpr ⟨x.val, ((Subsemigroup.mem_corner_iff he).mp
      x.property).2⟩
  have heM : e ∈ Ideal.span ({e} : Set R) := Ideal.mem_span_singleton_self e
  -- `g x : m ↦ m * x`, right multiplication by `x`, a well-defined `R`-linear endomorphism of
  -- `Re` for `x ∈ eRe`.
  set g : ↥(Subsemigroup.corner e) → Module.End R ↥(Ideal.span ({e} : Set R)) := fun x =>
    { toFun := fun m => ⟨m.val * x.val, Ideal.mul_mem_left _ m.val (hxM x)⟩
      map_add' := fun a b => by ext; simp [add_mul]
      map_smul' := fun c a => by ext; simp [mul_assoc] } with hg
  have hg_apply : ∀ (x : ↥(Subsemigroup.corner e)) (m : ↥(Ideal.span ({e} : Set R))),
      (g x m).val = m.val * x.val := fun _ _ => rfl
  have hmul_coe : ∀ a b : ↥(Subsemigroup.corner e), ((a * b : ↥(Subsemigroup.corner e)) : R) =
    a.val * b.val :=
    fun _ _ => rfl
  have hadd_coe : ∀ a b : ↥(Subsemigroup.corner e), ((a + b : ↥(Subsemigroup.corner e)) : R) =
    a.val + b.val :=
    fun _ _ => rfl
  have hze : (e : R) • (⟨e, heM⟩ : ↥(Ideal.span ({e} : Set R))) = ⟨e, heM⟩ :=
    Subtype.ext (by change e * e = e; exact he.eq)
  have hinv_mem : ∀ f : (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ,
      (MulOpposite.unop f ⟨e, heM⟩ : R) ∈ Subsemigroup.corner e := by
    intro f
    have h1 : MulOpposite.unop f ⟨e, heM⟩ = e • (MulOpposite.unop f ⟨e, heM⟩) := by
      conv_lhs => rw [← hze]
      rw [(MulOpposite.unop f).map_smul]
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (MulOpposite.unop f ⟨e, heM⟩).property
    refine (Subsemigroup.mem_corner_iff he).mpr ⟨?_, ?_⟩
    · have := congrArg Subtype.val h1
      simpa using this.symm
    · rw [← hs]; simp [mul_assoc, he.eq]
  refine
  { toFun := fun x => MulOpposite.op (g x)
    invFun := fun f => ⟨(MulOpposite.unop f) ⟨e, heM⟩, hinv_mem f⟩
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
    map_add' := ?_ }
  case refine_1 =>
    intro x
    apply Subtype.ext
    change e * x.val = x.val
    exact ((Subsemigroup.mem_corner_iff he).mp x.property).1
  case refine_2 =>
    intro f
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro m
    simp only [MulOpposite.unop_op]
    apply Subtype.ext
    rw [hg_apply]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp m.property
    have hm : m = r • (⟨e, heM⟩ : ↥(Ideal.span ({e} : Set R))) := Subtype.ext (by simpa using
      hr.symm)
    have hez : e * (MulOpposite.unop f ⟨e, heM⟩ : R) = (MulOpposite.unop f ⟨e, heM⟩ : R) :=
      ((Subsemigroup.mem_corner_iff he).mp (hinv_mem f)).1
    rw [hm, (MulOpposite.unop f).map_smul]
    change (r * e) * (MulOpposite.unop f ⟨e, heM⟩ : R) = r • ((MulOpposite.unop f) ⟨e, heM⟩ : R)
    rw [mul_assoc, hez, smul_eq_mul]
  case refine_3 =>
    intro x y
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro m
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    apply Subtype.ext
    simp [mul_apply_eq_comp, hg_apply, hmul_coe, mul_assoc]
  case refine_4 =>
    intro x y
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro m
    simp only [MulOpposite.unop_add, MulOpposite.unop_op]
    apply Subtype.ext
    simp [LinearMap.add_apply, hg_apply, hadd_coe, mul_add]

/-- **A corner ring `eRe` of a semisimple ring `R` is semisimple, for *any* idempotent `e`** (no
fullness needed): `eRe` is anti-isomorphic to `End_R(Re)` (`equivEndOp` above), the endomorphism
ring of a submodule of the semisimple module `R`, hence semisimple (`IsSemisimpleRing.moduleEnd`);
semisimplicity passes to the opposite ring (`isSemisimpleRing_mulOpposite_iff`). The degenerate
case `e = 0` is not an obstruction: `End_R(0)` is the zero ring, which is semisimple.

Pulled out of `DartLean/Slop/RingProperties/P5/Meta.lean`'s `MP7_P5`, where it was first proved
inline for `P5` specifically — the argument never actually mentions `P5`, so it is reusable for
any property whose corner-closure argument factors through semisimplicity (e.g. the semisimple
half of `P20`/`P24`'s `R ⧸ Ring.jacobson R` condition). -/
theorem isSemisimpleRing [IsSemisimpleRing R] : IsSemisimpleRing he.Corner := by
  have h1 : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R))) :=
    IsSemisimpleRing.moduleEnd R _
  have h2 : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ :=
    isSemisimpleRing_mulOpposite_iff.mpr h1
  exact (equivEndOp he).symm.isSemisimpleRing

end Basic

/-- **The corner of the idempotent `1` is `R` itself.** Pulled out of
`DartLean/Slop/RingProperties/P2/Meta.lean`'s `MP8_P2`, which built this by hand for the case
`e = 1` (forced there since a division ring's only idempotents are `0`/`1`, and `0` is ruled out by
fullness). Any property whose idempotents collapse to `{0, 1}` (e.g. via
`IsIdempotentElem.iff_eq_zero_or_one` in a domain) can reuse this directly instead of
re-establishing `eRe ≅ R` by hand once `e = 1` is known. -/
def oneEquiv : (IsIdempotentElem.one (M := R)).Corner ≃+* R where
  toFun q := q.val
  invFun r := ⟨r, (Subsemigroup.mem_corner_iff IsIdempotentElem.one).mpr ⟨one_mul r, mul_one r⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

section Ideal

variable (he : IsIdempotentElem e) (K : Ideal he.Corner)

/-- The left ideal `R ∙ K + R ∙ (1 - e)` of `R` attached to a left ideal `K` of `eRe`.  It is the
preimage in `R` of the submodule of `R ∙ e` corresponding to `K`. -/
def toIdeal : Ideal R :=
  Ideal.span ((fun q : he.Corner => q.val) '' (K : Set he.Corner) ∪ {(1 : R) - e})

theorem one_sub_mem_toIdeal : (1 : R) - e ∈ toIdeal he K :=
  Ideal.subset_span (Or.inr rfl)

theorem val_mem_toIdeal {q : he.Corner} (hq : q ∈ K) : q.val ∈ toIdeal he K :=
  Ideal.subset_span (Or.inl ⟨q, hq, rfl⟩)

/-- **`eRe ∩ (R ∙ K + R ∙ (1 - e)) = K`** — the elementary computation that replaces Faith's
`eR ⊗_R Re ≅ eRe`.  Stated as: if `r ∈ toIdeal he K` then `proj he (t * r) ∈ K` for every `t`. -/
theorem proj_mem_of_mem_toIdeal {r : R} (hr : r ∈ toIdeal he K) :
    ∀ t : R, proj he (t * r) ∈ K := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨q, hq, rfl⟩ | hx
      · intro t
        have key : proj he (t * q.val) = proj he t * q := by
          refine Subtype.ext ?_
          change e * (t * q.val) * e = e * t * e * q.val
          calc e * (t * q.val) * e = e * t * (q.val * e) := by noncomm_ring
            _ = e * t * q.val := by rw [val_mul]
            _ = e * t * (e * q.val) := by rw [mul_val]
            _ = e * t * e * q.val := by noncomm_ring
        rw [key]
        exact K.mul_mem_left _ hq
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        intro t
        rw [proj_mul_one_sub]
        exact K.zero_mem
  | zero => intro t; rw [mul_zero, proj_zero]; exact K.zero_mem
  | add x y _ _ hx hy => intro t; rw [mul_add, proj_add]; exact K.add_mem (hx t) (hy t)
  | smul a x _ hx => intro t; rw [smul_eq_mul, ← mul_assoc]; exact hx (t * a)

theorem mem_of_val_mem_toIdeal {q : he.Corner} (hq : q.val ∈ toIdeal he K) : q ∈ K := by
  have := proj_mem_of_mem_toIdeal he K hq 1
  rwa [one_mul, proj_apply_val] at this

/-- The canonical map `Q ⧸ K → R ⧸ J`, `q + K ↦ ↑q + J`.  It is injective and `Q`-semilinear, and
its image is `e • (R ⧸ J)`. -/
def toQuot (x : he.Corner ⧸ K) : R ⧸ toIdeal he K :=
  Quotient.liftOn' x (fun q => (Submodule.Quotient.mk q.val : R ⧸ toIdeal he K)) (by
    intro a b hab
    exact (Submodule.Quotient.eq _).2
      (val_mem_toIdeal he K (q := a - b) ((Submodule.quotientRel_def K).1 hab)))

@[simp] theorem toQuot_mk (q : he.Corner) :
    toQuot he K (Submodule.Quotient.mk q) = Submodule.Quotient.mk q.val := rfl

theorem toQuot_injective : Function.Injective (toQuot he K) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K y
  rw [toQuot_mk, toQuot_mk, Submodule.Quotient.eq] at hxy
  exact (Submodule.Quotient.eq K).2 (mem_of_val_mem_toIdeal he K (q := a - b) hxy)

theorem toQuot_smul (q : he.Corner) (x : he.Corner ⧸ K) :
    toQuot he K (q • x) = q.val • toQuot he K x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
  rfl

/-- **`K ↦ toIdeal he K` is an order embedding** `Ideal he.Corner ↪o Ideal R`, for *any* idempotent
`e` (no fullness needed). Monotonicity is `Ideal.span_mono`; order-reflection is exactly
`val_mem_toIdeal` / `mem_of_val_mem_toIdeal` above (`toIdeal he K1 ≤ toIdeal he K2` restricted back
to `eRe` recovers `K1 ≤ K2`). Useful for transferring any *chain-condition*-flavored property
(Noetherian, Artinian, …) from `R` to a corner ring `eRe`: see `Corner.isNoetherianRing` below. -/
def toIdealOrderEmbedding : Ideal he.Corner ↪o Ideal R :=
  OrderEmbedding.ofMapLEIff (toIdeal he) fun K₁ K₂ =>
    ⟨fun h _ hq => mem_of_val_mem_toIdeal he K₂ (h (val_mem_toIdeal he K₁ hq)),
      fun h => Ideal.span_mono (Set.union_subset_union_left _ (Set.image_mono h))⟩

/-- **A corner ring `eRe` of a (left-)Noetherian ring `R` is (left-)Noetherian, for *any*
idempotent `e`** — no fullness needed. Pulls back well-foundedness of `>` on `Ideal R` along the
order embedding `toIdealOrderEmbedding`. This is a classical fact about corner rings (see e.g.
McConnell–Robson, *Noncommutative Noetherian Rings*, or Lam, *FCNR*); DART's `METAPROP_000008`
only records the full-idempotent case (`MP8`), so this is the free, strictly stronger
unconditional version (`MP7`). -/
theorem isNoetherianRing [IsNoetherianRing R] : IsNoetherianRing he.Corner := by
  rw [IsNoetherianRing, isNoetherian_iff] at *
  exact (toIdealOrderEmbedding he).wellFoundedGT

/-- **A corner ring `eRe` of a (left-)Artinian ring `R` is (left-)Artinian, for *any* idempotent
`e`** — no fullness needed. The Artinian dual of `isNoetherianRing` above: pulls back
well-foundedness of `<` on `Ideal R` along `toIdealOrderEmbedding`. DART's `METAPROP_000008` only
records the full-idempotent case (`MP8`), so this is the free, strictly stronger unconditional
version (`MP7`). -/
theorem isArtinianRing [IsArtinianRing R] : IsArtinianRing he.Corner :=
  (toIdealOrderEmbedding he).wellFoundedLT

/-- The image of `toQuot` contains every `e • n`: this is the surjectivity half of
`Q ⧸ K ≃ e • (R ⧸ J)`. -/
theorem exists_toQuot_eq (r : R) :
    ∃ x : he.Corner ⧸ K, toQuot he K x = Submodule.Quotient.mk (e * r) := by
  refine ⟨Submodule.Quotient.mk (proj he r), ?_⟩
  rw [toQuot_mk, proj_val, Submodule.Quotient.eq]
  have hrw : e * r * e - e * r = -(e * r * (1 - e)) := by noncomm_ring
  rw [hrw]
  exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (one_sub_mem_toIdeal he K))

end Ideal

section Transfer

variable (he : IsIdempotentElem e) (K : Ideal he.Corner)

/-- **The key transfer.**  If the corner ring `Q = eRe` is von Neumann regular and the `R`-module
`R ⧸ J` is injective, then the cyclic `Q`-module `Q ⧸ K` satisfies Baer's criterion.

This is the tensor-free form of Faith's Lemma 10 computation: "flatness of `Re` over `Q`" is
supplied by the fact that a finite subset of a left ideal of a regular ring is annihilated on the
right by `1 - c` for an idempotent `c` of that ideal. -/
theorem baer_quotient (hreg : IsVonNeumannRegular he.Corner)
    (hinj : Module.Injective R (R ⧸ toIdeal he K)) :
    Module.Baer he.Corner (he.Corner ⧸ K) := by
  classical
  intro K' f
  set N := R ⧸ toIdeal he K with hN
  set π : (K' →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R (fun k : K' => (k : he.Corner).val) with hπ
  set F : (K' →₀ R) →ₗ[R] N :=
    Finsupp.linearCombination R (fun k : K' => toQuot he K (f k)) with hF
  -- **Well-definedness.**  This is where regularity of `Q` enters.
  have hker : LinearMap.ker π ≤ LinearMap.ker F := by
    intro u hu
    rw [LinearMap.mem_ker, hπ, Finsupp.linearCombination_apply] at hu
    -- an idempotent `c ∈ K'` with `k * c = k` for every `k` in the support of `u`
    obtain ⟨c, hcidem, hcspan⟩ :=
      exists_isIdempotentElem_span_eq_of_fg hreg
        (Ideal.span ((fun k : K' => (k : he.Corner)) '' (u.support : Set K')))
        (Submodule.fg_span (u.support.finite_toSet.image _))
    have hsub : Ideal.span ((fun k : K' => (k : he.Corner)) '' (u.support : Set K')) ≤ K' := by
      rw [Ideal.span_le]
      rintro _ ⟨k, -, rfl⟩
      exact k.property
    have hcK' : c ∈ K' := hsub (by rw [hcspan]; exact Ideal.mem_span_singleton_self c)
    have hfix : ∀ k ∈ u.support, (k : he.Corner) * c = (k : he.Corner) := by
      intro k hk
      have hmem : (k : he.Corner) ∈ Ideal.span {c} := by
        rw [← hcspan]
        exact Ideal.subset_span ⟨k, hk, rfl⟩
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hmem
      rw [← hq, mul_assoc, hcidem.eq]
    set m : N := toQuot he K (f ⟨c, hcK'⟩) with hm
    rw [LinearMap.mem_ker, hF, Finsupp.linearCombination_apply]
    have hterm : ∀ k ∈ u.support,
        u k • toQuot he K (f k) = (u k * (k : he.Corner).val) • m := by
      intro k hk
      have hk' : (k : ↥K') = (k : he.Corner) • (⟨c, hcK'⟩ : ↥K') := Subtype.ext (hfix k hk).symm
      calc u k • toQuot he K (f k)
          = u k • toQuot he K (f ((k : he.Corner) • (⟨c, hcK'⟩ : ↥K'))) := by rw [← hk']
        _ = u k • toQuot he K ((k : he.Corner) • f ⟨c, hcK'⟩) := by rw [map_smul]
        _ = u k • ((k : he.Corner).val • m) := by rw [toQuot_smul, hm]
        _ = (u k * (k : he.Corner).val) • m := by rw [smul_smul]
    simp only [Finsupp.sum] at hu ⊢
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hzero : ∑ k ∈ u.support, u k * (k : he.Corner).val = 0 := by
      simpa only [smul_eq_mul] using hu
    rw [hzero, zero_smul]
  -- **Extend along `R`.**
  set g₀ : (LinearMap.range π) →ₗ[R] N :=
    (Submodule.liftQ (LinearMap.ker π) F hker).comp
      (π.quotKerEquivRange).symm.toLinearMap with hg₀
  have hg₀apply : ∀ u : (K' →₀ R), g₀ ⟨π u, ⟨u, rfl⟩⟩ = F u := by
    intro u
    rw [hg₀]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [show ((π.quotKerEquivRange).symm ⟨π u, ⟨u, rfl⟩⟩ : (K' →₀ R) ⧸ LinearMap.ker π)
          = Submodule.Quotient.mk u from ?_]
    · exact Submodule.liftQ_apply _ _ _
    · rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk π u).symm
  obtain ⟨G, hG⟩ := hinj.out (LinearMap.range π).subtype (LinearMap.range π).injective_subtype g₀
  set n₀ : N := G 1 with hn₀
  have hGval : ∀ r : R, G r = r • n₀ := by
    intro r
    rw [hn₀, ← map_smul]
    congr 1
    simp
  have hkey : ∀ k : ↥K', toQuot he K (f k) = (k : he.Corner).val • n₀ := by
    intro k
    have h1 : π (Finsupp.single k 1) = (k : he.Corner).val := by
      rw [hπ]; simp
    have h2 : G ((k : he.Corner).val) = g₀ ⟨(k : he.Corner).val, ⟨Finsupp.single k 1, h1⟩⟩ := by
      have := hG ⟨(k : he.Corner).val, ⟨Finsupp.single k 1, h1⟩⟩
      simpa using this
    rw [← hGval, h2]
    have h3 : (⟨(k : he.Corner).val, ⟨Finsupp.single k 1, h1⟩⟩ : LinearMap.range π)
        = ⟨π (Finsupp.single k 1), ⟨Finsupp.single k 1, rfl⟩⟩ := by
      refine Subtype.ext ?_
      exact h1.symm
    rw [h3, hg₀apply]
    rw [hF]
    simp
  -- **Pull the extension back into `Q ⧸ K`.**
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective (toIdeal he K) n₀
  obtain ⟨x₀, hx₀⟩ := exists_toQuot_eq he K r
  have hn₁ : e • n₀ = toQuot he K x₀ := by rw [hx₀, ← hr]; rfl
  refine ⟨LinearMap.toSpanSingleton he.Corner (he.Corner ⧸ K) x₀, ?_⟩
  intro x hx
  refine toQuot_injective he K ?_
  rw [LinearMap.toSpanSingleton_apply, toQuot_smul, ← hn₁, smul_smul, val_mul he x,
    hkey ⟨x, hx⟩]

/-- **Every cyclic module over a corner ring `eRe` is injective**, as soon as `eRe` is von Neumann
regular and the corresponding cyclic `R`-module `R ⧸ J` is injective. -/
theorem injective_quotient (hreg : IsVonNeumannRegular he.Corner)
    (hinj : Module.Injective R (R ⧸ toIdeal he K)) :
    Module.Injective he.Corner (he.Corner ⧸ K) :=
  (baer_quotient he K hreg hinj).injective

end Transfer

/-- **Faith's Lemma 10**, mirrored to the left (Faith, *When are proper cyclics injective?*,
Pacific J. Math. **45** (1973) 97–112, Lemma 10):

> if `R` is a von Neumann regular ring and `e` is an idempotent such that `R ∙ e` is *completely
> injective* — every quotient of `R ∙ e` is an injective `R`-module — then the corner ring `eRe`
> is semisimple.

Here "every quotient of `R ∙ e` is injective" is spelled as "`R ⧸ J` is injective for every left
ideal `J ∋ 1 - e`", which is the same thing because `R = R ∙ e ⊕ R ∙ (1 - e)`.

Faith's proof identifies `eR ⊗_{eRe} Re ≅ eRe` and transports injectivity across the resulting
Morita adjunction.  The proof here is tensor-free: `Corner.injective_quotient` shows directly, by
Baer's criterion, that every cyclic `eRe`-module is injective, and Osofsky's theorem
(`isSemisimpleRing_of_forall_cyclic_injective`) concludes. -/
theorem isSemisimpleRing_of_forall_injective_quotient (he : IsIdempotentElem e)
    (hreg : IsVonNeumannRegular R)
    (hinj : ∀ J : Ideal R, (1 : R) - e ∈ J → Module.Injective R (R ⧸ J)) :
    IsSemisimpleRing he.Corner :=
  isSemisimpleRing_of_forall_cyclic_injective fun K =>
    injective_quotient he K (isVonNeumannRegular he hreg)
      (hinj _ (one_sub_mem_toIdeal he K))

/-- **The second half of Faith's Lemma 10**: over a von Neumann regular ring, a nonzero idempotent
`e` whose corner ring `eRe` is semisimple forces `R ∙ e` to contain a **minimal left ideal** of `R`
(so `R` has nonzero socle).

Faith goes through Schur's lemma: a minimal left ideal of the semisimple ring `Q = eRe` is `Q ∙ f`
for an idempotent `f`, `fQf = fRf` is a division ring, and semiprimeness of `R` upgrades that to
minimality of `R ∙ f`.  Neither Schur nor idempotents are needed: take *any* nonzero `a` in a
minimal left ideal `A` of `Q`; then `R ∙ ↑a` is already minimal.  Indeed if `0 ≠ y ∈ R ∙ ↑a` and
`y = y * z * y`, then `↑a * e = ↑a` gives `y * z * y = y * (e * z * y)`, so `e * z * y ≠ 0`; it is
the value of an element of `A`, hence generates `A`, hence `↑a ∈ R ∙ y`. -/
theorem exists_isAtom_span_singleton (he : IsIdempotentElem e) (hreg : IsVonNeumannRegular R)
    (hss : IsSemisimpleRing he.Corner) (hne : e ≠ 0) :
    ∃ x : R, x ≠ 0 ∧ IsAtom (Ideal.span {x} : Ideal R) := by
  have : Nontrivial he.Corner := ⟨⟨1, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  obtain ⟨A, hA⟩ := IsAtomic.exists_atom (Submodule he.Corner he.Corner)
  obtain ⟨a, haA, ha0⟩ := (Submodule.ne_bot_iff A).1 hA.1
  -- every nonzero element of `A` generates `A`
  have hAmin : ∀ b : he.Corner, b ∈ A → b ≠ 0 → a ∈ Ideal.span {b} := by
    intro b hb hb0
    have hle : (Ideal.span {b} : Ideal he.Corner) ≤ A := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hb
    have hne' : (Ideal.span {b} : Ideal he.Corner) ≠ ⊥ := fun hbot =>
      hb0 (by simpa [hbot] using Ideal.mem_span_singleton_self b)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hA.2 _ hlt) hne'
    · rw [heq]; exact haA
  have hea : e * a.val = a.val := mul_val he a
  have hae : a.val * e = a.val := val_mul he a
  have haval : a.val ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
  refine ⟨a.val, haval, ?_, ?_⟩
  · exact fun hbot => haval (by simpa [hbot] using Ideal.mem_span_singleton_self a.val)
  intro L hL
  by_contra hL0
  obtain ⟨y, hyL, hy0⟩ := (Submodule.ne_bot_iff L).1 hL0
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hL.le hyL)
  obtain ⟨z, hz⟩ := hreg y
  have hye : y * e = y := by rw [← hr, mul_assoc, hae]
  -- `e * z * y ≠ 0`, else `y = y * z * y = 0`
  have hkey : e * z * y ≠ 0 := by
    intro h0
    refine hy0 ?_
    have hyz : y * z * y = r * (a.val * (e * z * y)) := by
      have h1 : r * (a.val * (e * z * y)) = r * (a.val * e) * (z * y) := by noncomm_ring
      rw [h1, hae, ← hr]
      noncomm_ring
    rw [h0, mul_zero, mul_zero] at hyz
    rw [hz, hyz]
  -- it is the value of an element of `A`
  have hprojval : (proj he (z * y)).val = e * z * y := by
    change e * (z * y) * e = e * z * y
    rw [← mul_assoc, mul_assoc (e * z) y e, hye]
  have hprojmem : proj he (z * y) ∈ A := by
    have hval : proj he (z * y) = proj he (z * r) * a := by
      refine Subtype.ext ?_
      change e * (z * y) * e = e * (z * r) * e * a.val
      calc e * (z * y) * e = e * z * (y * e) := by noncomm_ring
        _ = e * z * y := by rw [hye]
        _ = e * z * (r * a.val) := by rw [hr]
        _ = e * z * r * (e * a.val) := by rw [hea]; noncomm_ring
        _ = e * (z * r) * e * a.val := by noncomm_ring
    rw [hval]
    exact A.smul_mem _ haA
  have hprojne : proj he (z * y) ≠ 0 := fun h0 => hkey (by rw [← hprojval, h0]; rfl)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (hAmin _ hprojmem hprojne)
  -- so `↑a ∈ L`, contradicting `L < R ∙ ↑a`
  have hmem : a.val ∈ L := by
    have hval : a.val = (u.val * e * z) * y := by
      have := congrArg Subtype.val hu
      change u.val * (proj he (z * y)).val = a.val at this
      rw [hprojval] at this
      rw [← this]; noncomm_ring
    rw [hval]
    exact L.smul_mem _ hyL
  exact absurd (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem) hL.not_ge

end Corner

end DartLean
