/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Studio
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Graph.Power

/-! # Twins, stamps, columns, panels and series patterns -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G

variable {U : Studio}

/-- An object `B` with an isomorphism from `A` to `B`. -/
@[ext]
structure Twin (A : U.Obj) where
  /-- The target object of the isomorphism from `A`. -/
  B : U.Obj
  /-- The morphism from `A` to `B`, required to be an isomorphism. -/
  f : U.Hom A B
  iso : U.IsIso f

namespace Twin

/-- The identity twin of `A`. -/
def same (A : U.Obj) : Twin A :=
  ⟨A, U.id A, U.id_iso A⟩

/-- Twist a form by a line form, i.e. tensor them and transport on the
source side along the unitor. -/
def twist {A : U.Obj} (L : Twin (1 : U.Obj)) (X : Twin A) : Twin A where
  B := L.B * X.B
  f := U.comp (U.tensor L.f X.f) (U.transport (one_mul A).symm)
  iso := (L.iso.tensor X.iso).comp (U.transport_iso _)

variable (P : Carpet U) {A : U.Obj}

/-- `X` is below `Y`: an integral morphism carries `X.f` to `Y.f`. -/
def Below (X Y : Twin A) : Prop :=
  ∃ g, P.Integral g ∧ U.comp g X.f = Y.f

/-- The change in degree of a cut on `A ⊕ A'` under the two twin isomorphisms. -/
def diff {A' : U.Obj} (X : Twin A) (Y : Twin A') (x : P.Cut (U.plus A A')) : ℝ :=
  P.deg (P.map (U.plusMap X.f Y.f) x) - P.deg x

end Twin

variable (P : Carpet U) {We : Type}

/-- Carpet base for casting (independent of raw registers). -/
structure Drawing (ν : We → ℝ) where
  /-- The predicate selecting the neutral objects of the carpet. -/
  N : U.Obj → Prop
  input : P.Input N
  standard : P.Standard
  wires {A B} : N A → N B → ∀ f : U.Hom A B, P.Integral f

  scale (t : ℝ) : 0 < t → ∃ A B, N A ∧ N B ∧ P.rk A = t ∧ A * B = 1

  /-- The rational scalar endomorphisms of each object `B`. -/
  sca (B : U.Obj) : ℚ → U.Hom B B
  sca_add (B x y) : sca B (x + y) = sca B x + sca B y
  sca_mul (B x y) : sca B (x * y) = U.comp (sca B x) (sca B y)
  sca_one (B) : sca B 1 = U.id B

  /-- The twin of the unit object for each `v` and real parameter `t`. -/
  line : We → ℝ → Twin (1 : U.Obj)
  zero (v) : line v 0 = Twin.same 1
  add (v t s) : line v (t + s) = (line v t).twist (line v s)
  mono (v) {t s} : t ≤ s → Twin.Below P (line v t) (line v s)
  total (v t) : P.total (line v t).B = ν v * t
  glide (v w t s) : ∃ k, P.Glide (U.plusMap (line v t).f (line w s).f) k
  /-- Independence of line costs on a sum (on arbitrary regular cuts).
  Applied on the diagonal for coprimality. -/
  indep (v w : We) (t s : ℝ) (h : v ≠ w) {x} : P.Reg x →
    Twin.diff P (line v t) (line w s) x =
      Twin.diff P (line v t) (line w 0) x + Twin.diff P (line v 0) (line w s) x

variable {P} {ν : We → ℝ} (S : Stage ν) (D : Drawing P ν)

/-- A map from register elements to cuts of a neutral object preserving lattice operations on
indicators and matching degrees. -/
structure Stamp (A : S.F) (B : U.Obj) where
  neutral : D.N B
  /-- The map sending register elements to cuts of the neutral object `B`. -/
  cut : S.X A → P.Cut B
  len_cut {x} : IsInd x → len (cut x) = P.rk B * len x
  cut_zero : cut 0 = ⊥
  cut_one : cut (anchor 1) = ⊤
  cut_inf {x y} : IsInd x → IsInd y → cut (x ⊓ y) = cut x ⊓ cut y
  cut_sup {x y} : IsInd x → IsInd y → cut (x ⊔ y) = cut x ⊔ cut y
  reg {x} : IsInd x → S.h x ≠ ⊤ → P.Reg (cut x)
  deg {x} : IsInd x → S.h x ≠ ⊤ →
    P.deg (cut x) = -(P.rk B * (S.h x).untopD 0)
  form (v t) : 0 ≤ t → ∀ z : S.Y v A, InCap 0 t z →
    ∃ T k, Twin.Below P (.same B) T ∧
      Twin.Below P T ((D.line v t).twist (.same B)) ∧
      P.Glide T.f k ∧ ∀ x, IsInd x → S.h x ≠ ⊤ →
        P.deg (P.map T.f (cut x)) - P.deg (cut x) = ν v * P.rk B * charge (S.R v) x z

/-- A direct sum of `I` copies of `B`, with inclusions and projections. -/
structure Column (B : U.Obj) (I : Slots) where
  /-- The direct sum object of `I` copies of `B`. -/
  C : U.Obj
  /-- The inclusion of the `i`-th copy of `B` into `C`. -/
  inc : I → U.Hom B C
  /-- The projection from `C` onto the `i`-th copy of `B`. -/
  pr : I → U.Hom C B
  pr_inc (i) : U.comp (pr i) (inc i) = U.id B
  pr_inc_ne (i j) : i ≠ j → U.comp (pr i) (inc j) = 0
  sum : ∑ i, U.comp (inc i) (pr i) = U.id C

/-- A compatible system of stamps and columns realizing the register `A` and all its copies on the
object `B`. -/
structure Panel (A : S.F) (B : U.Obj) where
  /-- The stamp realizing the register `A` on the object `B`. -/
  raw : Stamp S D A B
  /-- The direct sum of `I` copies of `B` for each slot set `I`. -/
  col (I : Slots) : Column B I
  /-- The stamp realizing the `I`-fold copy of `A` on the column object. -/
  slots (I : Slots) : Stamp S D (S.F.copy I ▣ A) (col I).C
  /-- The endomorphism of `B` induced by an endogate of `A`. -/
  act : (A ⟶ᵍ A) → U.Hom B B
  act_id : act (S.F.id A) = U.id B
  act_seq (g h) : act (g ≫ᵍ h) = U.comp (act h) (act g)
  raw_act (g : A ⟶ᵍ A) {x} : IsInd x →
    raw.cut (g ▷ᵍ x) = P.map (act g) (raw.cut x)
  cut_ctrl (I : Slots) (g : I → (A ⟶ᵍ A)) :
    ∃ f, (∀ i, U.comp f ((col I).inc i) = U.comp ((col I).inc i) (act (g i))) ∧
      ∀ x, IsInd x →
        (slots I).cut (S.F.ctrl I g ▷ᵍ x) = P.map f ((slots I).cut x)
  cut_mix (I : Slots) [DecidableEq I] (g : I.GLQ) :
    ∃ f, (∀ i j, U.comp ((col I).pr i) (U.comp f ((col I).inc j)) =
          D.sca B (g (Pi.single j 1) i)) ∧
      ∀ x, IsInd x → (slots I).cut (mix I g x) = P.map f ((slots I).cut x)
  cut_perm (I J : Slots) (e : I ≃ J) :
    ∃ f, (∀ i, U.comp f ((col I).inc i) = (col J).inc (e i)) ∧
      ∀ x, IsInd x →
        (slots J).cut (S.F.rowsPerm A I J e ▷ᵍ x) = P.map f ((slots I).cut x)
  raw_stack (I : Slots) {x} : (∀ i, IsInd (x i)) →
    (slots I).cut (G.stack I x) =
      Finset.univ.sup (fun i => P.map ((col I).inc i) (raw.cut (x i)))
  cut_stack (K I : Slots) :
    ∃ f : K → _, (∀ k i, U.comp (f k) ((col I).inc i) = (col (K.prod I)).inc (k, i)) ∧
      ∀ x, (∀ k, IsInd (x k)) →
        (slots (K.prod I)).cut (S.F.rowsFuse A K I ▷ᵍ G.stack K x) =
          Finset.univ.sup (fun k => P.map (f k) ((slots I).cut (x k)))

/-- A multiplicative sequence of objects with panels for the powers of the register `A`. -/
structure Series (A : S.F) where
  /-- The sequence of objects, multiplicative in `n`. -/
  B : ℕ → U.Obj
  /-- The panel realizing the `n`-th power of `A` on `B n`. -/
  panel (n : ℕ) : Panel S D (powReg A n) (B n)
  one : B 0 = 1
  mul (n m k) : n + m = k → B n * B m = B k
  rk : P.rk (B 1) = 1

  act_par (n m k : ℕ) (e : n + m = k) (g h) :
    U.comp ((panel k).act
        ((powGlue A n m k e)⁻¹ᵍ ≫ᵍ g ⊠ᵍ h ≫ᵍ powGlue A n m k e))
        (U.transport (mul n m k e)) =
      U.comp (U.transport (mul n m k e)) (U.tensor ((panel n).act g) ((panel m).act h))

  act_swap (n m k : ℕ) (e : n + m = k) :
    let e' : m + n = k := (Nat.add_comm ..).trans e
    U.comp ((panel k).act
        ((powGlue A n m k e)⁻¹ᵍ ≫ᵍ S.F.swap _ _ ≫ᵍ powGlue A m n k e'))
        (U.transport (mul n m k e)) =
      U.comp (U.transport (mul m n k e')) (U.braid (B n) (B m))

  raw_right (n m k : ℕ) (e : n + m = k) {x} : IsInd x →
    (panel k).raw.cut (powGlue A n m k e ▷ᵍ (x ⊗ᵍ 0)) =
      P.map (U.transport (mul n m k e)) (P.right ((panel n).raw.cut x) (B m))

  cut_right (I : Slots) (n m k : ℕ) (e : n + m = k) :
    ∃ f, (∀ i, U.comp (((panel k).col I).pr i) f =
      U.comp (U.transport (mul n m k e)) (U.tensor (((panel n).col I).pr i) (U.id (B m)))) ∧
    ∀ x, IsInd x →
      ((panel k).slots I).cut (
        (S.F.assoc _ _ _ ≫ᵍ S.F.id (S.F.copy I) ⊠ᵍ powGlue A n m k e) ▷ᵍ (x ⊗ᵍ 0)) =
      P.map f (P.right (((panel n).slots I).cut x) (B m))

/-- Supplies to transfer through the extension and realization.
Cf. `Casting.Supply`. -/
structure Pattern : Prop where
  panel (A : S.F) : ∃ B, P.rk B = 1 ∧ Nonempty (Panel S D A B)
  series (A : S.F) : Nonempty (Series S D A)

/-- Every refined stage yields a studio, carpet and drawing satisfying `Pattern`. -/
class PatternTheory : Prop where
  produce {We : Type} {ν : We → ℝ} (S : Stage ν) (h : S.Refined) :
    ∃ (U : Studio) (P : Carpet U) (D : Drawing P ν), Pattern S D

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
