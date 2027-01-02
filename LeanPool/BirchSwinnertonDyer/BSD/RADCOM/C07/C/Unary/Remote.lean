/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Unary.Coupon
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Map
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Remote actions

External candidate lives in generic rank-UP, with neutral lifts of
action arrows. Return operation brings laws in, each law uniformly
over the remote action.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Filter Topology
open scoped Quaternion

variable {T : Tower} {N G H : Sheet}

/-- The coupon with pen pushed along `L` and cuts transported by `L`. -/
def Coupon.push (c : Coupon T G) (L : G.Map H) [L.PP] : Coupon T H :=
  ⟨c.Z.push L, c.D, fun d => L.cut (c.cut d)⟩

variable [N.Ab] [G.Ab] [N.Length] [G.Length] [N.Tensor] [G.Tensor]
variable (η : N.Map G) [η.Total] [η.PP] [η.LengthPreserving]
  (u : Ultrafilter ℕ)

/-- A remote action: pens in the ultrapower sheet, one per voter, whose action maps lift to neutral
arrows. -/
structure Remote (T : Tower) (r : Recipe) (U : N.Ob) where
  /-- The pen in the ultrapower sheet assigned to the voter `v`. -/
  g (v : Voter T N r) : Pen T (UP u (fun _ => G))
  supp (v) : (g v).supp = v.pen.supp
  dom (v) : (g v).dom = v.pen.dom
  obj (v d) : (g v).obj d = (UP.diag u G).ob (η.ob (v.pen.obj d * U))
  lift (v d d' s) :
    ∃ a, (a :ₒ (UP.diag u N).ob (v.pen.obj d * U) ⟶
      (UP.diag u N).ob (v.pen.obj d' * U)) ∧
      (UP.map u (fun _ => η)).arr a = (g v).map d d' s

variable {r : Recipe} {U : N.Ob} [G.Rectangle] [G.ProductLength]

namespace Remote
variable {η u}

/-- The diagonal image of `f d` tensored with the identity of `U` is a homomorphism between the
remote pens of `v` and `w`. -/
def Natural (R : Remote η u T r U) (v w : Voter T N r) (f : HMat ℕ → G.Arr) : Prop :=
  (R.g v).Hom (R.g w) (fun d => (UP.diag u G).arr (f d * (η.ob U).id))

/-- The diagonal image of the spectator coupon accepts the remote pen of `v` at price `p`. -/
def Owns (Y : Tests T G) (R : Remote η u T r U) (v : Voter T N r) (c : Coupon T G) (p : Price) :
    Prop :=
  ((c.spect (η.ob U)).push (UP.diag u G)).Accepts (Y.push (UP.diag u G)) r.x (R.g v) p

end Remote

variable [N.Linear KB] [G.Linear KB]

/-- Remote candidate satisfying all the laws for a single rotation. -/
structure Single (Y : Tests T G) (q : ℍ) (R : Remote η u T r U) : Prop where
  fine {v : Voter T N r} : v.Valid → (R.g v).Fine
  natural {v w : Voter T N r} {f} :
    v.Valid → w.Valid → (v.pen.push η).Hom (w.pen.push η) f →
    R.Natural v w f
  owns {v : Voter T N r} {c : Coupon T G} :
    v.Valid → c.Loose η v → R.Owns Y v c (c.rotatedPrice η Y v q)

/-- Return: each law eventually passes, uniformly over remote candidates. -/
structure Portal (Y : Tests T G) (l : Filter (Remote η u T r U → Reset T r U)) :
    Prop where
  neBot : l.NeBot
  simultaneous {I : Type} {P : (Remote η u T r U → Reset T r U) → I → Prop} :
    (∀ i, ∀ᶠ p in l, P p i) → ∀ᶠ p in l, ∀ i, P p i
  fine (v : Voter T N r) :
    ∀ᶠ p in l, ∀ R, (R.g v).Fine → ((p R).apply v).Fine
  natural {v w : Voter T N r} {f} : (v.pen.push η).Hom (w.pen.push η) f →
    ∀ᶠ p in l, ∀ R, R.Natural v w f → (p R).Natural η v w f
  owns {v : Voter T N r} {c : Coupon T G} : c.Loose η v →
    ∀ᶠ p in l, ∀ R t, (R.g v).Fine → R.Owns Y v c t → (p R).Owns η Y v c t

end OAI.NumberTheory.BSD.RADCOM.Rot
