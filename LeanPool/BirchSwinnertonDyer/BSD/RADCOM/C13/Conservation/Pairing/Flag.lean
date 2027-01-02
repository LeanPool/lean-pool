/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Conservation.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Sound
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.ProductDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.SoundProduct
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.BoxSubmodel
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Bundle
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-!
# Pencils with a distinguished cut
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- A pen with a distinguished cut. -/
structure Flag (T : Tower) (W : Coh) where
  /-- The underlying pen of the flag. -/
  F : Pen T W.C
  /-- The distinguished cut at each width. -/
  X : HMat ℕ → W.G.Cut

namespace Flag
variable {T : Tower} {W : Coh} (A : Flag T W)

/-- The support of the flag's pen. -/
abbrev supp := A.F.supp
/-- The domain of the flag's pen. -/
abbrev dom := A.F.dom
/-- The degree of the distinguished cut. -/
abbrev deg := A.F.cutDeg A.X
/-- The subobject of the generating pen cut out by `X`. -/
abbrev sub := A.F.gen.sub A.X

/-- The flag on the product pen with the cylinder of the cut. -/
def prod (G : Pen T W.C) : Flag T W :=
  ⟨A.F.prod G, (A.F.prod G).gen.cylR A.F.gen G.gen A.X⟩

variable [W.Linear KB]

/-- A sound bundle pen with a flat cut. -/
structure Good : Prop where
  sound : A.F.Sound W.Bundle
  flat : Flat A.F A.X

variable {A}

/-- A good product flag `H` of a good flag `A` and a sound pen `G` whose cut is the cylinder of the
cut of `A`. -/
structure Product (H A : Flag T W) (G : Pen T W.C) : Prop
    extends H.F.Product A.F G where
  left : A.Good
  right : G.Sound W.Bundle
  both : H.Good
  split {x y} : x ∈ A.dom → y ∈ G.dom → H.X (x+y) = A.X x * G.gen.full y

variable [W.Strict]
theorem Product.deg {G H} (p : Product H A G) {x y} (hx : x ∈ A.dom) (hy : y ∈ G.dom) :
    H.deg (x+y) = len (A.X x) * W.d (G.obj y) + A.deg x * W.r (G.obj y) := by
  rw [Flag.deg, Pen.cutDeg, p.split hx hy, p.obj hx hy]
  exact (p.left.flat.reg hx).deg_mul_full (p.right.all hy)

variable [T.Laws]

theorem Good.product (a : A.Good) {G} (g : Pen.Sound G W.Bundle) (hd : Disjoint A.supp G.supp) :
    (A.prod G).Product A G := by
  have p : (A.prod G).F.Product A.F G := a.sound.product_bundle g hd
  have h := a.sound.prod_bundle g hd
  have prod' : (A.prod G).F.gen.Product A.F.gen G.gen := p.pushT W.η
  have flat := prod'.cylR_flat h.lex.gen a.sound.lex.gen g.ex.gen a.sound.linear.gen g.linear.gen
    (fun _ _ => Ob.flat _) a.flat.flat
  obtain ⟨_,ha⟩ := a.sound.nonempty
  obtain ⟨_,hg⟩ := g.nonempty
  refine ⟨p,a,g,⟨h, ?_, flat.toFlatCut⟩, flat.split⟩
  refine flat.reg_all h.toDomain h.all (p.mem ha hg) ?_
  change W.Reg _ ((A.prod G).F.gen.cylR A.F.gen G.gen A.X _)
  rw [flat.split ha hg, p.obj ha hg]
  exact (a.flat.reg ha).mul ((g.all hg).reg_full)

omit [W.Strict] in
theorem Good.sub (a : A.Good) : A.sub.Fine :=
  ⟨a.flat.flat.sub a.sound.lex.gen, a.sound.linear.gen.sub a.flat.flat.toStable, a.sound.nonempty⟩

theorem Good.prod_rank (a : A.Good) {G} (g : Pen.Sound G W.Bundle) (hd : Disjoint A.supp G.supp)
    {K} (k : Pen.Product K A.sub G.gen) (kf : K.Fine) {x} (hx : x ∈ (A.prod G).dom) :
    x ∈ K.dom ∧ (K.obj x).rk = len ((A.prod G).X x) := by
  have p := a.product g hd
  have b := (p.toProduct.pushT W.η).cylR_sub k a.sound.toDomain g.toDomain
    p.both.sound.lex.gen kf.lex (fun _ _ => Ob.flat _) a.flat.flat.toStable
  refine ⟨b.dom.subset hx, ?_⟩
  have e := (b.monic hx).len_eq
  rw [← Arr.len_im, b.im hx, b.src hx] at e
  exact e.symm

end Flag
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
