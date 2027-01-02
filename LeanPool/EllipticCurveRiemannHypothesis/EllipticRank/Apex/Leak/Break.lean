/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Leak.Roll
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Leak.Cross
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Cloning

/-! # Packs of typed signals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}
open scoped Classical in
local notation "B" => A.repeatOn R (I × Fin k)

open scoped Classical in
/-- A pack on the studio `E`: signals `f : E.Ω → X A R I k` and `g : E.Ω → Y A R` with typing proofs
`tx` and `ty`. -/
structure Pack (E : Studio ι) (A : Problem ι) (R I : Type) (k : ℕ) where
  /-- The signal on `E.Ω` with values in `X A R I k`. -/
  f : E.Ω → X A R I k
  /-- The signal on `E.Ω` with values in `Y A R`. -/
  g : E.Ω → Y A R
  tx : XTyped f
  ty : YTyped g

namespace Pack
variable (P : Pack E A R I k)

open scoped Classical in
/-- Digit expansion to binary, sharing Y. -/
def bit : (B).Wire → E.Ω → Dig :=
  Sum.elim (fun x t => read (P.f t x.1 x.2.1.1 x.2.2) x.2.1.2)
    (fun y t => P.g t y.1 y.2)

open scoped Classical in
lemma typed : Ping.Typed P.bit := by
  rintro (x | y)
  · exact (P.tx ..).map (fun b => read b x.2.1.2)
  · exact P.ty ..

open scoped Classical in
/-- The pair `(P.f t, P.g t)`. -/
def all (t) := (P.f t,P.g t)

open scoped Classical in
lemma live (l : τ.Live G P.all) : τ.Live G (Ping.wire P.bit) := by
  refine Live.pi ?_
  rintro (x | y)
  · exact l.map fun p => read (p.1 x.1 x.2.1.1 x.2.2) x.2.1.2
  · exact l.map fun p => p.2 y.1 y.2

open scoped Classical in
lemma height (l : τ.Live G P.all) (g : τ.Good G) :
    τ.H G P.all ≤ τ.H G (Ping.wire P.bit) := by
  refine g.H_mono (P.live l) fun _ _ h => Prod.ext ?_ ?_
  · exact funext fun r => funext fun i => funext fun x =>
      ext fun j => congrFun h (.inl (r,(i,j),x))
  · exact funext fun r => funext fun y => congrFun h (.inr (r,y))

open scoped Classical in
/-- The component `z.2.1.2` of the element `z`. -/
def tick (z : (B).Z) := z.2.1.2

open scoped Classical in
/-- The signal obtained from `P.f` by applying `s` to every bit vector it takes. -/
def atX (s : Bits k → Bits k) : E.Ω → X A R I k :=
  fun t r i x => s (P.f t r i x)

open scoped Classical in
omit [Finite R] [Finite I] in
lemma type_at (s) : XTyped (P.atX s) := fun r i x => (P.tx r i x).map _

open scoped Classical in
/-- Single cyclic output when X inputs transformed. -/
def view (s : Bits k → Bits k) (z : (B).Z) :=
  fun t => output A (P.atX s) P.g t z.1 z.2.1.1 z.2.2

open scoped Classical in
/-- The bit vector `scale j * x`. -/
def raise (j : Fin k) (x : Bits k) := scale j * x

open scoped Classical in
/-- The bit vector `lift j (read x j)`. -/
def loft (j : Fin k) (x : Bits k) := lift j (read x j)

open scoped Classical in
/-- Output after shift of X inputs, bringing digit j to the high bit. -/
def raised (z) := P.view (raise (tick z)) z

open scoped Classical in
private lemma map_sum {J M N : Type} [Finite J] [AddCommMonoid M] [AddCommMonoid N]
    (e : M →+ N) (v : J → E.Ω → M) :
    (fun t => e ((∑ᶠ i, v i) t)) = ∑ᶠ i, fun t => e (v i t) := by
  let := Fintype.ofFinite J
  funext
  simp [finsum_eq_sum_of_fintype]

open scoped Classical in
lemma raised_agree (z) :
    Agree (P.raised z) (fun t => scale (tick z) * P.view id z t) := by
  have via := map_sum (E := E) (AddMonoidHom.mulLeft (scale (tick z)))
    (J := Paths A z.2.2)
  rw [show (fun t => scale (tick z) * P.view id z t) =
    (fun t => AddMonoidHom.mulLeft (scale (tick z))
      ((fun u => output A P.f P.g u z.1 z.2.1.1 z.2.2) t)) from rfl]
  rw [output_paths,via,raised]
  unfold view
  rw [output_paths]
  exact agree_fin fun p => beam.mul _ (P.tx ..).color (P.ty ..).color _

open scoped Classical in
/-- Split into lower-digit term and an isolated digit j term. -/
lemma raised_peel (z) :
    Agree (P.raised z) (P.view (low (tick z)) z + P.view (loft (tick z)) z) := by
  unfold raised view
  rw [show P.atX (raise (tick z)) = P.atX (low (tick z)) + P.atX (loft (tick z)) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => peel ..]
  intro S p
  exact (output_add (P.type_at _) (P.type_at _) P.ty S p).map
    (fun v => v z.1 z.2.1.1 z.2.2)

open scoped Classical in
/-- The equivalence between the paths of `A` over `z.2.2` and the paths of `B` over `z`. -/
def paths (z : (B).Z) : Paths A z.2.2 ≃ Paths B z where
  toFun p := ⟨((z.1,z.2.1,p.val.1),(z.1,p.val.2)),rfl,rfl,rfl,p.property⟩
  invFun p := ⟨(p.val.1.2.2,p.val.2.2),p.property.2.2.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext
    (Prod.ext p.property.1.symm (Prod.ext p.property.2.2.1.symm rfl))
        (Prod.ext p.property.2.1.symm rfl)

open scoped Classical in
/-- Isolated term agrees with embedding of the binary output. -/
lemma loft_agree (z : (B).Z) :
    Agree (P.view (loft (tick z)) z) (fun t => lift (tick z) (Ping.sum P.bit z t)) := by
  rw [Ping.paths z, ← finsum_comp_equiv (paths z),map_sum]
  unfold view
  rw [output_paths]
  refine agree_fin fun p => ?_
  refine Agree.trans (Agree.of_eq ?_)
    (proj_map _ ((P.typed _).color.mul (P.typed _).color) _)
  unfold beam
  apply congrArg (ANG.proj (A.sz z.2.2))
  funext
  exact (link ..).symm

end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
