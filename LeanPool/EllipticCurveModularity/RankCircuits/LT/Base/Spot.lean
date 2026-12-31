/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Basis

/-! # Places over a row as Galois orbits of embeddings -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

open scoped Classical in
private def orbitSetoid (K : Type) [Field K] (r : Row) : Setoid (Emb K) where
  r a b := ∃ g, airLoc r g • a = b
  iseqv := {
    refl a := ⟨1, by simp⟩
    symm := by rintro a _ ⟨g,rfl⟩; exact ⟨g⁻¹, by simp⟩
    trans := by rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨h*g, by simp [mul_smul]⟩ }

open scoped Classical in
/-- The places of `K` over row `r`: orbits of embeddings of `K` under the local Galois group. -/
def Spot (K : Type) [Field K] (r : Row) : Type :=
  Quotient (orbitSetoid K r)

namespace Spot
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

open scoped Classical in
/-- The place determined by the embedding `a`. -/
def of (r : Row) : Emb K → Spot K r := Quotient.mk _
open scoped Classical in
/-- A chosen embedding representing the place `v`. -/
def rep (v : Spot K r) : Emb K := Quotient.out v

omit [NumberField K] in
open scoped Classical in
@[simp] lemma of_rep (v : Spot K r) : of r v.rep = v := Quotient.out_eq v

omit [NumberField K] in
open scoped Classical in
lemma of_surjective : Function.Surjective (of r (K:=K)) := fun v => ⟨_, v.of_rep⟩

open scoped Classical in
instance : Fintype (Spot K r) := Fintype.ofSurjective _ of_surjective
open scoped Classical in
instance : Nonempty (Spot K r) := ⟨of r (Classical.arbitrary _)⟩

omit [NumberField K] in
open scoped Classical in
lemma of_eq {a b : Emb K} : of r a = of r b ↔ ∃ g, airLoc r g • a = b :=
  Quotient.eq

omit [NumberField K] in
open scoped Classical in
@[simp] lemma of_smul (g : GalAir r) (a : Emb K) : of r (airLoc r g • a) = of r a :=
  (of_eq.mpr ⟨g,rfl⟩).symm

variable (v : Spot K r)

open scoped Classical in
/-- The finite set of embeddings that determine the place `v`. -/
def fiber : Finset (Emb K) := Finset.univ.filter fun a => of r a = v

open scoped Classical in
@[simp] lemma mem_fiber (a : Emb K) : a ∈ v.fiber ↔ of r a = v := by simp [fiber]

open scoped Classical in
/-- The local degree of `v`: the number of embeddings in its orbit. -/
@[expose] def deg : ℕ := v.fiber.card
open scoped Classical in
lemma deg_pos : 0 < v.deg := Finset.card_pos.mpr ⟨v.rep, by simp⟩

open scoped Classical in
lemma sum_deg (K : Type) [Field K] [NumberField K] (r : Row) :
    ∑ v : Spot K r, v.deg = Module.finrank ℚ K := by
  simp only [deg, fiber, Finset.card_filter]
  rw [Finset.sum_comm]; simp [Emb.card]

open scoped Classical in
lemma deg_le : v.deg ≤ Module.finrank ℚ K := by
  rw [← Emb.card]; exact Finset.card_le_univ _

open scoped Classical in
/-- The place of `K` under the place `w` of `L`, obtained by restricting a representative embedding
along `f`. -/
def under (f : K →+* L) (w : Spot L r) : Spot K r := of r (w.rep.comp f)

omit [NumberField K] [NumberField L] in
open scoped Classical in
@[simp] lemma under_of (r : Row) (f : K →+* L) (a : Emb L) :
    (of r a).under f = of r (a.comp f) := by
  obtain ⟨g,h⟩ := of_eq.mp (of_rep (of r a))
  exact of_eq.mpr ⟨g, (Emb.smul_comp _ _ _).symm.trans (congrArg (·.comp f) h)⟩

omit [NumberField K] in
open scoped Classical in
@[simp] lemma under_id : v.under (RingHom.id _) = v := v.of_rep

open scoped Classical in
lemma under_surjective (f : K →+* L) : Function.Surjective (under (r:=r) f) := by
  rintro v
  obtain ⟨b,h⟩ := v.rep.extend f
  exact ⟨of r b, by rw [under_of,h,of_rep]⟩

omit [NumberField K] [NumberField L] in
open scoped Classical in
lemma under_comp {M : Type} [Field M] (f : K →+* L) (g : L →+* M)
    (w : Spot M r) : w.under (g.comp f) = (w.under g).under f :=
  (under_of r f (w.rep.comp g)).symm

open scoped Classical in
private def layer : IntermediateField (Ground r) (Air r) :=
  Subalgebra.IsAlgebraic.toIntermediateField (S :=
    ({B.eval r v.rep with commutes' := fun _ => B.algebraMap_apply ..} :
      B K r →ₐ[Ground r] Air r).range) (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)

open scoped Classical in
/-- The completion of `K` at the place `v`, realized as the field `layer v`. -/
def F : Type := layer v

open scoped Classical in
@[no_expose] instance : NormedField v.F := inferInstanceAs (NormedField (layer v))
open scoped Classical in
@[no_expose] instance : NormedAlgebra (Ground r) v.F :=
  inferInstanceAs (NormedAlgebra (Ground r) (layer v))

open scoped Classical in
/-- The inclusion of the completion `v.F` into `Air r`. -/
def embed : v.F →+* Air r := (layer v).val.toRingHom

open scoped Classical in
/-- The ring homomorphism from `B K r` to `v.F` given by evaluating at the representative embedding
of `v`. -/
def read : B K r →+* v.F := (B.eval r v.rep).codRestrict (layer v) (fun x => ⟨x,rfl⟩)

open scoped Classical in
lemma embed_read (x : B K r) : v.embed (v.read x) = x v.rep := by rfl
open scoped Classical in
lemma norm_embed (x : v.F) : ‖v.embed x‖ = ‖x‖ := by rfl

open scoped Classical in
lemma read_surjective : Function.Surjective v.read := by
  intro y
  obtain ⟨x,h⟩ := y.property
  exact ⟨x, Subtype.ext h⟩

open scoped Classical in
lemma embed_isometry : Isometry v.embed :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_embed, ← dist_eq_norm]

open scoped Classical in
lemma embed_algebraMap (c : Ground r) :
    v.embed (algebraMap _ _ c) = algebraMap _ _ c := by rfl

open scoped Classical in
lemma read_algebraMap (c : Ground r) :
    v.read (algebraMap _ _ c) = algebraMap _ _ c :=
  v.embed.injective (by rw [embed_read, embed_algebraMap, B.algebraMap_apply])

open scoped Classical in
instance : CharZero v.F := v.embed.charZero

open scoped Classical in
instance : NontriviallyNormedField v.F where
  non_trivial := by
    obtain ⟨c,h⟩ := NormedField.exists_one_lt_norm (Ground r)
    exact ⟨algebraMap (Ground r) v.F c, by simpa⟩

open scoped Classical in
instance : FiniteDimensional (Ground r) v.F :=
  .of_surjective ({v.read with commutes' := v.read_algebraMap} :
    B K r →ₐ[Ground r] v.F).toLinearMap v.read_surjective

open scoped Classical in
instance : ProperSpace v.F := FiniteDimensional.proper (Ground r) _
open scoped Classical in
instance : MeasurableSpace v.F := borel _
open scoped Classical in
instance : BorelSpace v.F := ⟨rfl⟩

open scoped Classical in
@[fun_prop] lemma continuous_embed : Continuous v.embed := v.embed_isometry.continuous
open scoped Classical in
@[fun_prop] lemma continuous_read : Continuous v.read :=
  ({v.read with commutes' := v.read_algebraMap} : B K r →ₐ[Ground r]
      v.F).toLinearMap.continuous_of_finiteDimensional

variable {p : Nat.Primes}
open scoped Classical in
instance (v : Spot K (some p)) : IsUltrametricDist v.F :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (v.embed x) (v.embed y) (v.embed z)⟩

open scoped Classical in
instance (v : Spot K none) : NormedAlgebra ℝ v.F := instNormedAlgebraGroundF v
open scoped Classical in
instance (v : Spot K (some p)) : NormedAlgebra ℚ_[p] v.F := instNormedAlgebraGroundF v
open scoped Classical in
instance (v : Spot K none) : FiniteDimensional ℝ v.F := instFiniteDimensionalGroundF v
open scoped Classical in
instance (v : Spot K (some p)) : FiniteDimensional ℚ_[p] v.F := instFiniteDimensionalGroundF v

open scoped Classical in
/-- The embedding of `K` into its completion at `v`. -/
def diag : K →+* v.F := v.read.comp (B.diag r)

open scoped Classical in
@[simp] lemma read_diag (x : K) : v.read (B.diag r x) = v.diag x := by rfl
open scoped Classical in
lemma embed_diag (x : K) : v.embed (v.diag x) = liftAir r (v.rep x) := by
  rw [← read_diag, embed_read, B.diag_apply]

open scoped Classical in
lemma dense : DenseRange v.diag :=
  v.read_surjective.denseRange.comp (B.dense K r) v.continuous_read

open scoped Classical in
variable {v} in
lemma norm_read {a : Emb K} (h : of r a = v) (x : B K r) :
    ‖v.read x‖ = ‖x a‖ := by
  obtain ⟨g, hg⟩ := of_eq.mp ((of_rep v).trans h.symm)
  rw [← norm_embed, embed_read, ← hg, x.equiv, norm_galAir]

end Spot
end OAI.NumberTheory.RankCircuits.LT
