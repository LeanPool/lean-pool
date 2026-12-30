/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Signal
import Mathlib.Topology.Algebra.Group.Units

/-! # Truncation of ideles to finitely many rows -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

open scoped Classical in
/-- A finite set of primes. -/
abbrev Parcel := Finset Nat.Primes
open scoped Classical in
/-- The idele group of `K`, the units of its adele ring. -/
abbrev Ide (K : Type) [Field K] [NumberField K] := (Ade K)ˣ

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
/-- The set of rows consisting of the real row and the primes in `S`. -/
@[expose] def runs (S : Parcel) : Set Row :=
  {r | match r with
    | none => True
    | some p => p ∈ S}

open scoped Classical in
lemma runs_some {S : Parcel} {p : Nat.Primes} : some p ∈ runs S ↔ p ∈ S := Iff.rfl
open scoped Classical in
lemma runs_none {S : Parcel} : none ∈ runs S := trivial

open scoped Classical in
/-- The product of the local unit groups `(B K r)ˣ` over the rows in `runs S`. -/
abbrev Trunk (S : Parcel) (K : Type) [Field K] [NumberField K] :=
  (r : runs S) → (B K r.val)ˣ

open scoped Classical in
/-- The projection of an idele to its components at the rows in `runs S`. -/
@[expose] def trunk (S : Parcel) : Ide K →* Trunk S K :=
  MonoidHom.pi (fun r => Ade.getU r.val)

open scoped Classical in
/-- Tending to one in the rows runs S (including infinity). -/
@[expose] def head (S : Parcel) : Filter (Ide K) :=
  comap (trunk S) (𝓝 1)

variable {S : Parcel}

open scoped Classical in
lemma tendsto_head {ι : Type*} {l : Filter ι} {f : ι → Ide K} :
    Tendsto f l (head S) ↔
      ∀ r ∈ runs S, Tendsto (fun i => Ade.getU r (f i)) l (𝓝 1) := by
  rw [head, tendsto_comap_iff, tendsto_pi_nhds]
  exact Subtype.forall

open scoped Classical in
lemma head_get {r} (hr : r ∈ runs S) :
    Tendsto (Ade.getU r) (head (K := K) S) (𝓝 1) :=
  tendsto_head.mp tendsto_id _ hr

open scoped Classical in
lemma head_none :
    Tendsto (Ade.getU none) (head (K := K) S) (𝓝 1) :=
  head_get runs_none

open scoped Classical in
lemma head_some {p} (hp : p ∈ S) :
    Tendsto (Ade.getU (some p)) (head (K := K) S) (𝓝 1) :=
  head_get hp

open scoped Classical in
lemma nhds_head : 𝓝 1 ≤ head (K := K) S := by
  rw [← tendsto_id', tendsto_head]
  intro r _
  simpa only [map_one, id_eq] using
    (show Continuous (Ade.getU r (K := K)) from Units.continuous_map
      (Ade.continuous_get r)).tendsto 1

open scoped Classical in
lemma head_anti : Antitone (head (K := K)) := by
  intro S T h
  rw [← tendsto_id', tendsto_head]
  rintro (_|p) hp
  · exact head_none
  · exact head_some (h hp)

open scoped Classical in
lemma tip_mul {ι : Type*} {l : Filter ι} {f g : ι → Ide K}
    (hf : Tendsto f l (head S)) (hg : Tendsto g l (head S)) :
    Tendsto (fun i => f i * g i) l (head S) :=
  tendsto_head.mpr (fun r hr => by
    simpa only [map_mul, mul_one] using
      (tendsto_head.mp hf r hr).mul (tendsto_head.mp hg r hr))

open scoped Classical in
lemma tip_div {ι : Type*} {l : Filter ι} {f g : ι → Ide K}
    (hf : Tendsto f l (head S)) (hg : Tendsto g l (head S)) :
    Tendsto (fun i => f i / g i) l (head S) := by
  simp_rw [tendsto_head, map_div] at *
  exact fun r hr => by simpa only [div_one] using (hf r hr).div' (hg r hr)

open scoped Classical in
lemma trunk_P {p} (hp : p ∉ S) (v : Spot K (some p)) :
    trunk S v.P = 1 := by
  funext r
  have ne : r.val ≠ some p := fun e => hp (runs_some.mp (e ▸ r.prop))
  exact Units.ext (Ade.post_apply_of_ne ne _)

open scoped Classical in
lemma tip {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x)
    {x} (hx : trunk S x = 1) : P x := by
  obtain ⟨_,hu,hu'⟩ := h
  exact hu' (by simpa [hx] using mem_of_mem_nhds hu)

open scoped Classical in
lemma tip_adj {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x) :
    ∀ᶠ x in head S, ∀ y, trunk S y = 1 → P (x / y) := by
  obtain ⟨u,hu,hu'⟩ := h
  refine ⟨u,hu, fun x hx y hy => hu' ?_⟩
  simpa only [Set.mem_preimage, map_div, hy, div_one]

open scoped Classical in
/-- Weak approximation. -/
class Gust : Prop where
  dense {K : Type} [Field K] [NumberField K] (S : Parcel) :
    DenseRange (fun x : Kˣ => trunk S (Ade.diagU x))

end OAI.NumberTheory.RankCircuits.LT.CFT
