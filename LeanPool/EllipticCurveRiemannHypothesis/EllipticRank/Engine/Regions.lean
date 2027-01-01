/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Core

/-! # Regions, sockets and key renaming -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

variable {s : AlphabetH} {a b : Target s}

/-- The internal object of sets of stores of `s`. -/
@[internal] def regions (s : AlphabetH) : NSA.Obj.{1} := ★(Set s.Store)
/-- A region of memory. -/
abbrev Region (s : AlphabetH) : Type 1 := regions s

instance : Membership (Store s) (Region s) := ⟨fun U j => ★(j ∈ U)⟩
instance : HasSubset (Region s) := ⟨fun U V => ∀ ⦃i⦄, i ∈ U → i ∈ V⟩
instance : Compl (Region s) := ⟨fun U => ★(Uᶜ)⟩

@[simp] theorem mem_compl {U : Region s} {i} : i ∈ Uᶜ ↔ i ∉ U := by standardize; rfl

@[simp] theorem compl_compl_region (U : Region s) : Uᶜᶜ = U := by standardize; simp

theorem flip_compl {U V : Region s} (h : U ⊆ Vᶜ) : V ⊆ Uᶜ :=
  fun _ v => mem_compl.mpr (fun u => mem_compl.mp (h u) v)

/-- The internal function of the socket `f` on stores. -/
@[internal] def Socket.fn (f : Socket s) (j : Store s) : Store s := ★(f j)
instance : CoeFun (Socket s) (fun _ => Store s → Store s) := ⟨Socket.fn⟩

namespace Socket
variable (f g : Socket s)

/-- The region of stores in the range of the socket `f`. -/
@[internal] def range : Region s := ★(Set.range f)
theorem mem_range {j} : j ∈ f.range ↔ ∃ i, f i = j := by standardize; rfl
@[simp] theorem mem (i) : f i ∈ f.range := f.mem_range.mpr ⟨_,rfl⟩

/-- The socket sending `j` to `f (g j)`. -/
@[internal] def comp : Socket s := ★(g.trans f)
@[simp] theorem comp_apply (i) : f.comp g i = f (g i) := by standardize; rfl

/-- The identity socket of the alphabet `s`. -/
@[internal] def id (s : AlphabetH) : Socket s := ★(Function.Embedding.refl _)
@[simp] theorem id_apply (i) : id s i = i := by standardize; rfl

theorem injective : Function.Injective f := by
  intro x y h
  standardize with h
  exact f.injective h

@[ext] theorem ext (h : ∀ i, f i = g i) : f = g := by
  standardize with h; exact Function.Embedding.ext h

/-- The sockets `f` and `g` are apart: the range of `f` lies in the complement of the range of `g`.
-/
@[internal] def Apart : Prop := f.range ⊆ g.rangeᶜ
theorem Apart.symm {f g : Socket s} (h : f.Apart g) : g.Apart f := flip_compl h

end Socket

namespace Key

/-- The tag of the key `k`. -/
@[internal] def tag (k : Key s) : Tag s := ★(k.tag)
/-- The time of the key `k`. -/
@[internal] def time (k : Key s) : ℝˢ := ★(k.time)
/-- The store of the key `k`. -/
@[internal] def store (k : Key s) : Store s := ★(k.store)
/-- The key `k` with its time increased by `d` and its store mapped through `f`. -/
@[internal] def rename (f : Socket s) (d : ℝˢ) (k : Key s) : Key s := ★(k.rename f d)

variable (f g : Socket s) (d e : ℝˢ) (k : Key s)

@[simp] theorem tag_rename : (k.rename f d).tag = k.tag := by standardize; rfl
@[simp] theorem time_rename : (k.rename f d).time = k.time + d := by standardize; rfl
@[simp] theorem store_rename : (k.rename f d).store = f k.store := by standardize; rfl

end Key

end OAI.NumberTheory.EllipticRank.Engine
