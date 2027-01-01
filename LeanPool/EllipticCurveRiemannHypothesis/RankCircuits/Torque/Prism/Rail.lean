/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Axis.Port
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Mahler.Twin

/-! # Routes, twin nodes and rails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Pas

/-- Ordering a pair of chunks. -/
structure Route where
  /-- The Boolean flag selecting which chunk of the pair comes first. -/
  first : Bool
  /-- The map on Booleans specifying whether each chunk is reversed. -/
  rev : Bool → Bool

namespace Route

instance : Inhabited Route := ⟨⟨false, fun _ => false⟩⟩

/-- The route with flag `false` and all offset bits `false`. -/
def natural : Route := ⟨false, fun _ => false⟩

variable {m : ℕ}

/-- Node → ordinal. -/
def pos (r : Route) : Twin m ≃ Fin (2*m) :=
  (twinOrder r.first r.rev).symm

lemma pos_apply (r : Route) (b : Bool) (i : Fin m) :
    (r.pos (b,i)).val = (if b = r.first then 0 else m) + (orient (r.rev b) i).val := by
  have e (z) : orient z (orient z i) = i := by cases z <;> simp [orient]
  unfold pos
  split
  · subst b
    have h := twinOrder_first r.first r.rev (orient (r.rev r.first) i)
    rw [e] at h
    rw [← h, Equiv.symm_apply_apply, val_fstRow, zero_add]
  · rename_i ne
    have he : b = !r.first := by revert ne; cases b <;> cases r.first <;> decide
    subst b
    have h := twinOrder_second r.first r.rev (orient (r.rev (!r.first)) i)
    rw [e] at h
    rw [← h, Equiv.symm_apply_apply, val_sndRow]

@[simp] lemma pos_natural : natural.pos = twinEquiv m := by
  apply Equiv.ext
  rintro ⟨(_|_),i⟩
  · apply Fin.ext
    rw [pos_apply, ← fstRow, val_fstRow]
    simp [natural, orient]
  · apply Fin.ext
    rw [pos_apply, ← sndRow, val_sndRow]
    simp [natural, orient]

end Route

/-- A cell's offsets as a function on Bool. -/
def offsets (g : ℤ) (b : Bool) : ℤ := if b then g else 0

@[simp] lemma offsets_false (g : ℤ) : offsets g false = 0 := rfl
@[simp] lemma offsets_true (g : ℤ) : offsets g true = g := rfl

/-- The integer node function on `Twin m` determined by the offsets of gap `g`. -/
def twinZ {m : ℕ} (g : ℤ) : Twin m → ℤ := twinNode (offsets g)

@[simp] lemma twinZ_false {m} (g : ℤ) (i : Fin m) : twinZ g (false,i) = i := by
  simp [twinZ, twinNode]

@[simp] lemma twinZ_true {m} (g : ℤ) (i : Fin m) : twinZ g (true,i) = i + g := rfl

/-- A port from `S` to `Twin m` together with an integer gap function on `S` that the port leaves
invariant. -/
structure Rail (S : Type*) (m : ℕ) where
  /-- The port from `S` to `Twin m`. -/
  strip : Port S (Twin m)
  /-- The integer gap function on `S`, left invariant by `strip`. -/
  gap : S → ℤ
  stable : strip.Free gap

namespace Rail

variable {S : Type*} {m : ℕ} (R : Rail S m)

/-- The port obtained from the rail's strip by taking the first component of `Twin m`. -/
def bit := R.strip.sub .fst

/-- The port obtained from the rail's strip by taking the second component of `Twin m`. -/
def page := R.strip.sub .snd

lemma get_eq (s : S) : R.strip.get s = (R.bit.get s,R.page.get s) := rfl

lemma orth : R.bit.Orth R.page := Port.fst_orth_snd.inside R.strip

@[simp] lemma bit_put (s : S) (a : Twin m) : R.bit.get (R.strip.put s a) = a.1 := by
  change (R.strip.get _).1 = _
  simp
@[simp] lemma page_put (s : S) (a : Twin m) : R.page.get (R.strip.put s a) = a.2 := by
  change (R.strip.get _).2 = _
  simp

lemma put_bit (s : S) (b) : R.bit.put s b = R.strip.put s (b, R.page.get s) := rfl

lemma put_page (s : S) (i) : R.page.put s i = R.strip.put s (R.bit.get s, i) := rfl

@[simp] lemma gap_put (s a) : R.gap (R.strip.put s a) = R.gap s := R.stable ..

@[simp] lemma gap_put_bit (s b) : R.gap (R.bit.put s b) = R.gap s := R.gap_put ..

@[simp] lemma gap_put_page (s i) : R.gap (R.page.put s i) = R.gap s := R.gap_put ..

/-- Disjointness and size control. -/
def Fits (k : ℕ) : Prop :=
  ∀ s, m ≤ (R.gap s).natAbs ∧ (R.gap s).natAbs + 2*m ≤ k

/-- The integer node at `s`: `twinZ` of the gap at `s`, evaluated at the strip value of `s`. -/
def node (s : S) : ℤ := twinZ (R.gap s) (R.strip.get s)

@[simp] lemma node_put (s a) : R.node (R.strip.put s a) = twinZ (R.gap s) a := by simp [node]

lemma node_eq (s) : R.node s = R.page.get s + (if R.bit.get s then R.gap s else 0) := rfl

/-- Weighted evaluation coefficient index. -/
def index (s : S) := twinEquiv m (R.strip.get s)

@[simp] lemma index_put (s a) : R.index (R.strip.put s a) = twinEquiv m a := by simp [index]

/-- The position given by the route `r s` at the value of the rail's strip on `s`. -/
def pos (r : S → Route) (s : S) := (r s).pos (R.strip.get s)

@[simp] lemma pos_natural : R.pos (fun _ => .natural) = R.index := by
  funext s
  simp [pos, index]

lemma pos_put {r} (h : R.strip.Free r) (s a) : R.pos r (R.strip.put s a) = (r s).pos a := by
  rw [pos, h, Port.get_put]

/-- `v` is affine in the rail node along each strip fiber. -/
def Affine (v : S → ℤ) : Prop :=
  ∀ s, ∃ a b : ℤ, ∀ i, v (R.strip.put s i) = a * R.node (R.strip.put s i) + b

lemma affine_node : R.Affine R.node := fun _ => ⟨1, 0, by simp⟩

lemma affine_free {v : S → ℤ} (h : R.strip.Free v) : R.Affine v :=
  fun s => ⟨0, v s, fun _ => by rw [h, zero_mul, zero_add]⟩

/-- `v` is monotone along each strip fiber with respect to the positions given by the routes `r`. -/
def Ordered {α : Type*} [Preorder α] (r : S → Route) (v : S → α) : Prop :=
  ∀ s t, R.strip.Fiber s t → R.pos r s ≤ R.pos r t → v s ≤ v t

/-- Combine independent ports. -/
def fromPair (b : Port S Bool) (p : Port S (Fin m)) (o : b.Orth p)
    (gap : S → ℤ) (bg : b.Free gap) (pg : p.Free gap) : Rail S m :=
  ⟨b.pair p o, gap, bg.pair pg o⟩

@[simp] lemma bit_fromPair (b p o gap bg pg) :
    (fromPair b p o gap bg pg : Rail S m).bit = b := b.pair_sub_fst p o
@[simp] lemma page_fromPair (b p o gap bg pg) :
    (fromPair b p o gap bg pg : Rail S m).page = p := b.pair_sub_snd p o

end Rail
end OAI.NumberTheory.RankCircuits.Prism
