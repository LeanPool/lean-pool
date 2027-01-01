/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp.Block

/-!
# A train of blocks satisfying a request
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

variable {D : Type}

open scoped Classical in
/-- Split the request into a train of blocks. -/
structure Train (M : Market) (r : Request M.S D) where
  /-- The finite type indexing the cars of the train. -/
  I : Type
  [finite : Fintype I]
  /-- The sub-request carried by each index of the train. -/
  req : I → Request M.S D
  edge (i) : (req i).edge = r.edge
  width : ∑ i, (req i).width = r.width
  mark : ∑ i, (req i).mark ≤ r.mark
  /-- The block serving each sub-request. -/
  block (i : I) : Block M (req i)

open scoped Classical in
attribute [instance] Train.finite

variable [Fintype D]

namespace Train

variable {M : Market} {r : Request M.S D} (T : Train M r)

open scoped Classical in
/-- Total reserve on train. -/
def reserve : ℝ := ∑ i, (T.block i).reserve

open scoped Classical in
lemma mass : ∑ i, (T.req i).mass ≤ r.mass := by
  change ∑ i, (qty (T.req i).width + (T.req i).mark) ≤ qty r.width + r.mark
  rw [Finset.sum_add_distrib, ← qty_sum, T.width]
  exact add_le_add le_rfl T.mark

open scoped Classical in
/-- Train good with uniformly bounded blocks. -/
structure Runs (N L H s : ℕ) : Prop where
  good (i) : (T.block i).Good N L H
  fits (i) : (T.block i).Fits s

variable {T} {N L H s : ℕ}

open scoped Classical in
lemma Runs.length (h : T.Runs N L H s) : Fintype.card T.I ≤ r.mass := by
  apply le_trans _ T.mass
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ _ from (h.good i).pos)

end Train

open scoped Classical in
/-- Achievable reserve z with block parameters and size cap as indicated. -/
def Ships (M : Market) (N L H s : ℕ) (r : Request M.S D) (z : ℝ) : Prop :=
  ∃ T : Train M r, T.Runs N L H s ∧ T.reserve ≤ z

namespace Ships

variable {M : Market} {N L H s : ℕ} {r : Request M.S D} {z : ℝ}

open scoped Classical in
lemma mono (h : Ships M N L H s r z) {u} (e : z ≤ u) :
    Ships M N L H s r u :=
  let ⟨_, g, f⟩ := h; ⟨_, g, f.trans e⟩

open scoped Classical in
lemma one {B : Block M r} (g : B.Good N L H) (f : B.Fits s) (e : B.reserve ≤ z) :
    Ships M N L H s r z :=
  ⟨⟨Unit, fun _ => r, fun _ => rfl, by simp, by simp, fun _ => B⟩,
    ⟨fun _ => g, fun _ => f⟩, by simpa [Train.reserve]⟩

open scoped Classical in
lemma empty (hw : r.width = 0) (nn : 0 ≤ z) : Ships M N L H s r z :=
  ⟨⟨Empty, Empty.elim, fun i => i.elim, by simp [hw], by simp, fun i => i.elim⟩,
    ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩, by simpa [Train.reserve]⟩

open scoped Classical in
lemma sum {J : Type} [Fintype J] {b : J → Request M.S D} {u : J → ℝ}
    (h : ∀ j, Ships M N L H s (b j) (u j))
    (edge : ∀ j, (b j).edge = r.edge)
    (width : ∑ j, (b j).width = r.width)
    (mark : ∑ j, (b j).mark ≤ r.mark)
    (le : ∑ j, u j ≤ z) : Ships M N L H s r z := by
  choose T g f using h
  exact ⟨{
    I := Σ j, (T j).I
    req := fun p => (T p.1).req p.2
    edge := fun p => ((T p.1).edge p.2).trans (edge p.1)
    width := by simpa only [Fintype.sum_sigma, Train.width]
    mark := by rw [Fintype.sum_sigma]
               exact (Finset.sum_le_sum fun j _ => (T j).mark).trans mark
    block := fun p => (T p.1).block p.2
  }, ⟨fun p => (g p.1).good p.2, fun p => (g p.1).fits p.2⟩, by
    simp only [Train.reserve, Fintype.sum_sigma]
    exact (Finset.sum_le_sum fun j _ => f j).trans le⟩

open scoped Classical in
lemma add {a b : Request M.S D} {u v : ℝ}
    (ha : Ships M N L H s a u)
    (hb : Ships M N L H s b v)
    (ea : a.edge = r.edge)
    (eb : b.edge = r.edge)
    (width : a.width + b.width = r.width)
    (mark : a.mark + b.mark ≤ r.mark)
    (le : u + v ≤ z) : Ships M N L H s r z :=
  sum (b := fun t : Bool => cond t a b) (u := fun t => cond t u v)
    (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) <;> assumption)
    (by simpa) (by simpa) (by simpa)

open scoped Classical in
lemma scale (h : Ships M N L H s r z) (n : ℕ) :
    Ships M N L H s (r.scale n) (n * z) :=
  sum (fun _ : Fin n => h) (fun _ => rfl)
    (by simp [Request.scale]) (by simp [Request.scale]) (by simp)

end Ships

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
