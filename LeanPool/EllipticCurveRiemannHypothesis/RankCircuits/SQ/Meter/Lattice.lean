/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Mesh
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.X

/-! # Integer marks and rails of line grids -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter

open Growth NSA Tally HX HX.Obj

variable {G : Scale}

open scoped Classical in
/-- `x` is an integer multiple of `ε`: `x = (n - m) * ε` for natural numbers `n` and `m`. -/
def Mark (ε x : ℝˢ) := ∃ n m : ℕˢ, x = ((n : ℝˢ)-m)*ε

variable {ε A x y : ℝˢ}

open scoped Classical in
theorem mark_mul (n : ℕˢ) : Mark ε ((n : ℝˢ)*ε) := ⟨n,0,by cash⟩

open scoped Classical in
theorem mark_self : Mark ε ε := ⟨1,0,by cash⟩
open scoped Classical in
theorem mark_zero : Mark ε 0 := ⟨0,0,by cash⟩

open scoped Classical in
theorem Mark.add (h : Mark ε x) (k : Mark ε y) : Mark ε (x+y) := by
  obtain ⟨n,m,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := k
  exact ⟨n+a,m+b, by cash⟩

open scoped Classical in
theorem Mark.neg (h : Mark ε x) : Mark ε (-x) := by
  obtain ⟨n,m,rfl⟩ := h
  exact ⟨m,n,by cash⟩

open scoped Classical in
theorem Mark.sub (h : Mark ε x) (k : Mark ε y) : Mark ε (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

open scoped Classical in
theorem Mark.trans (h : Mark ε x) (k : Mark x y) : Mark ε y := by
  obtain ⟨n,m,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := k
  exact ⟨n*a+m*b,n*b+m*a,by cash⟩

open scoped Classical in
theorem Mark.count (h : Mark ε x) (pos : 0 < ε) (nn : 0 ≤ x) :
    ∃ n : ℕˢ, x = (n : ℝˢ)*ε := by
  obtain ⟨n,m,rfl⟩ := h
  exact ⟨n-m, by cash⟩

open scoped Classical in
/-- Same side of all cuts of the lattice (left-continuous convention). -/
def Together (ε x y : ℝˢ) := ∀ t, Mark ε t → (x ≤ t ↔ y ≤ t)

open scoped Classical in
theorem Together.shift (h : Together ε x y) {r} (e : Mark ε r) :
    Together ε (x-r) (y-r) := by
  intro t ht
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  exact h _ (ht.add e)

open scoped Classical in
/-- Uniform grain. -/
structure Rail (G : Scale) (A ε : ℝˢ) where
  /-- The grain with mesh `ε` from `-A` to `A`. -/
  grid : Grain G
  spec : grid.HasMesh (-A) A ε ε
  wide : 0 < A
  pos : 0 < ε
  mem (t) : t ∈ grid ↔ Mark ε t ∧ -A ≤ t ∧ t ≤ A
  card : (grid.card : ℝˢ) ≤ 2*A/ε + 1

namespace Rail

open scoped Classical in
/-- The rail of step `ε` on the interval `[-A, A]` with `2 * n` cells, where `n * ε = A`. -/
def line (pos : 0 < ε) (n : ℕˢ) (range : 0 < A) (eq : (n : ℝˢ) * ε = A)
    (ma : G.Mod A) (me : G.Mod ε) (mn : G.Mod n) :
    Rail G A ε where
  grid := Grain.line G (-A) ε (2*n) ma.neg me (by xtrop +cash)
  wide := range
  pos := pos
  spec := by
    convert Grain.line_mesh pos.le using 1; cash
  card := le_trans Grain.line_card (by cash)
  mem t := by
    have h : Mark ε A := eq ▸ mark_mul n
    have twice : (↑(2*n) : ℝˢ)*ε = 2*A := by cash
    rw [Grain.line_mem]
    constructor
    · rintro ⟨i,l,rfl⟩
      have t := mul_le_mul_of_nonneg_right (show (i:ℝˢ) ≤ ↑(2*n) by cash) pos.le
      exact ⟨h.neg.add (mark_mul i), by xtrop +cash⟩
    · rintro ⟨q,l,u⟩
      obtain ⟨i,e⟩ := (q.add h).count pos (by cash)
      have t := (mul_le_mul_iff_of_pos_right pos).mp (show (i:ℝˢ)*ε ≤ ↑(2*n)*ε by cash)
      exact ⟨i, by xtrop +cash⟩

open scoped Classical in
/-- The rail of step `ε` on `[-A, A]` where `A` is a mark of `ε`, using the count of steps from the
mark. -/
def make (mark : Mark ε A) (pos : 0 < ε) (range : 0 < A)
    (ma : G.Mod A) (mi : G.Mod ε⁻¹) :
    Rail G A ε :=
  let n := (mark.count pos range.le).choose
  have e : (n:ℝˢ)*ε = A := (mark.count pos range.le).choose_spec.symm
  have nn : 1 ≤ (n:ℝˢ) := by
    have : 0 < (n:ℝˢ) := by cash
    have : 0 < n := by cash
    cash
  line pos n range e ma (by xtrop) (by xtrop)

variable (s : Rail G A ε)

open scoped Classical in
theorem lo : s.grid.lo = -A := s.spec.lo
open scoped Classical in
theorem hi : s.grid.hi = A := s.spec.hi

open scoped Classical in
include s in
theorem mark : Mark ε A := by
  have h := ((s.mem _).mp s.grid.hi_mem).1
  rwa [s.hi] at h

open scoped Classical in
theorem inside (t) : s.grid.Inside t ↔ -A < t ∧ t ≤ A := by rw [Grain.Inside,s.lo,s.hi]

open scoped Classical in
theorem width (i) : s.grid.width i = ε :=
  (s.spec.upper i).antisymm (s.spec.lower i)

open scoped Classical in
theorem mass (i) : s.grid.mass i = G.res ε := by rw [Grain.mass_eq,s.width]

open scoped Classical in
theorem left (i) : s.grid.left i = s.grid.right i - ε := by
  have h := s.width i
  rw [Grain.width] at h
  cash

open scoped Classical in
theorem compare_mark {i t} (h : s.grid.Has i x) (m : Mark ε t) :
    x ≤ t ↔ s.grid.right i ≤ t := by
  constructor
  · intro le
    by_contra! lt
    have b := (s.inside _).mp h.inside
    have mt := (s.mem _).mpr ⟨m,b.1.le.trans le, lt.le.trans
      ((s.grid.right_le_hi _).trans s.hi.le)⟩
    exact h.1.not_ge (le.trans (Grain.le_left mt lt))
  · exact h.2.trans

open scoped Classical in
theorem together {i} (h : s.grid.Has i x) (k : s.grid.Has i y) :
    Together ε x y :=
  fun _ m => (s.compare_mark h m).trans (s.compare_mark k m).symm

variable {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X : V.Flag}

open scoped Classical in
theorem equal (on : X.On s.grid) (h : Together ε x y) : X.cut x = X.cut y :=
  le_antisymm
    (on.le fun t mt => (h t ((s.mem t).mp mt).1).mp)
    (on.le fun t mt => (h t ((s.mem t).mp mt).1).mpr)

open scoped Classical in
theorem box (on : X.On s.grid) : X.box A := by
  simpa only [s.lo,s.hi] using on.within

open scoped Classical in
theorem on (box : X.box A) (eq : ∀ x y, Together ε x y → X.cut x = X.cut y) :
    X.On s.grid where
  full h := box.low ((h _ s.grid.lo_mem).trans s.lo.le)
  empty h := box.high (s.hi.ge.trans_lt (h _ s.grid.hi_mem))
  le {x y} h := by
    rcases s.grid.cases x with l|u|⟨i,hx⟩
    · rw [box.low ((h _ s.grid.lo_mem l).trans s.lo.le)]
      exact le_top
    · rw [box.high (s.hi.ge.trans_lt u)]
      exact bot_le
    rw [eq _ _ (s.together hx (s.grid.has_right i))]
    exact X.antitone (h _ (s.grid.right_mem i) hx.2)

open scoped Classical in
theorem rebox {B} (t : Rail G B ε) (aligned : X.On s.grid)
    (box : X.box B) : X.On t.grid :=
  t.on box (fun _ _ h => s.equal aligned h)

end Rail

end OAI.NumberTheory.RankCircuits.SQ.Meter
