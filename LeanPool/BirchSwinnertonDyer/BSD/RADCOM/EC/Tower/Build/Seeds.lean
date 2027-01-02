/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.BridgeAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.StrictN

/-!
# Seeds for the tower law proofs

The `Seeds` condition extends a `CoreBridge` by some further properties.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space Filter

/-- The level `D` is positive and `D ^ 2 • W` is a standard width. -/
abbrev Valid (D : ℕ) (W : HMat ℕ) : Prop :=
  0 < D ∧ (D ^ 2 • W).Standard True color

/-- Extra properties of a `CoreBridge` (valid levels, eventual membership in `H`, points, pullback
laws) used to prove the tower laws. -/
class Seeds (T : Tower) [T.CoreBridge] : Prop where
  valid {D W s} : s ∈ T.level D W → s ≠ 0 → Valid D W
  mem {W s} : s ∈ T.H W ↔ ∀ᶠ D in divFilter, s ∈ T.level D W
  pts_ext {s t : T.A} : (∀ p ∈ T.pts, p s = p t) → s = t
  pull_pts {P : QMat ℕ ℕ} {p} : P.Allowed → p ∈ T.pts → p.comp (T.pull P) ∈ T.pts
  pull_pull {P Q : QMat ℕ ℕ} (hQ : Q.Allowed) (hP : P.Allowed) (s) :
    T.pull Q (T.pull P s) = T.pull (P * Q) s
  sx (i) : T.sx i = T.ofLevel 1 ((2:ℕ) • HMat.diagId {i})
    ((T.E.axis KB color i).comap ((T.curve i).sx KB))
  sy (i) : T.sy i = T.ofLevel 1 ((3:ℕ) • HMat.diagId {i})
    ((T.E.axis KB color i).comap ((T.curve i).sy KB))
  sz (i) : T.sz i = T.ofLevel 1 (HMat.diagId {i})
    ((T.E.axis KB color i).comap ((T.curve i).sz KB))

variable {D n : ℕ} {W : HMat ℕ}

lemma scale (D n : ℕ) (W : HMat ℕ) :
    (D*n)^2 • W = n^2 • D^2 • W := by
  rw [mul_comm, mul_pow, mul_smul]

lemma Valid.up (h : Valid D W) (hn : 0 < n) : Valid (D*n) W :=
  ⟨Nat.mul_pos h.1 hn, by rw [scale]; exact h.2.nsmul _⟩

lemma Valid.allowed (h : Valid D W) : W.Allowed :=
  h.2.coeff (pow_pos h.1 _)

lemma eventually_valid (h : W.Allowed) : ∀ᶠ D in divFilter, Valid D W :=
  (divFilter.eventually_pos.and h.eventually_doubled_sq).mono fun _ hd => ⟨hd.1, hd.2.standard⟩

end Construction

open CategoryTheory AG AG.Space

variable {T : Tower} {L M : Line T.X}

lemma Strict.zero : T.Strict 0 := ⟨_, .zero⟩

lemma Strict.add (h : T.Strict L) (k : T.Strict M) : T.Strict (L + M) :=
  h.elim fun _ h => k.elim fun _ k => ⟨_, h.add k⟩

lemma Strict.ready (h : T.Strict L) (k : T.Strict M) (e : L.pic = M.pic) :
    (M-L).Ready 0 :=
  h.elim fun _ h => k.elim fun _ k =>
    Line.ready_sub.mpr ⟨h.rigidified.trans k.rigidified.symm, e⟩

lemma Strict.pull {B : QMat ℕ ℕ} (h : T.Strict L)
    (hB : B.Integral True color color) :
    T.Strict (L.pull (T.E.lin kbI color color B)) :=
  h.elim fun _ h => ⟨_, h.pull hB⟩

lemma Strict.pull_nsmul (h : T.Strict L) (n : ℕ) :
    T.Strict (L.pull (n • 𝟙 T.X)) :=
  h.elim fun _ h => ⟨_, h.pull_nsmul n⟩

end OAI.NumberTheory.BSD.RADCOM.Tower
