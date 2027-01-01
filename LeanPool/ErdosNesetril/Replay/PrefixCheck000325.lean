/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Keep the PrefixCheck000325 replay names for the shared PrefixCheck implementation. -/

@[expose] public section
namespace EN.Certificate.PrefixCheck000325

@[inherit_doc EN.Certificate.PrefixCheckMain.Covers]
abbrev Covers := @EN.Certificate.PrefixCheckMain.Covers

theorem add {xs ys : ReplayTerms} {a b : ℕ}
    (h : xs.length = a) (i : ys.length = b) : (xs ++ ys).length = a + b :=
  EN.Certificate.PrefixCheckMain.add h i

theorem start {ys : ReplayTerms} (k n : ℕ) {b : ℕ}
    (i : ys.length = b) (bound : k + n ≤ b) :
    Covers ys k n ((ys.drop k).take n) :=
  EN.Certificate.PrefixCheckMain.start k n i bound

theorem one {xs ys : ReplayTerms} (k n : ℕ) {a b : ℕ}
    (h : xs.length = a) (i : ys.length = b) (bound : k + n ≤ b) :
    Covers (xs ++ ys) (a + k) n ((ys.drop k).take n) :=
  EN.Certificate.PrefixCheckMain.one k n h i bound

theorem two {xs ys zs : ReplayTerms} (k n : ℕ) {a b c : ℕ}
    (h : xs.length = a) (i : ys.length = b) (j : zs.length = c) (bound : k + n ≤ b + c) :
    Covers ((xs ++ ys) ++ zs) (a + k) n (((ys ++ zs).drop k).take n) :=
  EN.Certificate.PrefixCheckMain.two k n h i j bound

theorem more {xs out : ReplayTerms} {k n : ℕ}
    (h : Covers xs k n out) (ys : ReplayTerms) : Covers (xs ++ ys) k n out :=
  EN.Certificate.PrefixCheckMain.more h ys

theorem finish {xs out : ReplayTerms} {k n : ℕ} (h : Covers xs k n out) :
    (xs.drop k).take n = out :=
  EN.Certificate.PrefixCheckMain.finish h

end EN.Certificate.PrefixCheck000325
