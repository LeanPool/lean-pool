/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Whole
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.IPredTelescope
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Step

/-! # Integer sizes fitting a scale -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth

variable {G H : Scale}

/-- The conditions that `n` is nonnegative and `G.Mod n`, so the integer `n` fits the scale `G`. -/
structure FitsZ (G : Scale) (n : ℤˢ) : Prop where
  nn : 0 ≤ n
  mod : G.Mod n

namespace FitsZ
variable {m n : ℤˢ}

theorem zero : FitsZ G 0 := ⟨le_rfl, by push_cast; trop⟩

theorem add (a : FitsZ G m) (b : FitsZ G n) : FitsZ G (m+n) :=
  ⟨add_nonneg a.nn b.nn,by push_cast; trop only [a.mod,b.mod]⟩

theorem subsize (a : FitsZ G m) (h : 0 ≤ n) (k : n ≤ m) : FitsZ G n := by
  have : 0 ≤ (n:ℝˢ) := by exact_mod_cast h
  have : (n:ℝˢ) ≤ m := by exact_mod_cast k
  exact ⟨h,by trop [a.mod]⟩

theorem mono (a : FitsZ G m) (gh : G ≤ H) : FitsZ H m := ⟨a.nn,a.mod.mono gh⟩

theorem seg (a : FitsZ G m) : G.Small (ZSeg 0 m) :=
  ZSeg.small _ _ (by push_cast; trop) a.mod
theorem ne (a : FitsZ G m) : Nonempty (ZSeg 0 m) := ⟨ZSeg.mk 0 le_rfl a.nn⟩

end FitsZ

theorem descendNat (gh : G ≤ H) {n : ℕˢ} (mn : G.Mod n)
    (f : ℕˢ → H.R) (h : ∀ i < n, f (i + 1) ≤ₐ[H.res G.v] f i)
    (lf : Legal f := by legal) :
    f n ≤ₐ[H.res G.v] f 0 := by
  have s := Scale.small_hFin mn
  have := s.mono gh
  have e := Scale.sum_nonpos_thru gh
    (fun i : HFin n => f (hval i + 1) - f (hval i)) (by legal) (by
      intro i; rtrop only [gh,h (hval i) (by standardize; exact i.isLt)])
  rw [lf.sum_step] at e
  rtrop only [e,gh]

theorem descendZ (gh : G ≤ H) {n : ℤˢ} (mn : FitsZ G n)
    (f : ℤˢ → H.R) (h : ∀ i, 0 ≤ i → i < n → f (i + 1) ≤ₐ[H.res G.v] f i)
    (lf : Legal f := by legal) :
    f n ≤ₐ[H.res G.v] f 0 := by
  have p := mn.nn
  obtain ⟨j,rfl⟩ : ∃ j : ℕˢ, n = j := by
    standardize with p; exact ⟨n.toNat,by omega⟩
  have e := descendNat gh (show G.Mod j by simpa using mn.mod)
    (fun i => f i) (by
      intro i hi; push_cast; exact h _ (by standardize; omega) (by exact_mod_cast hi))
  simpa using e

end OAI.NumberTheory.RankCircuits.XTR
