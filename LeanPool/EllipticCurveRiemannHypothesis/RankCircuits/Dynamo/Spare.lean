/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Bay
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Hearth.Recycle

/-! # Spare rows and samples -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp Crystal.Deck

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- The type of kinds: a level paired with a boolean. -/
abbrev Kind := Level ×ᵢ fixed Bool

/-- The kind of a row: its level and bit. -/
@[internal] def kind (r : Row) : Kind := ipair (rowLevel r) (rowBit r)

/- Find a fresh copy at the given type. -/
open Classical in
/-- A copy index of the given kind not used by any row in `h`, or a default when none exists. -/
@[internal] def spareCopy (h : Hist) (k : Kind) : Copy :=
  ★[c:=rowCopy Tag.baseRow,rows:=h.rows](
    if e : ∃ x, ¬ rows (k.1,k.2,x) then e.choose else c)

/-- The row of the kind `k` with the copy `spareCopy h k`. -/
@[internal] def spare (h : Hist) (k : Kind) :=
  row (ifst k) (isnd k) (spareCopy h k)

@[simp] theorem kind_spare (h k) : kind (spare h k) = k := by standardize; rfl

theorem Hist.OK.spare {h : Hist} (o : h.OK) (k) : h.Fresh (spare h k) := by
  have e := o.fresh (ifst k) (isnd k)
  standardize with e
  rw [dite_eq_left e]
  exact e.choose_spec

/-- The sample duet of a bay: its level with the spare copies of the root for bit `true` and bit
`false`. -/
@[internal] def Bay.sample (a : Bay) : Duet :=
  duet a.level (spareCopy a.root (ipair a.level (std true)))
    (spareCopy a.root (ipair a.level (std false)))

@[simp] theorem Bay.sample_level (a : Bay) : ifst a.sample = a.level := by standardize; rfl
theorem Bay.sample_free {a : Bay} (o : a.root.OK) : a.root.Free a.sample := by
  simp only [Hist.Free, sample, duetRow_h, duetRow_v]
  exact ⟨by simpa [spare] using o.spare (ipair a.level (std true)),
    by simpa [spare] using o.spare (ipair a.level (std false))⟩

private theorem flip {h : Hist} {r s} (k : kind r = kind s)
    (x : h.Fresh r) (y : h.Fresh s) :
    ∃ g, Keeps g ∧ (∀ t, t ∈ h.permit.rows → g t = t) ∧ g r = s ∧
      (∀ t, rowBit t ≠ rowBit r → g t = t) := by
  standardize with k x y
  classical
  obtain ⟨l,b⟩ := Prod.mk.inj k
  refine ⟨Equiv.swap r s,
    ⟨fun _ _ h => (Equiv.swap r s).injective h,?_,?_⟩,?_,by simp,?_⟩
  · intro t
    rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
  · intro t
    rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
  · intro t j
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  intro t n
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact n rfl) (by rintro rfl; exact n b.symm)

theorem permute_row {h : Hist} {r s} (k : kind r = kind s)
    (x : h.Fresh r) (y : h.Fresh s) :
    ∃ g, Keeps g ∧ (∀ t, t ∈ h.permit.rows → g t = t) ∧ g r = s := by
  obtain ⟨_,a,b,c,_⟩ := flip k x y
  exact ⟨_,a,b,c⟩

theorem permute_duet {h : Hist} {d e : Duet} (l : ifst d = ifst e)
    (x : h.Free d) (y : h.Free e) :
    ∃ g, Keeps g ∧ (∀ t, t ∈ h.permit.rows → g t = t) ∧
      ∀ c, (both d c).rename g = both e c := by
  obtain ⟨p,a,b,c,t⟩ := flip (by simp [kind,l]) x.1 y.1
  obtain ⟨q,A,B,C,T⟩ := flip (by simp [kind,l]) x.2 y.2
  let g : Row ⟶ᵢ Row := ★(fun t => q (p t))
  have s r : g r = q (p r) := by unfold g; standardize; rfl
  refine ⟨g,⟨fun u v h => a.inj (A.inj (by simpa only [s] using h)),?_,?_⟩,?_,?_⟩
  · simp [s,A.level,a.level]
  · simp [s,A.bit,a.bit]
  · intro r u; rw [s,b r u,B r u]
  intro
  rw [both,Fuel.rename_pair,s,s,c,T _ (by simp),t _ (by simp),C]
  rfl

end OAI.NumberTheory.RankCircuits.Dynamo
