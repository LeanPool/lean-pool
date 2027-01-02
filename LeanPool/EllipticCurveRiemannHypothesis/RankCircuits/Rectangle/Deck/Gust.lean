/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Deck.Wind
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Local.Move
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Winds given by powers of the two uniformiser units -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A}
/-- The wind whose value at each chip `c` is the unit `c.P.uu` raised to the power `d c`. -/
def gust (d : A.Chip → ℕ) : A.Wind := fun c => c.P.uu ^ d c
/-- The wind whose value at each chip `c` is the unit `c.P.pp` raised to the integer power `e`. -/
def ballast (e : ℤ) : A.Wind := fun c => c.P.pp ^ e

lemma gust_pen {I : Type} (d : A.Chip → ℕ) :
    (gust d).pen = (time d : A.Rod I I) := by
  funext c; apply LinearMap.ext; intro x
  change (↑(c.P.uu ^ d c) : c.P.F) • x = _
  rw [uu_pow]; exact algebraMap_smul _ _ x

end Atlas
end

namespace Params
variable (z : Params) {p : HPrime}

/-- The internal wind given at each cell by the power `uu ^ d c` for the pulse `d`. -/
@[internal] def gust (d : z.Pulse p) : z.Wind p := ★(Atlas.gust d)

/-- The internal wind given at each cell by the power `pp ^ e`. -/
@[internal] def ballast (e : ℤˢ) : z.Wind p := ★(Atlas.ballast e)

/-- The pointwise sum of two pulses. -/
@[internal] def dplus (d e : z.Pulse p) : z.Pulse p := ★(d+e)
@[simp] lemma dplus_apply (d e : z.Pulse p) (c) : z.dplus d e c = d c + e c := by
  standardize; rfl
lemma gust_dplus (d e : z.Pulse p) : z.gust (z.dplus d e) = z.gust d * z.gust e := by
  standardize; funext; exact pow_add ..

lemma gust_pen (d : z.Pulse p) : (z.gust d).pen = z.time d := by
  standardize; exact Atlas.gust_pen d

lemma gust_le (d : z.Pulse p) (L : z.soil p) : z.gust d ◃ L ≤ L := by
  rw [Wind.blow,gust_pen]; exact (z.time_sends d L).send

lemma gust_anti {d e : z.Pulse p} (l : ∀ c, d c ≤ e c) (L : z.soil p) :
    z.gust e ◃ L ≤ z.gust d ◃ L := by
  obtain ⟨w,rfl⟩ : ∃ w, e = z.dplus d w := by
    standardize with l; exact ⟨e-d, funext fun c => (Nat.add_sub_cancel' (l c)).symm⟩
  rw [gust_dplus,Wind.mul,Wind.le_iff]; exact z.gust_le ..

lemma ballast_zero : z.ballast (p := p) 0 = 1 := by
  standardize; funext; exact zpow_zero _

lemma ballast_add (a b) : z.ballast (p := p) (a+b) = z.ballast a * z.ballast b := by
  standardize; funext; exact zpow_add ..

lemma ballast_neg (a) : z.ballast (p := p) (-a) = (z.ballast a)⁻¹ := by
  standardize; funext; exact zpow_neg ..

lemma ballast_le_nat (a : ℕˢ) (L : z.soil p) : z.ballast a ◃ L ≤ L := by
  rw [Wind.blow,Rod.send_iff]
  standardize
  intro c x h
  change (↑(c.P.pp ^ (a : ℤ)) : c.P.F) • x ∈ L c
  rw [zpow_natCast,pp_pow]
  exact algebraMap_smul c.P.F (c.P.pi ^ a) x ▸ (L c).smul_mem _ h

lemma ballast_anti {a b} (l : a ≤ b) (L : z.soil p) :
    z.ballast b ◃ L ≤ z.ballast a ◃ L := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕˢ, b = a + n := by standardize with l; exact ⟨(b-a).toNat,by omega⟩
  rw [ballast_add,Wind.mul,Wind.le_iff]; exact z.ballast_le_nat ..

/-- Wind of musical beat index. -/
@[internal] abbrev stroke (r : ℕˢ) : z.Wind p := z.gust (z.rhythm r)

lemma stroke_add (r s) : z.stroke (p := p) (r+s) = z.stroke r * z.stroke s := by
  rw [← z.gust_dplus]; unfold stroke
  congr 1
  standardize; funext; exact add_mul ..

lemma stroke_anti {r s} (l : r ≤ s) (L : z.soil p) :
    z.stroke s ◃ L ≤ z.stroke r ◃ L :=
  z.gust_anti (by standardize with l; exact fun _ => Nat.mul_le_mul_right _ l) _

end Params
end OAI.NumberTheory.RankCircuits.Square
