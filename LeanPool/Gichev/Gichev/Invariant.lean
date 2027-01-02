/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Orientation

/-!
# Independence of the index sum from the choice of axes
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval

theorem scalar_sign {a : ℝ} (ha : a ≠ 0) (w : ℝ) (d : ℤ) :
    |sgn a * d| = |d| ∧
    (a * w * (↑(sgn a * d) : ℝ) ≤ 0 ↔ w * (d : ℝ) ≤ 0) := by
  have pos (x : ℝ) (hx : 0 < x) (y : ℝ) : x * y ≤ 0 ↔ y ≤ 0 := by
    simpa using (show x * y ≤ x * 0 ↔ y ≤ 0 from mul_le_mul_iff_right₀ hx)
  rcases ha.lt_or_gt with h|h
  · simp only [sgn, h, not_lt.mpr h.le, ite_false, ite_true, neg_one_mul, abs_neg,
      Int.cast_neg, true_and]
    rw [show a * w * -(d : ℝ) = -a * (w * d) by ring, pos _ (neg_pos.mpr h)]
  · simp only [sgn, h, ite_true, one_mul, true_and, mul_assoc, pos _ h]

variable {P : Type} {n : ℕ} {f g : Form} (D : Chart P n f g) (T : P → Axes)

/-- Local degree corrected by the orientation of the chosen axes. -/
def index (i : P) := sgn (T i).det * D.degree i

/-- Image of a circle centered at the origin under the pair in the chosen local slice. -/
def localLoop (i : P) (r : ℝ) (t : I) := (T i).target (D.center i) f g (around 0 r t)

theorem index_winds (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (i : P) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (localLoop D T i r) (index D T i) :=
  orientation D i (T i) hf hg

variable (R : ∀ i, LocalRows (T i) n f g (D.center i))

theorem invariant_at (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) (i : P) :
    |index D T i| = |D.degree i| ∧
    ((R i).moment * (index D T i : ℝ) ≤ 0 ↔ D.moment i * (D.degree i : ℝ) ≤ 0) := by
  rw [(R i).scale hn hf hg (D.rows i)]
  exact scalar_sign (T i).regular (D.moment i) (D.degree i)

variable [Fintype P]
theorem invariant_sum (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) :
    count (fun i => (R i).moment) (index D T) = count D.moment D.degree ∧
    ∑ i, |index D T i| = ∑ i, |D.degree i| := by
  have he := invariant_at D T R hn hf hg
  have ha (i) := (he i).1
  have hb (i) := (he i).2
  simp only [count, ha, hb, and_self]

/-- Every center may have its own axes, slice and homogeneous rows.
The winding assertion relates the integers to those actual coordinate loops. -/
theorem arbitrary_axes (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) :
    let k (i) := orderAt (D.center i) f
    let l (i) := orderAt (D.center i) g
    let d := index D T
    let ω := fun i => (R i).moment
    (∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (localLoop D T i r) (d i)) ∧
    (n : ℤ) ≤ count ω d ∧
    count ω d ≤ ∑ i, |d i| ∧
    (∑ i, |d i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
    (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
    2 * n ≤ ∑ᶠ z : SphereZero f g, branches f z.val * branches g z.val := by
  intro k l d ω
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ (D.liftEquiv hf.1 hg.1 hi)
  obtain ⟨h₁, h₂⟩ := invariant_sum D T R hn hf hg
  obtain ⟨hlo, ha, hb, hc, _⟩ := signed_bound hn hf hg hi D
  refine ⟨index_winds D T hf.1 hg.1, ?_, ?_, ?_, hc, gichev hn hf hg⟩
  · exact hlo.trans h₁.symm.le
  · exact h₁.le.trans (ha.trans h₂.symm.le)
  · exact h₂.le.trans hb

end ForgetDB.Harmonics.Signed.Gichev
