/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PencilBasis
public import LeanPool.Gichev.Extension.CircleTheorem

/-!
# Classification of cones for independent harmonic quintics
-/

@[expose] public section

noncomputable section
namespace Conic.Five
open Niven (Q)
open MvPolynomial
variable {a b c : ℝ} {w f g : Form}

theorem divide {p : Form} (hw : w.IsHomogeneous 2) (wn : w ≠ 0) (hp : p.IsHomogeneous 5)
    (pn : p ≠ 0) (h : w ∣ p) : ∃ q : Form, q.IsHomogeneous 3 ∧ p = w * q := by
  obtain ⟨_, q, hq, _, he⟩ := top_factor hp pn h
  rw [hw.totalDegree wn, homogeneousComponent_eq_self hw] at he
  rw [hw.totalDegree wn] at hq
  exact ⟨_, hq, he⟩

/-- The two ratios to the third coefficient are the two branches for `s`, in either order. -/
def Ratio (a b c s : ℝ) :=
  (a / c = A₀ s ∧ b / c = B₀ s) ∨ (a / c = B₀ s ∧ b / c = A₀ s)

theorem possibilities (s : Simple a b c) (h : Two a b c) :
    ∃ r, (r = plus ∨ r = minus) ∧ (Ratio a b c r ∨ Ratio a c b r ∨ Ratio b c a r) := by
  rcases h with ⟨h₁, h₂⟩|⟨h₁, h₂⟩|⟨h₁, h₂⟩
  · obtain ⟨r, hr, l⟩ := (normalized s h₁ h₂).list
    exact ⟨r, hr, Or.inl l⟩
  · have s' : Simple a c b := ⟨s.na, s.nc, s.nb, s.ac, s.ab, s.bc.symm⟩
    obtain ⟨r, hr, l⟩ := (normalized s' ((swap _ _ _).trans h₁) h₂).list
    exact ⟨r, hr, Or.inr (Or.inl l)⟩
  · have s' : Simple b c a := ⟨s.nb, s.nc, s.na, s.bc, s.ab.symm, s.ac.symm⟩
    obtain ⟨r, hr, l⟩ := (normalized s' ((swap _ _ _).trans h₁) ((swap _ _ _).trans h₂)).list
    exact ⟨r, hr, Or.inr (Or.inr l)⟩

/-- The three division choices represent permutations of principal axes. -/
theorem necessary (hw : w.IsHomogeneous 2) (wn : w ≠ 0)
    (hf : f.IsHomogeneous 5) (hg : g.IsHomogeneous 5) (lf : lap f = 0) (lg : lap g = 0)
    (h : LinearIndependent ℝ ![f, g]) (dw : w ∣ f) (dw' : w ∣ g) :
    ∃ (e : Frame) (a b c : ℝ), Orthonormal ℝ e ∧ rotate e w = Q a b c ∧
      (Simple a b c → ∃ r, (r = plus ∨ r = minus) ∧
        (Ratio a b c r ∨ Ratio a c b r ∨ Ratio b c a r)) := by
  obtain ⟨p, hp, rfl⟩ := divide hw wn hf (h.ne_zero (0 : Fin 2)) dw
  obtain ⟨q, hq, rfl⟩ := divide hw wn hg (h.ne_zero (1 : Fin 2)) dw'
  obtain ⟨e, a, b, c, ho, eq⟩ := diagonalize hw
  refine ⟨e, a, b, c, ho, eq, fun s => possibilities s ?_⟩
  have hh := rotate_lap ho lf
  have hh' := rotate_lap ho lg
  rw [eq] at hh hh'
  exact two_required s (rotate_hom e hp) (rotate_hom e hq) hh hh'
    (rotate_indep ho (independent_cancel h))

theorem basis (r : ℝ) (hr : r = plus ∨ r = minus) :
    let a := A₀ r
    let b := B₀ r
    Simple a b 1 ∧ 0 < a ∧ b < 0 ∧
    LinearIndependent ℝ ![U a b, V a b] ∧ lap (U a b) = 0 ∧ lap (V a b) = 0 ∧
    (U a b).IsHomogeneous 5 ∧ (V a b).IsHomogeneous 5 ∧ Q a b 1 ∣ U a b ∧ Q a b 1 ∣ V a b ∧
    (∀ p : Form, p.IsHomogeneous 5 → lap p = 0 → Q a b 1 ∣ p →
      ∃ s t : ℝ, p = s • U a b + t • V a b) := by
  obtain ⟨h, ha, hb⟩ := ordered hr
  obtain ⟨hi, h₁, h₂, d₁, d₂, q₁, q₂⟩ := basis_pair h
  refine ⟨h.simple, ha, hb, hi, h₁, h₂, d₁, d₂, q₁, q₂, ?_⟩
  intro p hp lp dp
  by_cases pn : p = 0
  · exact ⟨0, 0, by simp [pn]⟩
  have qn : Q (A₀ r) (B₀ r) 1 ≠ 0 := by
    intro he
    have hh := congrArg (eval ![0, 0, 1]) he
    simp [Q] at hh
  obtain ⟨q, hq, rfl⟩ := divide (Niven.Q_homogeneous _ _ _) qn hp pn dp
  exact span h hq lp

end Conic.Five
end
