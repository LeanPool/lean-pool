/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Sections

/-!
# Common zeros of independent harmonics through degree three
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
variable {n : ℕ} {u v w f g : Form}

/-- A finite collection of plane sections, plus a finite set. Every plane
    used here has a nonzero normal. -/
def Circular (S : Set Vec) := ∃ T B : Set Vec, Sections T ∧ B.Finite ∧ S = T ∪ B

theorem independent_cancel (h : LinearIndependent ℝ ![w * u, w * v]) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b he
  apply h a b
  simp only [smul_eq_C_mul] at he ⊢
  linear_combination w * he

theorem no_constant_pair (hu : u.IsHomogeneous 0) (hv : v.IsHomogeneous 0)
    (h : LinearIndependent ℝ ![u, v]) : False := by
  obtain ⟨a, rfl⟩ := degree_zero_is_constant hu
  obtain ⟨b, rfl⟩ := degree_zero_is_constant hv
  rw [LinearIndependent.pair_iff] at h
  have hb := (h b (-a) (by simp only [smul_eq_C_mul, map_neg]; ring)).1
  exact one_ne_zero (h 0 1 (by simp [hb])).2

theorem reduce_low (hn : n ≤ 4) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hf' : lap f = 0) (hg' : lap g = 0) (h : LinearIndependent ℝ ![f, g]) :
    Circular (zeroSet f g) ∨ (n = 4 ∧ ∃ w u v : Form, w.IsHomogeneous 2 ∧
      u.IsHomogeneous 2 ∧ v.IsHomogeneous 2 ∧ w ≠ 0 ∧ LinearIndependent ℝ ![u, v] ∧
      f = w * u ∧ g = w * v ∧ (zeroSet u v).Finite ∧ zeroSet f g = surface w ∪ zeroSet u v) := by
  have fn : f ≠ 0 := h.ne_zero (0 : Fin 2)
  have gn : g ≠ 0 := h.ne_zero (1 : Fin 2)
  obtain ⟨l, r, w, u, v, eq, hw, hu, hv, ef, eg, fin, split⟩ := split_intersection hf hg fn gn
  subst f g
  have wn := left_ne_zero_of_mul fn
  have hi := independent_cancel h
  have hr : r ≠ 0 := by intro he; subst r; exact no_constant_pair hu hv hi
  by_cases hl : l ≤ 1
  · exact Or.inl ⟨_, _, section_small hw hl wn, fin, split⟩
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨a, rfl⟩ := linear hu
    obtain ⟨b, rfl⟩ := linear hv
    exact Or.inl ⟨_, _, zonal hw (by omega) (by omega) wn hi hf' hg', fin, split⟩
  have hl' : l = 2 := by omega
  have hr' : r = 2 := by omega
  subst l r
  exact Or.inr ⟨by omega, w, u, v, hw, hu, hv, wn, hi, rfl, rfl, fin, split⟩

theorem low_three (hn : n ≤ 3) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hf' : lap f = 0) (hg' : lap g = 0) (h : LinearIndependent ℝ ![f, g]) :
    Circular (zeroSet f g) := by
  rcases reduce_low (by omega) hf hg hf' hg' h with hx|⟨he, _⟩
  · exact hx
  · omega

end Conic
end
