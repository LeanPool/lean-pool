/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdF
public import LeanPool.MandelbrotLocalConnectivity.RdI

/-! # Uniform constants (package B11), IV: `PieceQc`

`pieceQc : PBw.PieceQc`: if there is a map in the class, there is one with a constant that depends
on `k, r, R, C` only.

Suppose not. A sequence of pairs has collars that are close to those of one of them (`close`), and
the maps `gl` between the pieces have the constant 4. Their lifts take the points `u i`, `v i` to
a bounded part of a fibre (`lift_bound`), which is finite; so many pairs have the same values. The
map of one of these pairs gives maps for all of them, with one constant.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.PBw MLC.Cusp MLC.ArmLoop MLC.Gehr

variable {k : ℕ} {r R : ℝ} {O O' : Set ℂ} {φ ψ : Fin (k + 1) → ℂ → ℂ} {ρ : ℝ}

lemma mqc_le {N : Set ℂ} {f : ℂ → ℂ} {H H' : ℝ} (h : MQc N f H) (hH : H ≤ H') :
    MQc N f H' :=
  ⟨h.isOpen, h.cont, h.inj, fun z hz =>
    (h.met z hz).mono fun _ hs a b ha hb => (hs a b ha hb).trans (by gcongr)⟩

/-- a sequence in a bounded part of a fibre is constant along an ultrafilter -/
lemma const_val {X : Set ℂ} {p : ℂ → ℂ} (hp : Univ X p) {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ}
    {x : ℂ} {C : ℝ} (h : ∀ᶠ j in 𝒰, ‖a j‖ < 1 ∧ dd 0 (a j) ≤ C ∧ p (a j) = x) :
    ∃ b, ∀ᶠ j in 𝒰, a j = b := by
  set e := Real.exp C with he
  have e0 : 0 < e := Real.exp_pos C
  have hs : (e - 1) / (e + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨b, h1, h2⟩ :=
    Ident.exists_lim (𝒰 := 𝒰) (u := a) (B := (e - 1) / (e + 1))
      (h.mono fun j hj => by
        have h3 := Real.exp_le_exp.2 hj.2.1
        have h4 : 0 < 1 - ‖a j‖ := by linarith [hj.1]
        rw [exp_dd (by simp) hj.1, pd_zero, div_le_iff₀ h4] at h3
        rw [le_div_iff₀ (by linarith)]; nlinarith)
  have hb : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (h2.trans_lt hs)
  obtain ⟨V, V1, V2, V3⟩ := (cv_univ hp).inj_near hb
  have h5 : p b = x :=
    tendsto_nhds_unique
      (((hp.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hb)).tendsto).comp h1)
      (tendsto_const_nhds.congr' (h.mono fun j hj => hj.2.2.symm))
  refine ⟨b, ?_⟩
  filter_upwards [h, h1 (V1.mem_nhds V2)] with j j1 j2 using V3 j2 V2 (by rw [j1.2.2, h5])

lemma gl_image {D : ℂ ≃ₜ ℂ} (h : Pie r R O φ) (h' : Pie r R O' ψ) (hρ : 1 < ρ) (hρr : ρ < r)
    (hD : Hm ρ φ ψ D) : gl r φ ψ D '' O = O' :=
  by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact gl_maps h h' hρ hρr hD hz
  · intro hy
    refine ⟨_, gl_maps h' h hρ hρr hD.symm hy, ?_⟩
    have := gl_gl h' h hρ hρr hD.symm hy
    rwa [Homeomorph.symm_symm] at this

/-- the lifts of the map between two pieces and of its inverse -/
lemma lifts {p p' : ℂ → ℂ} {D : ℂ ≃ₜ ℂ} (h : Pie r R O φ) (h' : Pie r R O' ψ) (hρ : 1 < ρ)
    (hρr : ρ < r) (hD : Hm ρ φ ψ D) (hp : Univ O p) (hp' : Univ O' p') (h0 : p 0 = φ 0 1)
    (h0' : p' 0 = ψ 0 1) :
    ∃ T S : ℂ → ℂ,
      Lft (ball 0 1) (ball 0 1) p p' (gl r φ ψ D) T ∧
        T 0 = 0 ∧
          Lft (ball 0 1) (ball 0 1) p' p (gl r ψ φ D.symm) S ∧
            S 0 = 0 ∧ ∀ u ∈ ball (0 : ℂ) 1, S (T u) = u :=
  by
  have f := rad_facts hρ hρr
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have n1 : 1 / r < ‖(1 : ℂ)‖ := by rw [norm_one]; linarith
  have n2 : ‖(1 : ℂ)‖ ≤ ρ := by rw [norm_one]; exact hρ.le
  obtain ⟨T, t1, t2⟩ :=
    exists_lft (cv_univ hp) (cv_univ hp') h'.opn.1 (gl_mqc h h' hρ hρr hD).cont
      (fun z hz => gl_maps h h' hρ hρr hD hz) z0 z0
      (by rw [h0, h0', gl_col h hρ hρr hD n1 n2])
  obtain ⟨S, s1, s2⟩ :=
    exists_lft (cv_univ hp') (cv_univ hp) h.opn.1 (gl_mqc h' h hρ hρr hD.symm).cont
      (fun z hz => gl_maps h' h hρ hρr hD.symm hz) z0 z0
      (by rw [h0, h0', gl_col h' hρ hρr hD.symm n1 n2])
  exact
    ⟨T, S, t1, t2, s1, s2,
      (cv_univ hp).uniq (convex_ball (0 : ℂ) 1).isPreconnected (t1.comp s1).cont
        continuousOn_id (fun u hu => (t1.comp s1).maps hu)
        (fun u hu => by rw [(t1.comp s1).eq u hu, gl_gl h h' hρ hρr hD (hp.maps hu)]) z0
        (by simp only [t2, s2])⟩

/-! ## Instances: the structures of this package and the hypotheses of `pieceQc` can be satisfied -/

end MLC.Rd
