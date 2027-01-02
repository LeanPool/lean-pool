/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.RaiseDegree
public import LeanPool.Gichev.Extension.IntrinsicMode

/-!
# Lifting common ray data to the sphere
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

variable {E : ℂ}

/-- Realizability of index `D` with a prescribed pure mode and a second leading term. -/
def Occurs (n k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ f g : Form, Harmonic n f ∧ Harmonic n g ∧ onChart f 0 = 0 ∧ onChart g 0 = 0 ∧
    (∀ s t, eval (polarPoint s t) f = rad n k s * piece k C (phase t)) ∧
    Lead l g E ∧ (Conic.zeroSet f g).Finite ∧ Degree f g D

lemma norm_one (k : ℕ) (t : ℝ) : piece k 1 (phase t) = sn k t := by
  simpa using piece_real t 1 k

lemma lift (hk : k > 0) (kn : k ≤ n) (hl : l > 0) (ln : l ≤ n)
    (h : Band n M) (hi : Initial M l E) (high : ∃ t, M n t ≠ 0)
    (idx : Index k (series n M) D) : Occurs n k l 1 E D := by
  obtain ⟨f, hf, zf, u⟩ := one_form n k hk kn
  obtain ⟨g, hg, zg, v⟩ := exists_form h
  exact ⟨f, g, hf, hg, zf, zg, fun s t => by rw [u, norm_one],
    (initial_iff h v hl ln).mpr hi, finite_global (by omega) hk u v h high idx,
    (transport h u v).mpr idx⟩

lemma lower (hl : l > 0) (ln : l ≤ n) (z : Occurs n k l 1 E D) :
    ∃ M, Band n M ∧ Initial M l E ∧ Index k (series n M) D := by
  obtain ⟨f, g, _, hg, _, zg, hu, lt, _, deg⟩ := z
  have u : Single n k f := fun s t => by rw [hu, norm_one]
  obtain ⟨M, h, v⟩ := all_forms hg zg
  exact ⟨M, h, (initial_iff h v hl ln).mp lt, (transport h u v).mp deg⟩

theorem shared_one (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) (D : ℤ) :
    ∀ᶠ n in atTop, Occurs n k l 1 B D ↔ Planar k l B D := by
  rw [planar_spectrum hk hl hb]
  by_cases a : Allowed (k.gcd l) D
  · obtain ⟨p, q, u, hp, hq, h⟩ := realization hk hb a
    let V := moments l p q B u
    have j := triple_jets k B u hp hq
    have H : Band q V := by
      refine ⟨j.waves, j.low _ hl, ?_⟩
      intro i hi x
      simp [V, moments, show i ≠ l by omega, show i ≠ p by omega, hi.ne']
    have ini : Initial V l B :=
      ⟨j.low, fun t => (j.leading t).trans (piece_real _ _ _).symm⟩
    filter_upwards [eventually_gt_atTop q, eventually_ge_atTop k] with n qn kn
    exact iff_of_true (lift hk kn hl (by omega) (extend_band H qn)
      (extend_initial ini (by omega)) (top_active _ _) (extend_index hk H qn j h)) a
  filter_upwards [eventually_ge_atTop l] with n ln
  refine iff_of_false (fun z => ?_) a
  obtain ⟨M, h, t, i⟩ := lower hl ln z
  exact a (divisor_law hk hl hb (as_jets h t k) i)

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
