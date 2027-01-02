/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CleanNodal
public import LeanPool.Gichev.Extension.EqualTilt
public import LeanPool.Gichev.Extension.UnequalTilt

/-!
# Initial parameters for simultaneous harmonic perturbations
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

open ForgetDB.Harmonics.Signed

/-- The function on triples is continuously differentiable. -/
def Nice (f : V) := ContDiff ℝ 1 (read f)
/-- The function agrees on the sphere with a harmonic form of degree `n`. -/
def Realizes (n : ℕ) (p : Form) (f : V) :=
  Harmonic n p ∧ ∀ x y t, Unit3 x y t → MvPolynomial.eval ![x, y, t] p = f x y t

variable {ι : Type} [Finite ι] {d : ι → ℕ} {p : ι → Form} {f : ι → V}

/-- A family of regular nodal sets with harmonic representatives and minimal pairwise counts. -/
structure Basic (d : ι → ℕ) (p : ι → Form) (f : ι → V) : Prop where
  reps : ∀ i, Realizes (d i) (p i) (f i)
  nice : ∀ i, Nice (f i)
  clean : ∀ i, Clean (f i)
  count : ∀ i j, i ≠ j → Exact (minimum (d i) (d j)) (f i) (f j)

lemma eventual_pair (n m : ℕ) {c d : ℝ} (cd : c ≠ d) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), Exact (minimum n m) (F n e c) (F m e d) := by
  by_cases he : n = m
  · subst m;simpa only [minimum, ite_true] using same n cd
  exact different he cd

lemma nice_f (n : ℕ) (e c : ℝ) : Nice (F n e c) := by
  have s := smooth_deform n c
  have t : ContDiff ℝ 1 (fun w : Pt => (e, w)) := by fun_prop
  unfold Smooth at s
  have h := s.comp t
  exact h

lemma param_clean (n : ℕ) (c : ℝ) : ∀ᶠ e in 𝓝 (0 : ℝ), Clean (F n e c) := by
  apply clean_near (smooth_deform n c)
  have z : F n 0 c = Z n := by funext x y t; simp [F, deform, Z]
  rw [z];exact clean_z _

lemma parameters (d : ι → ℕ) (c : ι → ℝ) (hc : Function.Injective c) :
    ∃ e : ℝ, (∀ i, Clean (F (d i) e (c i))) ∧
      ∀ i j, i ≠ j → Exact (minimum (d i) (d j)) (F (d i) e (c i)) (F (d j) e (c j)) := by
  let P := fun e (i : ι) => F (d i) e (c i)
  have a : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, Clean (P e i) := by
    exact eventually_all.mpr fun i => param_clean _ _
  have b : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i j, i ≠ j → Exact (minimum (d i) (d j)) (P e i) (P e j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (eventual_pair (d i) (d j) (hc.ne h)).mono fun _ he _ => he
  exact ((a.filter_mono nhdsWithin_le_nhds).and b).exists

theorem starting (d : ι → ℕ) : ∃ p f, Basic d p f := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let c : ι → ℝ := fun i => ((Fintype.equivFin ι i).val : ℝ)
  have hc : Function.Injective c :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  obtain ⟨e, hc, he⟩ := parameters d c hc
  choose p hp using fun i => is_harmonic (d i) e (c i)
  exact ⟨p, fun i => F (d i) e (c i), fun i => hp i, fun _ => nice_f .., hc, he⟩

end SplitRoots.Joint
end
