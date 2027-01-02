/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PickDirection

/-!
# Stability of harmonic families under linear perturbations
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian

variable {n : ℕ} {u v : Form} {a : V}

lemma nice_eval (p : Form) : Nice (eval3 p) := by
  unfold Nice read eval3
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C];fun_prop
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply hp.mul
    fin_cases i
    · exact (contDiff_fst : ContDiff ℝ 1 (fun w : Pt => w.1))
    · exact (contDiff_fst.comp contDiff_snd : ContDiff ℝ 1 (fun w : Pt => w.2.1))
    exact (contDiff_snd.comp contDiff_snd : ContDiff ℝ 1 (fun w : Pt => w.2.2))

lemma mixed_rep (h : Realizes n u a) (hv : Harmonic n v) (t : ℝ) :
    Realizes n (u + t • v) (a + t • eval3 v) := by
  refine ⟨line_harmonic h.1 hv t, ?_⟩
  intro x y z hz
  simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, MvPolynomial.eval_C, h.2 _ _ _ hz]
  rfl

lemma blended {b : V} (ha : Nice a) (hb : Nice b) :
    Smooth (fun e => a + e • b) := by
  have B : ContDiff ℝ 1 (fun w : Param => w.2) := contDiff_snd
  exact (ContDiff.comp ha B).add (contDiff_fst.mul (ContDiff.comp hb B))

lemma mix_nice {b : V} (ha : Nice a) (hb : Nice b) (t : ℝ) : Nice (a + t • b) :=
  ContDiff.add ha (contDiff_const.mul hb)

variable {ι : Type} [Finite ι] {d : ι → ℕ} {p q : ι → Form} {f : ι → V}

/-- Perturb each entry of the family `a` in the corresponding direction of `b`. -/
def blend {X : Type} [AddCommGroup X] [Module ℝ X] (a b : ι → X) (t : ℝ) :=
  fun i => a i + t • b i

theorem shift (G : Basic d p f) (Q : ∀ i, Harmonic (d i) (q i)) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), Basic d (blend p q e) (blend f (eval3 ∘ q) e) := by
  let v := eval3 ∘ q
  let F := blend f v
  have Sm (i) : Smooth (fun t => F t i) := blended (G.nice i) (nice_eval _)
  have z (i) : F 0 i = f i := by simp [F, blend]
  have C : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, Clean (F e i) := by
    refine eventually_all.mpr fun i => clean_near (Sm i) ?_
    rw [z];exact G.clean _
  have P : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i j, i ≠ j → Exact (minimum (d i) (d j)) (F e i) (F e j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have H := G.count i j h
    rw [←z, ←z j] at H
    exact (stability (Sm i) (Sm j) H).mono fun _ he _ => he
  filter_upwards [P, C.filter_mono nhdsWithin_le_nhds] with e h c
  exact ⟨fun i => mixed_rep (G.reps i) (Q i) e,
    fun i => mix_nice (G.nice i) (nice_eval (q i)) e, c, h⟩

end SplitRoots.Joint
end
