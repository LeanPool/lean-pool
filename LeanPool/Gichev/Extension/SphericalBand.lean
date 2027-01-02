/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.RadialJet

/-!
# Spherical harmonics from finite angular expansions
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

/-- The polar values of the form agree with the finite angular expansion. -/
def Models (n : ℕ) (f : Form) (M : Data) :=
  ∀ s t, eval (polarPoint s t) f = series n M s t

/-- The coefficient list realizes the prescribed modes after radial normalization. -/
def CoeffRep (A : Fin n → Coeff) (M : Data) :=
  ∀ (j : Fin n) t, M (j.val + 1) t = (q j).eval 1 * mode (A j) (j.val + 1) t

lemma coeff_rep (h : Band n M) : ∃ A : Fin n → Coeff, CoeffRep A M := by
  choose b a _ e using h.waves
  let A (i : Fin n) : Coeff := ⟨b (i.val + 1) * cos (a (i.val + 1)) / (q i).eval 1,
    b (i.val + 1) * sin (a (i.val + 1)) / (q i).eval 1⟩
  refine ⟨A, fun i t => ?_⟩
  have hn : (q i).eval 1 ≠ 0 := base_endpoint _ _
  rw [e, rot, cos_sub]
  simp only [A, mode];field_simp

lemma radial_sum {A : Fin n → Coeff} (c : CoeffRep A M) (s t : ℝ) :
    series n M s t = wave A 1 (radialPart 1 (sin s) (cos s)) t := by
  unfold series wave
  refine sum_congr rfl fun j _ => ?_
  have hn : (q j).eval 1 ≠ 0 := base_endpoint _ _
  rw [c, rad, factor, radialPart]
  unfold q at *
  field_simp

lemma exists_form (h : Band n M) :
    ∃ f : Form, Harmonic n f ∧ onChart f 0 = 0 ∧ Models n f M := by
  obtain ⟨A, c⟩ := coeff_rep h
  obtain ⟨f, hf, he⟩ := realize (n := n) ⟨0, A⟩
  have hu : Represents n f A := by
    intro z hz t; simp [he z hz t, Angular.Expansion.value]
  refine ⟨f, hf, ?_, fun s t => ?_⟩
  · rw [onChart, ← point_pole 0, hu _ (by constructor <;> norm_num), Angular.harmonic_pole]
  rw [polar_eval hu, radial_sum c]

lemma zero_wave (j : ℕ) : Wave j (fun _ => 0) := ⟨0, 0, le_rfl, by simp⟩

lemma all_forms {f : Form} (hf : Harmonic n f) (hz : onChart f 0 = 0) :
    ∃ M, Band n M ∧ Models n f M := by
  obtain ⟨A, ha⟩ := represents_of_zero hf hz
  let M (m : ℕ) (t : ℝ) :=
    if e : 0 < m ∧ m ≤ n then
      let i : Fin n := ⟨m - 1, by omega⟩
      (q i).eval 1 * mode (A i) m t
    else 0
  have c : CoeffRep A M := by
    intro j t
    simp [M, show j.val + 1 ≤ n by omega]
  refine ⟨M, ⟨?_, by simp [M], fun j hj => by simp [M, not_le.mpr hj]⟩,
    fun s t => (polar_eval ha s t).trans (radial_sum c s t).symm⟩
  intro m
  by_cases e : 0 < m ∧ m ≤ n
  · let i : Fin n := ⟨m - 1, by omega⟩
    let C : ℂ := ⟨(q i).eval 1 * (A i).b, (q i).eval 1 * (A i).a⟩
    have eq : M m = fun x => piece m C (phase x) := by
      funext t
      rw [piece, phase_pow]
      simp only [M, dite_eq_left e, mode, C, Complex.mul_im, phase,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      unfold i;ring
    rw [eq]; exact piece_wave m C
  rw [show M m = fun _ => 0 by funext t; simp [M, e]]
  exact zero_wave m

lemma regular (h : Band n M) (s : ℝ) : Continuous (series n M s) ∧
    Function.Periodic (series n M s) (2 * π) := by
  constructor
  · unfold series
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    obtain ⟨b, a, _, e⟩ := h.waves (i.val + 1)
    rw [funext e]; unfold rot;fun_prop
  intro x
  unfold series
  exact sum_congr rfl fun i _ => by
    rw [show x + 2 * π = x + (1 : ℤ) * (2 * π) by simp, wave_period (h.waves _)]

lemma as_jets (h : Band n M) (ini : Initial M l B) (k) :
    Jets k l B (series n M) M := by
  refine ⟨h.waves, ini.1, fun t => (ini.2 t).trans (piece_real _ _ _),
    Eventually.of_forall (regular h),
    ?_, fun x _ i hi => h.first hi⟩
  exact fun x _ H => Eventually.of_forall fun s => by simp [series, H]

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
