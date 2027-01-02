/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.NormalGerm

/-!
# Jets of three-term harmonic expansions
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- A polar polynomial with two sine terms and one cosine term with adjustable phase. -/
def tri (l p q : ℕ) (B u r x : ℝ) :=
  r ^ l * (B * sn l x) + r ^ p * sn p x + r ^ q * rot q u x

/-- Angular coefficients of `tri` at distinct orders `l`, `p` and `q`, zero elsewhere. -/
def moments (l p q : ℕ) (B u : ℝ) (i : ℕ) (x : ℝ) :=
  if i = l then B * sn l x else if i = p then sn p x else if i = q then rot q u x else 0

variable {l p q k : ℕ} {u B : ℝ}

lemma scaled (k : ℕ) (B : ℝ) : Wave k (fun x => B * sn k x) := by
  rcases le_total 0 B with h|h
  · exact ⟨B, π / 2, h, fun x => by simp [sn, rot, cos_sub]⟩
  exact ⟨-B, -(π / 2), neg_nonneg.mpr h, fun x => by simp [sn, rot, cos_add]⟩

lemma highPower {n i : ℕ} (a : ℝ) (h : i < n) :
    Tendsto (fun r : ℝ => r ^ n * a / r ^ i) (𝓝[>] 0) (𝓝 0) := by
  have C : Continuous (fun r : ℝ => r ^ (n - i) * a) := by fun_prop
  have t := (C.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  rw [show (0 : ℝ) ^ (n - i) * a = 0 by simp [zero_pow (show n - i ≠ 0 by omega)]] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [eq_div_iff (pow_ne_zero i (show 0 < r from hr).ne'), mul_right_comm,
    ←pow_add, Nat.sub_add_cancel h.le]

lemma samePower (a : ℝ) (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * a / r ^ n) (𝓝[>] 0) (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [eq_div_iff (pow_ne_zero n (show 0 < r from hr).ne'), mul_comm]

lemma triple_jets (k : ℕ) (B u : ℝ) (h : l < p) (e : p < q) :
    Jets k l B (tri l p q B u) (moments l p q B u) := by
  have H := h.ne'
  have T := e.ne'
  have U := (h.trans e).ne'
  constructor
  · intro i
    by_cases a : i = l
    · subst i;unfold moments;simpa using scaled l B
    by_cases b : i = p
    · subst i;unfold moments;simpa [H] using scaled p 1
    by_cases c : i = q
    · subst i;exact ⟨1, u, by norm_num, fun x => by simp [moments, U, T]⟩
    exact ⟨0, u, by norm_num, fun x => by simp [moments, a, b, c]⟩
  · intro i hi x
    simp [moments, hi.ne, (hi.trans h).ne, ((hi.trans h).trans e).ne]
  · simp [moments]
  · refine Eventually.of_forall fun r => ⟨by unfold tri sn rot;fun_prop, ?_⟩
    intro x
    simp only [tri, sn, rot, mul_add, add_sub_right_comm ((q : ℝ) * x) (q * (2 * π)) u,
      sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  · intro x _ a
    have al := a l;have ap := a p;have aq := a q
    simp only [moments, ↓reduceIte, mul_eq_zero, H, U, T] at al ap aq
    exact Eventually.of_forall fun r => by simp [tri, al, ap, aq]
  intro x _ i fi
  have z := fi.1
  by_cases a : i = l
  · subst i
    simpa only [tri, moments, ite_true, add_div, add_zero] using
      (((samePower (B * sn l x) l).add (highPower (sn p x) h)).add
        (highPower (rot q u x) (h.trans e)))
  by_cases b : i = p
  · subst i
    have al := fi.2 l h
    simp only [moments, ite_true] at al
    simpa only [tri, moments, H, ite_false, ite_true, al, mul_zero, zero_add,
      add_div, add_zero] using
      (samePower (sn p x) p).add (highPower (rot q u x) e)
  by_cases c : i = q
  · subst i
    have al := fi.2 l (h.trans e);have ap := fi.2 p e
    simp only [moments, H, ite_false, ite_true] at al ap
    simpa only [tri, moments, U, T, ite_false, ite_true, al, ap, mul_zero, zero_add] using
      samePower (rot q u x) q
  simp [moments, a, b, c] at z

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
