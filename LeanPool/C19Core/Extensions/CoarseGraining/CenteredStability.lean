/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Foundation

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section
namespace C19Core.CoarseGraining
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exported C19Core declaration: verlet. -/
def verlet (F : E → E) (h : ℝ) (q old : E) : E := 2 • q - old + h^2 • F q

/-- Exported C19Core declaration: centeredPhase. -/
def centeredPhase (h : ℝ) (old now : E) : E × E := (now, h⁻¹ • (now - old))

/-- Exported C19Core declaration: forcedKick. -/
def forcedKick (F : E → E) (h : ℝ) (q : E × E) (source : E) : E × E :=
  let v := q.2 + h • (F q.1 + source)
  (q.1 + h • v, v)

/-- Exported C19Core declaration: centeredDefect. -/
def centeredDefect (F : E → E) (h : ℝ) (old now next : E) : E :=
  (h^2)⁻¹ • (next - 2 • now + old) - F now

/-- Exported C19Core declaration: forcedKick_centered. -/
theorem forcedKick_centered (F : E → E) (h : ℝ) (hh : h ≠ 0) (old now next : E) :
    forcedKick F h (centeredPhase h old now) (centeredDefect F h old now next) =
      centeredPhase h now next := by
  have hv : h * (h^2)⁻¹ = h⁻¹ := by field_simp
  have hi : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
  simp only [forcedKick, centeredPhase, centeredDefect, add_sub_cancel, smul_smul, hv]
  have hvel : h⁻¹ • (now - old) + h⁻¹ • (next - 2 • now + old) = h⁻¹ • (next - now) := by
    rw [← smul_add, two_nsmul]
    congr 1
    abel
  rw [hvel, smul_smul, hi, one_smul]
  congr 1
  abel

/-- Exported C19Core declaration: forcedKick_native. -/
theorem forcedKick_native (F : E → E) (h : ℝ) (hh : h ≠ 0) (old now : E) :
    forcedKick F h (centeredPhase h old now) 0 = centeredPhase h now (verlet F h now old) := by
  have hz : centeredDefect F h old now (verlet F h now old) = 0 := by
    unfold centeredDefect verlet
    rw [show 2 • now - old + h^2 • F now - 2 • now + old = h^2 • F now by abel,
      smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hh), one_smul, sub_self]
  have hc := forcedKick_centered F h hh old now (verlet F h now old)
  rwa [hz] at hc

/-- Exported C19Core declaration: kick_error. -/
private theorem kick_error (F : E → E) (h L B R : ℝ) (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (q r : E × E) (s : E) (hq : ‖q - r‖ ≤ B) (hs : ‖s‖ ≤ R)
    (hf : ‖F q.1 - F r.1‖ ≤ L * B) :
    ‖forcedKick F h q 0 - forcedKick F h r s‖ ≤ (1+h*(1+2*L))*B + 2*h*R := by
  have hparts : ‖q.1 - r.1‖ ≤ B ∧ ‖q.2 - r.2‖ ≤ B := max_le_iff.mp hq
  let v := (forcedKick F h q 0).2
  let w := (forcedKick F h r s).2
  have hw : ‖F q.1 - (F r.1 + s)‖ ≤ L * B + R := by
    rw [show F q.1 - (F r.1 + s) = (F q.1 - F r.1) + (-s) by abel]
    exact (norm_add_le _ _).trans (add_le_add hf (by simpa using hs))
  have hv : ‖v-w‖ ≤ B+h*(L*B+R) := by
    have he : v-w = (q.2 - r.2) + h • (F q.1 - (F r.1 + s)) := by
      dsimp [v, w, forcedKick]
      rw [add_zero, smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add hparts.2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left hw h₀
  have hu : ‖(q.1 + h • v) - (r.1 + h • w)‖ ≤ B + h*(B+h*(L*B+R)) := by
    rw [show (q.1 + h • v) - (r.1 + h • w) = (q.1 - r.1) + h • (v - w) by rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add hparts.1 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left hv h₀
  change max ‖(q.1 + h • v)-(r.1 + h • w)‖ ‖v-w‖ ≤ _
  have hsmall : h * h * (L * B + R) ≤ h * (L * B + R) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hLB : 0 ≤ h * (L * B) := by positivity
  have hHR : 0 ≤ h * R := by positivity
  have hHB : 0 ≤ h * B := by positivity
  exact max_le_iff.mpr ⟨hu.trans (by nlinarith only [hsmall, hLB, hHR]),
    hv.trans (by nlinarith only [hLB, hHR, hHB])⟩

/-- Exported C19Core declaration: centeredError. -/
def centeredError (h L B R : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((1+2*L)*((n:ℝ)*h)) * (B+2*((n:ℝ)*h)*R)

/-- A finite-time forced bound with bootstrap from the reference position.
The result uses the same radius at every step and needs no bound on the native orbit as input. -/
theorem normed_centered_stability (F : E → E) (h M L B R : ℝ) (N : ℕ)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hLip : ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (native ref : ℕ → E × E) (source : ℕ → E)
    (hn : ∀ n < N, native (n + 1) = forcedKick F h (native n) 0)
    (hr : ∀ n < N, ref (n + 1) = forcedKick F h (ref n) (source n))
    (hi : ‖native 0 - ref 0‖ ≤ B)
    (href : ∀ n ≤ N, ‖(ref n).1‖ ≤ M - 1)
    (hs : ∀ n < N, ‖source n‖ ≤ R)
    (hslack : centeredError h L B R N ≤ 1) :
    ∀ n ≤ N, ‖native n - ref n‖ ≤ centeredError h L B R n := by
  let C := 1+2*L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmono (n m : ℕ) (hnm : n ≤ m) :
      centeredError h L B R n ≤ centeredError h L B R m := by
    unfold centeredError
    have : (n:ℝ) ≤ m := by exact_mod_cast hnm
    gcongr
  intro n
  induction n with
  | zero => simpa [centeredError] using hi
  | succ n ih =>
    intro hnN
    have hnN' : n < N := by omega
    have hb := ih hnN'.le
    have he := hb.trans ((hmono n N hnN'.le).trans hslack)
    have hpos : ‖(native n).1 - (ref n).1‖ ≤ ‖native n - ref n‖ :=
      le_max_left _ _
    have hq : ‖(native n).1‖ ≤ M := by
      rw [← sub_add_cancel (native n).1 (ref n).1]
      exact (norm_add_le _ _).trans (by linarith [hpos.trans he, href n hnN'.le])
    have hf := (hLip _ _ hq ((href n hnN'.le).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (hpos.trans hb) hL)
    have hb0 : 0 ≤ centeredError h L B R n := by unfold centeredError; positivity
    rw [hn n hnN', hr n hnN']
    refine (kick_error F h L _ R h₀ h₁ hL hb0 hR _ _ _ hb (hs n hnN') hf).trans ?_
    have hexp : 1+h*C ≤ Real.exp (h*C) := by simpa [add_comm] using Real.add_one_le_exp (h*C)
    have hOne : 1 ≤ Real.exp (h*C+C*((n:ℝ)*h)) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have hu := mul_le_mul_of_nonneg_right hexp hb0
    have hv := mul_le_mul_of_nonneg_right hOne (show 0 ≤ 2*h*R by positivity)
    rw [one_mul] at hv
    calc
      _ ≤ _ := add_le_add hu hv
      _ = _ := by
        unfold centeredError
        change Real.exp (h*C) * (Real.exp (C*((n:ℝ)*h)) * _) +
          Real.exp (h*C+C*((n:ℝ)*h))*(2*h*R) =
          Real.exp (C*(((n+1:ℕ):ℝ)*h)) * _
        rw [Nat.cast_add, Nat.cast_one, show C*((n+1:ℝ)*h) = h*C+C*(n*h) by ring,
          Real.exp_add]
        ring

end
end C19Core.CoarseGraining
