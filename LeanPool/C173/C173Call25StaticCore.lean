/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init.Grind

/-! # Native static coefficient: exact denominator and physical scalar algebra -/

@[expose] public section
namespace C173.Call25
variable {A : Type} [Lean.Grind.CommRing A]

/-- Sum a sequence at positions zero through n minus one. -/
def coefficientSum (f : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => coefficientSum f n + f n

private theorem coefficientSum_congr (f g : Nat → A) (n : Nat)
    (h : ∀ j < n, f j = g j) : coefficientSum f n = coefficientSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coefficientSum, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- Coefficient of U = D * r for unit-normalized formal series D and r.
These are Taylor coefficients, not derivatives divided a second time. -/
def numeratorCoefficient (D r : Nat → A) : Nat → A
  | 0 => 1
  | n+1 => r (n+1) + D (n+1) +
      coefficientSum (fun j => D (j+1) * r (n-j)) n

private theorem numerator_top_difference (D₁ D₂ r₁ r₂ : Nat → A) (n : Nat)
    (hD : ∀ j < n+1, D₁ j = D₂ j) (hr : ∀ j < n+1, r₁ j = r₂ j) :
    r₁ (n+1)-r₂ (n+1) =
      (numeratorCoefficient D₁ r₁ (n+1)-numeratorCoefficient D₂ r₂ (n+1)) -
      (D₁ (n+1)-D₂ (n+1)) := by
  have hm : coefficientSum (fun j => D₁ (j+1)*r₁ (n-j)) n =
      coefficientSum (fun j => D₂ (j+1)*r₂ (n-j)) n := by
    apply coefficientSum_congr
    intro j hj
    rw [hD (j+1) (by omega), hr (n-j) (by omega)]
  simp only [numeratorCoefficient,hm]
  grind

/-- Native denominator and numerator matches below n force the same
lower normalized jets, and the leading contrast subtracts the Gibbs
denominator contrast. Unlike a one-row check, lower normalized equality
is a conclusion, not an input. -/
theorem normalized_first_distinct (D₁ D₂ r₁ r₂ : Nat → A) (n : Nat)
    (hr₁ : r₁ 0 = 1) (hr₂ : r₂ 0 = 1)
    (hD : ∀ j < n+1, D₁ j = D₂ j)
    (hU : ∀ j < n+1, numeratorCoefficient D₁ r₁ j = numeratorCoefficient D₂ r₂ j) :
    (∀ j < n+1, r₁ j = r₂ j) ∧
      r₁ (n+1)-r₂ (n+1) =
       (numeratorCoefficient D₁ r₁ (n+1)-numeratorCoefficient D₂ r₂ (n+1)) -
       (D₁ (n+1)-D₂ (n+1)) := by
  have hr : ∀ j < n+1, r₁ j = r₂ j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero => rw [hr₁,hr₂]
      | succ k =>
        have hh := numerator_top_difference D₁ D₂ r₁ r₂ k
          (fun j h => hD j (by omega)) (fun j h => ih j h (by omega))
        rw [hD (k+1) hj, hU (k+1) hj] at hh
        grind
  exact ⟨hr,numerator_top_difference D₁ D₂ r₁ r₂ n hD hr⟩

/-- Numerators of c and b on common denominator 16 λ₊ λ₋.
The identity gives c+b/2=−T/(16 λ₋) at positive physical rates. -/
theorem dark_coefficients_common_denominator (alpha k T : A) :
    let plus := alpha+4*k
    let minus := alpha+8*k
    2*(T*(plus-2*minus)) + 16*T*k = -2*T*plus := by
  dsimp only
  grind

/-- Centered static quartic bracket with its two physical Hermite terms.
The factor r is 1+8κ/α and the doubled-edge coefficient d satisfies
r*d=−b*v, where v is the variance of Y/16. -/
theorem centered_static_bracket (q b d v m z : A)
    (hm : m^2 = v*z^2) (hd : (1+8*q)*d = -b*v) :
    (1+8*q)*(b^6*(m^4-3*v^2)+6*b^5*d*(m^2-v)) =
      b^6*v^2*((1+8*q)*(z^4-6*z^2+3)+48*q*(z^2-1)) := by
  have h4 : m^4 = (v*z^2)^2 := by
    calc
      m^4 = (m^2)^2 := by grind
      _ = (v*z^2)^2 := by rw [hm]
  rw [h4,hm]
  have hx := congrArg (fun a : A => 6*b^5*a*(v*z^2-v)) hd
  grind

/-- All-parameter scaling after clearing the positive denominators in (D9).
Premises are the literal b=(T/α)f and v=T/(16α). -/
theorem static_scale_cleared (alpha T b v f : A)
    (hb : alpha*b=T*f) (hv : 16*alpha*v=T) :
    2*(192*24^4)*alpha^8*b^6*v^2 = 81*(24*4^4)*T^8*f^6 := by
  have hB := congrArg (fun a : A => a^6) hb
  have hV := congrArg (fun a : A => a^2) hv
  calc
    _ = (81*(24*4^4))*((alpha*b)^6)*((16*alpha*v)^2) := by grind
    _ = _ := by rw [hB,hV]; grind

end C173.Call25
