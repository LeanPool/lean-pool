/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init.Grind

/-! # Physical-increment estimates for the mixed stopped quadratic action -/

@[expose] public section
namespace C173.Call37

open Std Lean.Grind
variable {A : Type} [CommRing A]

/-- Swap the Brownian square for the actual state square using the measured
state displacement rather than an estimate of the Brownian energy. -/
theorem physical_square_transport (d F noise : A) (he : noise = d + F) :
    d^2-noise^2 = -(2*d*F+F^2) := by
  rw [he]
  grind

/-- In the directed-edge sum the quadratic form carries a half, while the
centered square subtracts twice elapsed time for each dart. -/
theorem directed_half_trace (half da dk sites darts h siteSquare edgeSquare : A)
    (hh : 2*half = 1) :
    da*siteSquare + dk*half*edgeSquare - h*(da*sites+dk*darts) =
      da*(siteSquare-h*sites) + dk*half*(edgeSquare-2*h*darts) := by
  have hhk := congrArg (fun a : A => a*dk*h*darts) hh
  grind

variable [LE A] [LT A] [IsLinearOrder A] [LawfulOrderLT A] [OrderedRing A]

/-- Pathwise square perturbation with an elapsed-time bound on the integrated
force. D bounds the state increment, M bounds the projected force, and the
cell length h is at most mesh. No Brownian energy occurs on either side. -/
theorem physical_square_two_sided (d F noise D M h mesh : A)
    (he : noise = d+F) (hM : 0 ≤ M) (h₀ : 0 ≤ h) (hh : h ≤ mesh)
    (hd₁ : -D ≤ d) (hd₂ : d ≤ D) (hF₁ : -(M*h) ≤ F) (hF₂ : F ≤ M*h) :
    -((2*D+M*mesh)*M*h) ≤ d^2-noise^2 ∧
        d^2-noise^2 ≤ (2*D+M*mesh)*M*h := by
  have hm : 0 ≤ M*h := OrderedRing.mul_nonneg hM h₀
  have hDm : 0 ≤ D := by grind
  have a : 0 ≤ D-d := by grind
  have b : 0 ≤ D+d := by grind
  have c : 0 ≤ M*h-F := by grind
  have e : 0 ≤ M*h+F := by grind
  have p1 := OrderedRing.mul_nonneg a c
  have p2 := OrderedRing.mul_nonneg b e
  have p3 := OrderedRing.mul_nonneg a e
  have p4 := OrderedRing.mul_nonneg b c
  have p5 := OrderedRing.mul_nonneg c e
  have p6 : 0 ≤ F^2 := by
    by_cases hF : 0 ≤ F
    · have := OrderedRing.mul_nonneg hF hF
      grind
    · have hn : 0 ≤ -F := by grind
      have := OrderedRing.mul_nonneg hn hn
      grind
  have hin : 0 ≤ mesh-h := by grind
  have hdM := OrderedRing.mul_nonneg hin (OrderedRing.mul_nonneg hM hm)
  have crosslo : -(2*D*(M*h)) ≤ 2*d*F := by grind
  have crosshi : 2*d*F ≤ 2*D*(M*h) := by grind
  have sqhi : F^2 ≤ M^2*mesh*h := by grind
  rw [physical_square_transport d F noise he]
  constructor <;> grind

end C173.Call37
