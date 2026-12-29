/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Rigidity
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Line.Height
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Marks
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.ParaSeminorm
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.AccountSound
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare.Consequences

/-! # Gauges with degree accounting -/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

variable [D.Core] [D.C.Linear KB]

section
open CategoryTheory
variable {X : AG.Space KB} {G F : D.LineAction X}
  {U} (b : Block G F U)
include b

private theorem height :
    ∃ h : (X ⟶ Curve.aux.X KB) → ℝ, C11.Para h ∧ (∀ x, 0 ≤ h x) ∧
      ∀ x, D.d (G.obj ((Curve.aux.theta KB).pull x)) = len U * h x := by
  refine ⟨fun x => (len U)⁻¹ * D.d (G.obj ((Curve.aux.theta KB).pull x)), ?_, ?_, ?_⟩
  · exact (b.ex.d_theta_para b.neutral Curve.aux).map (LinearMap.lsmul ℝ ℝ (len U)⁻¹)
  · exact fun x => mul_nonneg (inv_nonneg_of_nonneg (Cut.len_nonneg _))
      (b.ex.d_theta_nonneg b.neutral x)
  · intro x
    by_cases e : len U = 0
    · rw [e, zero_mul]
      rw [(b.ex.bundle _).eq_zero ((b.rank _).trans e), d_zero]
    · rw [mul_inv_cancel_left₀ e]
end

public theorem exists_accounts (hd : d.Good L) :
    ∃ g : Gauges c.S Z, Accounts L d g := by
  have unary (ρ J) : ∃ p : Seminorm ℝ (I → ℝ),
      ∀ x, D.d ((d.unary ρ J).obj (c.unaryLine x)) =
        len (L.cut J) * p (fun i => x i) ^ 2 := by
    obtain ⟨h,q,n,hx⟩ := height (hd.unary ρ J)
    obtain ⟨p,hp⟩ := (q.comp c.markHom).exists_seminorm (fun _ => n _)
    exact ⟨p, fun x => (hx _).trans (congrArg _ (hp x))⟩
  have pair (ρ τ E) : ∃ p : Seminorm ℝ ((I → ℝ) × (I → ℝ)),
      ∀ x y, D.d ((d.pair ρ τ E).obj (c.pairLine x y)) =
        len ((L.tensor L).cut E) * p ((fun i => x i), (fun i => y i)) ^ 2 := by
    obtain ⟨h,q,n,hx⟩ := height (hd.pair ρ τ E)
    obtain ⟨p,hp⟩ := (q.comp c.pairHom).exists_seminorm_prod (fun _ => n _)
    exact ⟨p, fun x y => (hx _).trans (congrArg _ (hp x y))⟩
  choose p hp using unary
  choose q hq using pair
  exact ⟨⟨_,_,p,q⟩, (fun _ => rfl), (fun _ => rfl), hp, hq⟩

public instance gauges : GaugesThm where
  exists_gauges hs _ _ _ hc hl hd := by
    obtain ⟨g,ha⟩ := exists_accounts hd
    exact ⟨g,ha.sound hd hs hc hl,ha⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
