/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Mixed

/-! # Writing the adjoint kernel as a sum of controlled errors and forward derivatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer


/-- The second-order diagonal derivative with its first-order correction. -/
def error (V : VF E) (q : Coeff E) (a : A) :=
  diag V (diag V a) - coeff q * diag V a

/-- The flux coefficient in the integration-by-parts identity for a kernel. -/
def flux (V : VF E) (q : Coeff E) (a : A) :=
  coeff q * a - (diag V a + diag V a)

theorem Admissible.errorK (h : Admissible K a) (V : VF E) (q : Coeff E) :
    Admissible K (error V q a) :=
  ((h.diagonal V).diagonal V).sub ((h.diagonal V).mul
    (fun _ => Jet.smooth (q.property.comp contDiff_snd)))

theorem Admissible.fluxK (h : Admissible K a) (V : VF E) (q : Coeff E) :
    Admissible K (flux V q a) :=
  (h.mul (fun _ => Jet.smooth (q.property.comp contDiff_snd))).sub
    ((h.diagonal V).add (h.diagonal V))

theorem second (V : VF E) (q : Coeff E) (h : Admissible K a) :
    derivK (right V) (derivK (right V) a) r z -
        coeff q r z * derivK (right V) a r z =
      error V q a r z + derivK (left V) (flux V q a) r z +
        derivK (left V) (derivK (left V) a) r z := by
  have c := h.smooth r
  have d := (h.diagonal V).smooth r
  have l := smoothK (smoothL V) c
  have j := smoothK (smoothR V) c
  unfold error flux
  rw [subK _ ((smoothC q).mul c) (d.add d),mulL _ _ c,addK _ d d]
  simp only [diag_eq,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,addK _ l j,mixed V V c]
  ring


variable [Fintype ι] (T : VF E) (X : ι → VF E) (q : ι → Coeff E)

/-- The sum of the transport derivative and the corrected second-order derivatives. -/
def source (a : A) := diag T a + ∑ j, error (X j) (q j) a

theorem Admissible.sourceK (h : Admissible K a) : Admissible K (source T X q a) :=
  (h.diagonal T).add (.sum (fun j => h.errorK (X j) (q j)))

/-- The differential expression acting on the compactly supported adjoint test functions. -/
def adj (f : D) (y : E) := diff T f y +
  ∑ j, (diff (X j) (diff (X j) f) y - (q j).val y * diff (X j) f y)

/-- The compactly supported test obtained by fixing the first coordinate of the kernel. -/
def slice (h : Admissible K a) (r : ℝ) (x : E) : D :=
  ⟨fun y => a r (x,y),(h.smooth r).comp (contDiff_const.prodMk contDiff_id),by
    intro y i
    by_contra v
    exact i (h.2 r v).2.1⟩

theorem slice_diff (V : VF E) (c : ContDiff ℝ ∞ (a r)) (x y : E) :
    fderiv ℝ (fun y => a r (x,y)) y (V.val y) = derivK (right V) a r (x,y) := by
  have t := (c.differentiable (by simp) (x,y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  simp only [Function.comp_def] at t
  rw [t.fderiv]
  rfl

theorem slice_adj (h : Admissible K a) (r : ℝ) (x y : E) :
    adj T X q (slice h r x) y = source T X q a r (x,y) +
      (∑ j, derivK (left (X j)) (flux (X j) (q j) a) r (x,y)) +
      (∑ j, derivK (left (X j)) (derivK (left (X j)) a) r (x,y)) -
      derivK (left T) a r (x,y) := by
  have l (V : VF E) : (diff V (slice h r x) : E → ℝ) =
      fun y => derivK (right V) a r (x,y) := funext (slice_diff V (h.smooth r) x)
  have d (V : VF E) : diff V (diff V (slice h r x)) y =
      derivK (right V) (derivK (right V) a) r (x,y) := by
    rw [diff_apply,l,slice_diff V (smoothK (smoothR V) (h.smooth r))]
  have e (j : ι) : (q j).val y = coeff (q j) r (x,y) := rfl
  simp only [adj,d,l,e,second _ _ h,Finset.sum_add_distrib,source,Pi.add_apply,Finset.sum_apply]
  rw [diag_eq,Pi.add_apply,Pi.add_apply]
  ring

end Localizer
end
end LiYau.Subelliptic
