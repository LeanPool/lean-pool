/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Energy

/-! # The optimal coefficient on the metric measure book -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

/-- The pointwise Li–Yau comparison for the logarithm of the book heat kernel. -/
def Inequality (A δ t : ℝ) (x y : Point N d) : Prop :=
  ‖grad (fun z => log (heat t x z)) y‖^2 ≤
    δ * (deriv (fun s => heat s x y) t / heat t x y) + A/t

/-- The book Li–Yau comparison for every positive time and almost every endpoint. -/
def GluedLY (d N : ℕ) (A δ : ℝ) :=
  ∀ t > 0, ∀ x : Point N d, ∀ᵐ y ∂μ N d, Inequality A δ t x y

theorem on_sheet (p : 2 ≤ N) (h : 0 < t) (i j : Fin N) (a : 0 ≤ u.snd) (b : v ∈ upper d) :
    Inequality A δ t (put i u a) (fold j v) ↔
      energy (fun z => log (kernel t i u.ofLp j z)) v.ofLp ≤
        δ * (deriv (fun s => kernel s i u.ofLp j v.ofLp) t / kernel t i u.ofLp j v.ofLp) + A/t := by
  have e := funext (fun s => heat_fold i j s a (show 0 < v.snd from b).le)
  rw [Inequality,grad_log p h i j a b,e,heat_fold i j t a (show 0 < v.snd from b).le]

theorem glued_iff (d : ℕ) (p : 2 ≤ N) : GluedLY d N A δ ↔ HasLY d N A δ := by
  constructor
  · intro l t h i x a j
    let u : Flat d := toLp 2 x
    have e := (pages_ae.mp (l t h (put i u a))) j
    rw [half,ae_restrict_iff' (upper_open d).measurableSet] at e
    rw [ae_restrict_iff' (isOpen_page d).measurableSet]
    filter_upwards [(volume_preserving_toLp (Base d) ℝ).quasiMeasurePreserving.ae e] with y hy b
    exact (on_sheet p h i j (u := u) a (v := toLp 2 y) b).mp (hy b)
  intro l t h x
  refine pages_ae.mpr fun j => ?_
  have e := l t h x.idx x.flat.ofLp x.nonneg j
  rw [ae_restrict_iff' (isOpen_page d).measurableSet] at e
  rw [half,ae_restrict_iff' (upper_open d).measurableSet]
  filter_upwards [(volume_preserving_ofLp (Base d) ℝ).quasiMeasurePreserving.ae e] with v hv b
  simpa only [put_self] using (on_sheet (A := A) (δ := δ) p h x.idx j x.nonneg b).mpr (hv b)

theorem glued_optimal (d : ℕ) (p : 2 ≤ N) :
    IsLeast {δ : ℝ | ∃ A : ℝ, GluedLY d N A δ} (((N:ℝ)-1)^2) := by
  simp_rw [glued_iff d p]
  exact optimal d p

end
end LiYau.Book
