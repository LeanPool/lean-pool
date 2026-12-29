/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Holo.Laws
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Fubini

/-! # Locally uniformly summable families -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

open Auto GL2 MeasureTheory
open scoped ComplexOrder

variable {I X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open scoped Classical in
/-- A normally convergent series, on every compact set. -/
structure Score (u : I → X → ℂ) : Prop where
  cont (i : I) : Continuous (u i)
  dom : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i

namespace Score
variable {u v : I → X → ℂ}

open scoped Classical in
lemma comp (h : Score u) {f : Y → X} (hf : Continuous f) :
    Score (fun i y => u i (f y)) where
  cont i := (h.cont i).comp hf
  dom s hs := by
    obtain ⟨b,hb,e⟩ := h.dom _ (hs.image hf)
    exact ⟨b,hb,fun i y hy => e i _ ⟨y,hy,rfl⟩⟩

open scoped Classical in
lemma mono (h : Score u) (c : ∀ i, Continuous (v i)) (m : ∀ i x, ‖v i x‖ ≤ ‖u i x‖) :
    Score v where
  cont := c
  dom s hs := by
    obtain ⟨b,hb,e⟩ := h.dom s hs
    exact ⟨b,hb,fun i x hx => (m i x).trans (e i x hx)⟩

open scoped Classical in
lemma sub (h : Score u) (k : Score v) : Score (fun i x => u i x - v i x) where
  cont i := (h.cont i).sub (k.cont i)
  dom s hs := by
    obtain ⟨_,a,m⟩ := h.dom s hs
    obtain ⟨_,b,n⟩ := k.dom s hs
    exact ⟨_,a.add b,fun i x hx => (norm_sub_le ..).trans (add_le_add (m i x hx) (n i x hx))⟩

open scoped Classical in
lemma mul (h : Score u) {f : X → ℂ} (c : Continuous f) :
    Score (fun i x => f x * u i x) where
  cont i := c.mul (h.cont i)
  dom s hs := by
    obtain ⟨_,b,m⟩ := h.dom s hs
    obtain ⟨C,n⟩ := hs.exists_bound_of_continuousOn c.continuousOn
    exact ⟨_,b.mul_left C,fun i x hx => by
      rw [norm_mul]
      exact mul_le_mul (n x hx) (m i x hx) (norm_nonneg _) ((norm_nonneg _).trans (n x hx))⟩

open scoped Classical in
lemma summable (h : Score u) (x : X) : Summable (fun i => u i x) := by
  obtain ⟨_,b,m⟩ := h.dom {x} isCompact_singleton
  exact b.of_norm_bounded fun i => m i x rfl

variable [WeaklyLocallyCompactSpace X]

open scoped Classical in
lemma continuous (h : Score u) : Continuous (fun x => ∑' i, u i x) :=
  Amp.continuous_tsum_of_compact_dom h.cont h.dom

open scoped Classical in
lemma eval (h : Score u) (A : Amp X) :
    A (fun x => ∑' i, u i x) = ∑' i, A (u i) :=
  A.eval_tsum h.cont h.dom
end Score

open scoped Classical in
/-- Periodizing series converges normally. -/
def Print (f : Ade L → ℂ) := Score (fun a x => f (x + Ade.diag a))

open scoped Classical in
/-- The periodization `∑' a : L, f (x + a)` over the diagonally embedded field. -/
def leaf {M : Type} [AddCommMonoid M] [TopologicalSpace M] (f : Ade L → M) (x : Ade L) :=
  ∑' a : L, f (x + Ade.diag a)

open scoped Classical in
lemma leaf_shift {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (f : Ade L → M) (x : Ade L) (a : L) :
    leaf f (x + Ade.diag a) = leaf f x := by
  simpa [leaf,add_assoc] using (Equiv.addLeft a).tsum_eq (fun b => f (x + Ade.diag b))

open scoped Classical in
lemma leaf_periodic (f : Ade L → ℂ) : HoloPeriodic (leaf f) :=
  fun a x => by rw [add_comm,leaf_shift]

namespace Print
variable {f g : Ade L → ℂ}

open scoped Classical in
lemma summable (h : Print f) (x) : Summable (fun a : L => f (x + Ade.diag a)) :=
  Score.summable h x

open scoped Classical in
lemma continuous (h : Print f) : Continuous (leaf f) := Score.continuous h

open scoped Classical in
lemma cont (h : Print f) : Continuous f := by simpa using Score.cont h 0

open scoped Classical in
lemma mono (h : Print f) (c : Continuous g) (m : ∀ x, ‖g x‖ ≤ ‖f x‖) : Print g :=
  Score.mono h (fun _ => c.comp (continuous_id'.add continuous_const)) (fun _ _ => m _)

open scoped Classical in
lemma sub (h : Print f) (k : Print g) : Print (fun x => f x - g x) := Score.sub h k

open scoped Classical in
lemma const_mul (h : Print f) (c : ℂ) : Print (fun x => c * f x) := Score.mul h continuous_const

open scoped Classical in
lemma abs_bound (h : Print f) :
    ∃ C, ∀ x, leaf (fun y => ‖f y‖) x ≤ C := by
  obtain ⟨s,k,e⟩ := Ade.cocompact L
  obtain ⟨b,hb,m⟩ := Score.dom h s k
  refine ⟨∑' i, b i, fun x => ?_⟩
  obtain ⟨a,ha⟩ := e x
  rw [← leaf_shift _ x a]
  exact (h.summable _).norm.tsum_le_tsum (fun i => m i _ ha) hb

open scoped Classical in
lemma bound (h : Print f) : ∃ C, ∀ x, ‖leaf f x‖ ≤ C := by
  obtain ⟨C,e⟩ := h.abs_bound
  exact ⟨C,fun x => (norm_tsum_le_tsum_norm (h.summable x).norm).trans (e x)⟩
end Print

end Theta
end OAI.NumberTheory.RankCircuits.LT
