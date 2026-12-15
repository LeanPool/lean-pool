/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Replica

/-!
# Replica exchange

Bound total variation using a finite partition into exchangeable pieces.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {Ω W T J : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → W)
omit [IsProbabilityMeasure P] in
theorem piece_exchange (w : W) (hw : MeasurableSet (fiber f w))
    (D : Set (Ω × Ω)) (hD : MeasurableSet D) (g : Ω × Ω → Ω × Ω)
    (hg : MeasurePreserving g (P.prod P) (P.prod P))
    (hinv : Function.Involutive g) (stay : ∀ z, z ∈ D → g z ∈ D)
    (both : ∀ z ∈ D, f z.1 = w → f z.2 = w → f (g z).1 = w ∧ f (g z).2 = w)
    (a b : Ω × Ω → T) (ha : ∀ t, MeasurableSet (fiber a t))
    (swap : ∀ z ∈ D, f z.1 = w → f z.2 = w → a (g z) = b z) (t : T) :
    (P.prod P).real ((fiber a t ∩ D) ∩ (fiber f w ×ˢ fiber f w)) =
    (P.prod P).real ((fiber b t ∩ D) ∩ (fiber f w ×ˢ fiber f w)) := by
  let E := D ∩ (fiber f w ×ˢ fiber f w)
  have stable (z : Ω × Ω) (hz : z ∈ E) : g z ∈ E :=
    ⟨stay _ hz.1,both _ hz.1 hz.2.1 hz.2.2⟩
  have iffE (z) : g z ∈ E ↔ z ∈ E := ⟨fun h => hinv z ▸ stable _ h,stable _⟩
  have pre : g ⁻¹' ((fiber a t ∩ D) ∩ (fiber f w ×ˢ fiber f w)) =
        (fiber b t ∩ D) ∩ (fiber f w ×ˢ fiber f w) := by
    ext z; simp only [inter_assoc,mem_preimage,mem_inter_iff]
    change (a (g z) = t ∧ g z ∈ E) ↔ (b z = t ∧ z ∈ E)
    rw [iffE]; exact and_congr_left fun h => by rw [swap _ h.1 h.2.1 h.2.2]
  exact (hg.measureReal_preimage
    (((ha t).inter hD).inter (hw.prod hw)).nullMeasurableSet).symm.trans (congrArg _ pre)

theorem exchange_bound [Finite J] [Finite T] (M : Measure Ω) [IsFiniteMeasure M] (a b : Ω → T)
    (ha : ∀ t, MeasurableSet (fiber a t)) (hb : ∀ t, MeasurableSet (fiber b t))
    (U : J → Set Ω) (hU : ∀ j, MeasurableSet (U j))
    (disj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (agree : ∀ j t, M.real (fiber a t ∩ U j) = M.real (fiber b t ∩ U j)) :
    C185Poisson.tv (C185Collar.law M a) (C185Collar.law M b) ≤ M.real (⋃ j, U j)ᶜ := by
  classical
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite T
  let S := ⋃ j, U j
  have hS : MeasurableSet S := MeasurableSet.iUnion hU
  have split (d : Ω → T) (hd : ∀ t, MeasurableSet (fiber d t)) (t : T) :
      M.real (fiber d t ∩ S) = ∑ j, M.real (fiber d t ∩ U j) := by
    rw [show fiber d t ∩ S = ⋃ j, fiber d t ∩ U j by simp [S,inter_iUnion]]
    exact measureReal_iUnion_fintype
      (fun i j hij => (disj hij).mono inter_subset_right inter_subset_right)
      (fun j => (hd t).inter (hU j))
  have h (t : T) : M.real (fiber a t ∩ S) = M.real (fiber b t ∩ S) := by
    rw [split a ha,split b hb]; exact Finset.sum_congr rfl fun j _ => agree j t
  have point (t : T) : |C185Collar.law M a t - C185Collar.law M b t| ≤
      (M.restrict Sᶜ).real (fiber a t) + (M.restrict Sᶜ).real (fiber b t) := by
    have A := measureReal_inter_add_sdiff (μ := M) (s := fiber a t) hS
    have B := measureReal_inter_add_sdiff (μ := M) (s := fiber b t) hS
    rw [h] at A
    change |M.real (fiber a t) - M.real (fiber b t)| ≤ _
    rw [measureReal_restrict_apply (ha t),measureReal_restrict_apply (hb t)]
    have na : 0 ≤ M.real (fiber a t \ S) := measureReal_nonneg
    have nb : 0 ≤ M.real (fiber b t \ S) := measureReal_nonneg
    change |M.real (fiber a t) - M.real (fiber b t)| ≤
      M.real (fiber a t \ S) + M.real (fiber b t \ S)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have tot (d : Ω → T) (hd : ∀ t, MeasurableSet (fiber d t)) :
      (∑ t, (M.restrict Sᶜ).real (fiber d t)) = M.real Sᶜ := by
    simpa [fiber] using sum_measureReal_preimage_singleton
      (μ := M.restrict Sᶜ) Finset.univ (f := d) (fun t _ => hd t)
  have H := Finset.sum_le_sum (s := Finset.univ) fun t _ => point t
  rw [Finset.sum_add_distrib,tot a ha,tot b hb] at H
  rw [C185Poisson.tv,tsum_fintype]; linarith
end C185Screen
