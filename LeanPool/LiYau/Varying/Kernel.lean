/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Profile

/-! # Control of the source and flux kernels for varying fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
variable {H : ℝ → ℝ → (E × E) → ℝ}

/-- The diagonal-parameter restriction of a two-parameter kernel family. -/
def trace (H : ℝ → A) : A := fun r => H r r

/-- Admissibility at each parameter and regularity along the diagonal. -/
structure Controlled (K : TopologicalSpace.Compacts E) (H : ℝ → A) : Prop where
  each : ∀ r, Localizer.Admissible K (H r)
  jet : Regular K (trace H)

theorem Regular.neg (h : Regular K a) : Regular K (-a) := by
  intro n
  have t := (Jet.scalar (K:=K) (n:=n) (q:=fun _ => -1) (by simp)).mul (h n)
  simpa [show (fun (_ : ℝ) (_ : E × E) => (-1:ℝ)) = -1 from rfl] using t

theorem Regular.sub (h : Regular K a) (j : Regular K b) : Regular K (a-b) :=
  fun n => (h n).add (j.neg n)

theorem seed [FiniteDimensional ℝ E] {ψ φ χ : E → ℝ}
    (c : ContDiff ℝ ∞ ψ) (d : ContDiff ℝ ∞ φ) (e : ContDiff ℝ ∞ χ)
    (l : Function.support ψ ⊆ closedBall 0 1)
    (h : Function.support φ ⊆ K) (j : Function.support χ ⊆ K) :
    Controlled K (fun _ => Localizer.seed ψ φ χ) := by
  refine ⟨fun _ => Localizer.start c d e l h j,fun _ => ?_⟩
  exact (Jet.smooth (Family.const (e.comp contDiff_fst))).mul
    ((Jet.smooth (Family.const (d.comp contDiff_snd))).mul (Jet.profile_test c))

namespace Controlled
variable (h : Controlled K H)
include h

theorem diagonal (V : Fields E) :
    Controlled K (fun r => Localizer.diag (V.val r) (H r)) :=
  ⟨fun r => (h.each r).diagonal _,fun n => ((h.jet (n+1)).2 V).1⟩

theorem scale (V : Fields E) :
    Controlled K (fun r => Localizer.scaled (V.val r) (H r)) :=
  ⟨fun r => (h.each r).scale _,fun n => ((h.jet (n+1)).2 V).2⟩

theorem flux (V : Fields E) (q : Coefficients E) :
    Controlled K (fun r => Localizer.flux (V.val r) (q.val r) (H r)) := by
  have a : Regular K (fun r (z : B) => (q.val r).val z.2 * H r r z) :=
    fun n => (Jet.smooth (q.property.pre contDiff_snd)).mul (h.jet n)
  exact ⟨fun r => (h.each r).fluxK _ _,a.sub fun n =>
    ((h.diagonal V).jet n).add ((h.diagonal V).jet n)⟩

theorem error (V : Fields E) (q : Coefficients E) :
    Controlled K (fun r => Localizer.error (V.val r) (q.val r) (H r)) :=
  ⟨fun r => (h.each r).errorK _ _,((h.diagonal V).diagonal V).jet.sub fun n =>
    (Jet.smooth (q.property.pre contDiff_snd)).mul ((h.diagonal V).jet n)⟩

theorem source [Fintype ι] (T : Fields E) (X : ι → Fields E) (q : ι → Coefficients E) :
    Controlled K (fun r => Localizer.source (T.val r) (fun i => (X i).val r)
      (fun i => (q i).val r) (H r)) := by
  refine ⟨fun r => (h.each r).sourceK _ _ _,fun n => ?_⟩
  have e : (fun r => Localizer.source (T.val r) (fun i => (X i).val r)
      (fun i => (q i).val r) (H r) r) = (fun r => Localizer.diag (T.val r) (H r) r) +
        fun r z => ∑ i, Localizer.error ((X i).val r) ((q i).val r) (H r) r z := by
    ext r z
    simp [Localizer.source,Finset.sum_apply]
  unfold trace
  rw [e]
  exact ((h.diagonal T).jet n).add (Jet.sum fun i => (h.error (X i) (q i)).jet n)

end Controlled

end
end LiYau.Varying
