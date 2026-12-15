/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Square

/-!
# Marginal in end
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar C185Screen
namespace C185End
/-- Joint mass of the observed buffer and omitted edge letter on a terminal segment. -/
def shortWindow {N k : ℕ} (a : Start N (k + 21)) (μ : Measure ℝ) (s : ℝ) :=
  localLaw (grid N μ) (rawBuf (walk N (k+21) a) s) (fun x => raw (walk N (k+21) a) s x (central k))
/-- Embed the sites of a terminal segment into the first positions of a 42-site path. -/
def firstSites {k : ℕ} (h : k ≤ 20) : Fin (k+22) ↪ Fin 42 :=
  ⟨fun j => ⟨j.val,by omega⟩,fun _ _ eq => Fin.ext (congrArg (fun z : Fin 42 => z.val) eq)⟩
/-- Separate a 41-edge word into its two twenty-edge buffers and its center letter. -/
def tag (w : C185Fine.Cell 41) : Wrd × Fin 3 := ((fun b j => w (C185Screen.idx b j)),w 20)
/-- Read the original 41-edge word from its two buffers and center letter. -/
def restore (z : Wrd × Fin 3) (e : Fin 41) := if h : e.val < 20 then z.1 false ⟨e.val,h⟩
  else if e.val=20 then z.2 else z.1 true ⟨e.val-21,by omega⟩
theorem restore_tag (w : C185Fine.Cell 41) (e : Fin 41) : restore (tag w) e = w e := by
  dsimp only [restore]; split_ifs with h g
  · apply congrArg w; apply Fin.ext; simp [C185Screen.idx,offset]
  · exact congrArg w (Fin.ext (by simpa using g.symm : ((20 : Fin 41):ℕ)=e.val))
  · apply congrArg w; apply Fin.ext; simp [C185Screen.idx,offset]; omega
/-- Keep the initial terminal segment of a full window, separating its omitted letter. -/
def clip {k : ℕ} (h : k ≤ 20) (z : Wrd × Fin 3) :=
  let l := fun (e : E k) => restore z ⟨e.val, by omega⟩
  (fun e : Buf k => l e.val, l (central k))
theorem clipped_law {N k : ℕ} (a : Start N (k + 21)) (h : k ≤ 20) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : ℝ) :
    shortWindow a μ s = C185Multi.push (clip h) (C185Multi.window μ s) := by
  let A := fun (x : Fin (k+22) → ℝ) =>
    ((fun e : Buf k => cell (k+21) s x e.val),cell (k+21) s x (central k))
  have hm : Measurable A := (Measurable.of_eval (fun (e : Buf k) => (measurable_pi_apply e.val).comp
      (measurable_cell (k+21) s))).prodMk ((measurable_pi_apply (central k)).comp
        (measurable_cell (k+21) s))
  let Z := fun (x : Fin 42 → ℝ) => tag (cell 41 s x)
  have zM : Measurable Z := ((Measurable.of_eval fun b => Measurable.of_eval fun j =>
    (measurable_pi_apply _).comp (measurable_cell 41 s))).prodMk ((measurable_pi_apply _).comp
      (measurable_cell 41 s))
  change _ = C185Multi.push (clip h) (law (oneBlock 41 μ) Z)
  rw [C185Multi.push_observe _ Z (fun y => zM (measurableSet_singleton y))]
  have eq : (clip h ∘ Z) = A ∘ (fun x => x ∘ firstSites h) := by
    funext x
    exact Prod.ext (funext fun e => restore_tag (cell 41 s x) _) (restore_tag (cell 41 s x) _)
  rw [eq]
  change law (grid N μ) (A ∘ (fun x => x ∘ walk N (k+21) a)) = _
  funext y
  change (grid N μ).real (_ ⁻¹' (A ⁻¹' {y})) = (oneBlock 41 μ).real (_ ⁻¹' (A ⁻¹' {y}))
  have hp := C185Square.sampled_pi μ _ (firstSites h).injective
  rw [(translate_preserves N (k+21) a μ).measureReal_preimage (hm (measurableSet_singleton
    _)).nullMeasurableSet]
  exact (hp.measureReal_preimage (hm (measurableSet_singleton y)).nullMeasurableSet).symm
theorem clipped_tv {N k : ℕ} (a : Start N (k + 21)) (h : k ≤ 20) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) :
    C185Poisson.tv (shortWindow a ν s) (shortWindow a μ s) ≤
    C185Poisson.tv (C185Multi.window ν s) (C185Multi.window μ s) := by
  rw [clipped_law a h ν,clipped_law a h μ]; apply C185Multi.push_contract
end C185End
