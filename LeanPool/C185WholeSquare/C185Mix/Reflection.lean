/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Ends

/-!
# Reflection in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Multi C185Collar C185Screen C185Square C185Fine C185End
namespace C185Mix
variable {N k : ℕ}
/-- Reflect an edge index by exchanging its two square coordinates. -/
def trans (e : Edge N) : Edge N := (e.2,e.1)
private theorem trtr (e : Edge N) : trans (trans e)=e := rfl
private theorem listed (L : List (Edge N)) (e) : e ∈ L.map trans ↔ trans e ∈ L := by
  rw [List.mem_map]; constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · exact fun h => ⟨_,h,trtr e⟩
theorem mirror_mask (L : List (Edge N)) (w : Field N) :
    mirror (blank L w) = blank (L.map trans) (mirror w) := by
  funext e; by_cases h : trans e ∈ L
  · have m := (listed L e).mpr h
    change flipLetter (if trans e ∈ L then 0 else _) = if e ∈ L.map trans then 0 else _
    simp only [h,m,↓reduceIte]; rfl
  · have m := mt (listed L e).mp h
    change flipLetter (if trans e ∈ L then 0 else _) = if e ∈ L.map trans then 0 else _
    simp only [h,m,↓reduceIte]; rfl
theorem masked_symmetry (L : List (Edge N)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (h1 : s ≤ 1) :
    push mirror (masked L μ s) = masked (L.map trans) μ s := by
  let G := squareField N s
  let P := grid N μ
  have mG := field_measurable N s
  rw [masked,push_observe P _ (fun y => ((measurable_of_finite (blank L)).comp mG)
    (measurableSet_singleton y))]
  have eq : mirror ∘ (blank L ∘ G) = blank (L.map trans) ∘ (mirror ∘ G) := funext fun x =>
    mirror_mask L _
  rw [eq,←push_observe P (mirror ∘ G) (fun y => ((measurable_of_finite mirror).comp mG)
    (measurableSet_singleton y)), mirror_law N H h1]
  exact push_observe P G (fun y => mG (measurableSet_singleton y)) _
/-- Reflect the field, apply the terminal repair kernel, and reflect the output back. -/
def opposite (a : Start N (k + 21)) (μ : Measure ℝ) (s : ℝ) :=
  compK (delta mirror) (compK (endStep a μ s) (delta mirror))
theorem opposite_rows (a : Start N (k + 21)) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Rows (opposite a μ s) := compose_rows (delta_rows _) (compose_rows (end_rows a μ s)
      (delta_rows _))
theorem opposite_stage (a : Start N (k + 21)) (bd : onBoundary a) (hk : k ≤ 20) (L : List (Edge N))
    (clear : ∀ e ∈ L, trans e ∉ range (edge N (k + 21) a))
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (masked L ν s) (runK (masked (trans (tip a)::L) ν s) (opposite a μ s)) ≤
      errOne d s + 2*C185Poisson.tv (window ν s) (window μ s) := by
  have clear' : ∀ e ∈ L.map trans, e ∉ range (edge N (k+21) a) := by
    intro e he; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he; exact clear _ hu
  have bound := end_stage a bd hk (L.map trans) clear' H K hs h1 ht
  have tL : (L.map trans).map trans = L := by
    rw [List.map_map]
    change List.map id L=L
    exact List.map_id L
  have z := (push_contract mirror _ _).trans bound
  rw [masked_symmetry _ K h1,tL] at z
  rw [opposite,compose_action (delta_rows _) ((hasSum_fintype _).summable),
    compose_action (end_rows a μ s) ((hasSum_fintype _).summable)]
  change C185Poisson.tv _ (push mirror (runK (push mirror _) _)) ≤ _
  rw [masked_symmetry _ K h1,List.map_cons,trtr]
  exact z
end C185Mix
