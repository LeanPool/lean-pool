/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Information

/-!
# Mirror in end
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar C185Screen
namespace C185End
/-- Reverse the two oriented ternary letters while keeping the neutral letter zero. -/
def flipLetter (t : Fin 3) : Fin 3 := if t=1 then 2 else if t=2 then 1 else 0
/-- Reflect the field across the square diagonal and reverse every oriented letter. -/
def mirror {N : ℕ} (w : Edge N → Fin 3) (e : Edge N) := flipLetter (w (e.2,e.1))
theorem mirror_twice {N : ℕ} (w : Edge N → Fin 3) : mirror (mirror w)=w := by
  funext e; change flipLetter (flipLetter (w e))=w e; generalize w e=z; fin_cases z <;> rfl
private theorem flip_code {s a b : ℝ} (hm : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    flipLetter (C185Square.code s a b) = C185Square.code s b a := by
  have A := mul_le_of_le_one_left ha hm
  have B := mul_le_of_le_one_left hb hm
  by_cases u : a<s*b
  · have v : ¬ b<s*a := by linarith
    simp [C185Square.code,flipLetter,u,v]
  · by_cases v : b<s*a <;> simp [C185Square.code,flipLetter,u,v]
theorem mirror_law (N : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hm : s ≤ 1) :
    law (grid N μ) (mirror ∘ squareField N s) = fullMass N μ s := by
  let perm : Site N → Site N := Prod.swap
  let U := fun (x : Site N → ℝ) => x ∘ perm
  have pm : MeasurePreserving U (grid N μ) (grid N μ) := sampled_pi μ _ Prod.swap_injective
  have mm : Measurable (squareField N s) := by
    apply Measurable.of_eval; intro e; unfold squareField C185Square.code
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        measurable_const)
  have ae : ∀ᵐ x ∂(grid N μ), ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Site N => μ) i).quasiMeasurePreserving.ae H.supported
  have eq : (mirror ∘ squareField N s) =ᵐ[grid N μ] (squareField N s ∘ U) := by
    filter_upwards [ae] with x hx
    funext e
    exact flip_code hm (hx _).1.le (hx _).1.le
  funext w
  calc
    _ = (grid N μ).real (U ⁻¹' (squareField N s ⁻¹' {w})) := by
      apply measureReal_congr; filter_upwards [eq] with x hx
      change ((mirror ∘ squareField N s) x = w) ↔ ((squareField N s ∘ U) x = w); rw [hx]
    _ = _ := pm.measureReal_preimage (mm (measurableSet_singleton w)).nullMeasurableSet
/-- Read the terminal buffer and exterior after reflecting the field when requested. -/
def maskedView {N k : ℕ} (a : Start N (k + 21)) (rev : Bool) (w : Edge N → Fin 3) :=
  (readEnd a (if rev then mirror w else w)).1
/-- Mass of the retained terminal view induced by the full square experiment. -/
def actualRetained {N k : ℕ} (a : Start N (k + 21)) (rev : Bool) (μ : Measure ℝ) (s : ℝ) :=
  C185Multi.push (maskedView a rev) (fullMass N μ s)
private theorem field_meas (N : ℕ) (s : ℝ) : Measurable (squareField N s) := by
  apply Measurable.of_eval; intro e; unfold squareField C185Square.code
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      measurable_const)
theorem retained_both {N k : ℕ} (a : Start N (k + 21)) (rev : Bool) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (hm : s ≤ 1) :
    actualRetained a rev μ s = retainedEnd a μ s := by
  let S := grid N μ
  let G := squareField N s
  let F := fun (w : Edge N → Fin 3) => (readEnd a w).1
  have mG : Measurable G := field_meas N s
  have Y : C185Multi.push F (fullMass N μ s) = retainedEnd a μ s := by
    rw [show fullMass N μ s=law S G by rfl,
      C185Multi.push_observe S G (fun w => mG (measurableSet_singleton w))]
    exact congrArg (law S) (funext fun x => congrArg Prod.fst (read_end_physical a s x))
  cases rev with
  | false => exact Y
  | true =>
    change C185Multi.push (F ∘ mirror) (law S G) = _
    rw [C185Multi.push_observe S G (fun w => mG (measurableSet_singleton w))]
    have M : Measurable (mirror ∘ G) := (measurable_of_finite _).comp mG
    change law S (F ∘ (mirror ∘ G)) = _
    rw [← C185Multi.push_observe S (mirror ∘ G) (fun w => M (measurableSet_singleton w)),
      mirror_law N H hm]
    exact Y
theorem either_end_information {N k : ℕ} (a : Start N (k + 21)) (b : onBoundary a) (hk : k ≤ 20)
    (rev : Bool) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c r d t s : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N μ s) (fullMass N ν s) ≤
      C185Poisson.tv (actualRetained a rev μ s) (actualRetained a rev ν s) + errOne c s +
        errOne d s +
      2*C185Poisson.tv (C185Multi.window ν s) (C185Multi.window μ s) := by
  rw [retained_both a rev H h1,retained_both a rev K h1]
  exact terminal_information a b hk H K hs h1 hr ht
end C185End
