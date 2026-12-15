/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Screening
public import LeanPool.C185WholeSquare.C185Screen.Reference

/-!
# Physical reverse kernel

Transfer the screened replacement law to the original square model.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace C185Screen
variable {I V : Type*} [Fintype I]
/-- Encode an edge from the original heights at its two path indices. -/
def rawEdge (p : Fin 42 ↪ I) (s : ℝ) (x : I → ℝ) (e : ℕ) :=
  C185Square.code s (x (p (ix e))) (x (p (ix (e+1))))
/-- Read the two buffers of the path using the original heights. -/
def rawW (p : Fin 42 ↪ I) (s : ℝ) (x : I → ℝ) (b : Bool) (j : Fin 20) :=
  rawEdge p s x (offset b+j.val)
private theorem law_ae {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {a b : Ω → T} (h : a =ᵐ[P] b) :
    C185Collar.law P a = C185Collar.law P b := by
  funext y; apply measureReal_congr
  filter_upwards [h] with x hx; simp [hx]
private theorem kernel_ae {Ω W C : Type*} [MeasurableSpace Ω] [DecidableEq C] (P : Measure Ω)
    {f f' : Ω → W} {g g' : Ω → C} (h : f =ᵐ[P] f') (j : g =ᵐ[P] g') (d : C) :
    kernel P f g d = kernel P f' g' d := by
  funext w a
  have e : P.real (fiber f w) = P.real (fiber f' w) := congrFun (law_ae P h) w
  have e' : P.real (fiber g a ∩ fiber f w) = P.real (fiber g' a ∩ fiber f' w) := by
    apply measureReal_congr; filter_upwards [h,j] with x hx jx
    simp [fiber,hx,jx]
  simp only [kernel,e,e']
private theorem agrees {μ : Measure ℝ} [IsProbabilityMeasure μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) (p : Fin 42 ↪ I) (s : ℝ) :
    ∀ᵐ x ∂(C185Collar.iid μ I), buf p s x = rawW p s x ∧ letter p s x 20 = rawEdge p s x 20 := by
  have all : ∀ᵐ x ∂(C185Collar.iid μ I), ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : I => μ) i).quasiMeasurePreserving.ae H.supported
  filter_upwards [all] with x hx
  have eq (e) : letter p s x e = rawEdge p s x e := by simp [letter,rawEdge,min_eq_left (hx _).2]
  exact ⟨funext fun _ => funext fun _ => eq _,eq 20⟩

/-- Ordinary omitted letter against any exterior statistic. The replacement uses only the forty
buffer letters and a fixed reference material, never the exterior or an exposed height. -/
theorem physical_reverse [Finite V] (p : Fin 42 ↪ I) (v : (I → ℝ) → V)
    (hv : ∀ b, MeasurableSet (fiber v b)) (he : Exterior p v)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    let P := C185Collar.iid μ I
    let Q := C185Collar.iid ν I
    let f := rawW p s
    let g := fun x => rawEdge p s x 20
    C185Poisson.tv (C185Collar.law Q (fun x => (keep f v x,g x)))
      (fun y => C185Collar.law Q (keep f v) y.1 * kernel P f g 0 y.1.1 y.2) ≤
      err d s + 2*C185Poisson.tv (localLaw Q f g) (localLaw P f g) := by
  classical
  let _ := Fintype.ofFinite V
  intro P Q f g
  let F := buf p s
  let G := fun x => letter p s x 20
  have pack (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m j : ℝ} (A : C185Physical.LinearTail ρ m j) :
      let M := C185Collar.iid ρ I
      C185Collar.law M (fun x => (keep F v x,G x)) = C185Collar.law M (fun x => (keep f v x,g x)) ∧
      C185Collar.law M (keep F v) = C185Collar.law M (keep f v) ∧
      localLaw M F G = localLaw M f g ∧ kernel M F G 0 = kernel M f g 0 := by
    intro M
    have ae := agrees A p s
    refine ⟨law_ae M ?_, law_ae M ?_, law_ae M ?_,
      kernel_ae M (ae.mono fun _ h => h.1) (ae.mono fun _ h => h.2) 0⟩ <;>
      filter_upwards [ae] with x hx <;> simp only [keep,F,G,f,g,hx.1,hx.2]
  obtain ⟨a,b,l,_⟩ := pack ν K
  obtain ⟨_,_,l',k⟩ := pack μ H
  rw [← a,← b,← l,← l',← k]
  apply (C185Fine.finite_triangle _
    (fun y => C185Collar.law Q (keep F v) y.1 * kernel Q F G 0 y.1.1 y.2) _).trans
  exact add_le_add (local_screening p K hs h1 ht v hv he)
    (reference_cost P Q F v G hv (fun a => measurable_letter p s 20 (measurableSet_singleton a)) 0)

end C185Screen
