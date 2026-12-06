/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Reverse

/-!
# Physical in end
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter C185Screen
namespace C185End
variable {k : ℕ} {I V : Type*} [Fintype I] [Fintype V]
/-- Ternary edge code computed directly from the two original site heights. -/
def raw (p : Fin (k + 22) ↪ I) (s : ℝ) (x : I → ℝ) (e : E k) :=
  C185Square.code s (x (p e.castSucc)) (x (p e.succ))
/-- The observed terminal word evaluated at the original site heights. -/
def rawBuf (p : Fin (k + 22) ↪ I) (s : ℝ) (x : I → ℝ) (e : Buf k) := raw p s x e.val
private theorem law_ae {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : Ω → T} (h : a
  =ᵐ[P] b) :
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
    (H : C185Physical.LinearTail μ c r) (p : Fin (k + 22) ↪ I) (s : ℝ) :
    ∀ᵐ x ∂(C185Collar.iid μ I), dataW p s x = rawBuf p s x ∧ loc p s x (central k) = raw p s x
      (central k) := by
  have all : ∀ᵐ x ∂(C185Collar.iid μ I), ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : I => μ) i).quasiMeasurePreserving.ae H.supported
  filter_upwards [all] with x hx
  have eq (e) : loc p s x e = raw p s x e := by simp [loc,raw,min_eq_left (hx _).2]
  exact ⟨funext fun _ => eq _,eq _⟩

omit [Fintype V] in
/-- Ordinary omitted letter against any exterior statistic. The replacement uses only
the short-side letters and the twenty observed long-side
buffer letters and a fixed reference material, never the exterior or an exposed height. -/
theorem physical_end_reverse [Finite V] (p : Fin (k + 22) ↪ I) (v : (I → ℝ) → V)
    (hv : ∀ b, MeasurableSet (fiber v b)) (he : freeExt p v)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    let P := C185Collar.iid μ I
    let Q := C185Collar.iid ν I
    let f := rawBuf p s
    let g := fun x => raw p s x (central k)
    C185Poisson.tv (C185Collar.law Q (fun x => (keep f v x,g x)))
      (fun y => C185Collar.law Q (keep f v) y.1 * kernel P f g 0 y.1.1 y.2) ≤
      errOne d s + 2*C185Poisson.tv (localLaw Q f g) (localLaw P f g) := by
  classical
  let _ := Fintype.ofFinite V
  intro P Q f g
  let F := dataW p s
  let G := fun x => loc p s x (central k)
  have pack (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m j : ℝ} (A : C185Physical.LinearTail ρ m j) :
      let M := C185Collar.iid ρ I
      C185Collar.law M (fun x => (keep F v x,G x)) = C185Collar.law M (fun x => (keep f v x,g x)) ∧
      C185Collar.law M (keep F v) = C185Collar.law M (keep f v) ∧
      localLaw M F G = localLaw M f g ∧ kernel M F G 0 = kernel M f g 0 := by
    intro M
    have ae := agrees A p s
    refine ⟨law_ae M ?_,law_ae M ?_,law_ae M ?_,
      kernel_ae M (ae.mono fun _ h => h.1) (ae.mono fun _ h => h.2) 0⟩ <;>
      filter_upwards [ae] with x hx <;> simp only [keep,F,G,f,g,hx.1,hx.2]
  obtain ⟨a,b,l,_⟩ := pack ν K
  obtain ⟨_,_,l',keq⟩ := pack μ H
  rw [← a,← b,← l,← l',← keq]
  apply (C185Fine.finite_triangle _ (fun y => C185Collar.law Q (keep F v) y.1 * kernel Q F G 0
    y.1.1 y.2) _).trans
  exact add_le_add (terminal_screen p K hs h1 ht v hv he)
    (reference_cost P Q F v G hv (fun a => meas_loc p s (central k) (measurableSet_singleton a)) 0)

end C185End
