/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Mask

/-!
# Interior in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Screen C185Square C185Fine C185Multi
namespace C185Mix
variable {N : ℕ}
theorem interior_stage (a : Cut N) (L : List (Edge N)) (clear : ∀ e ∈ L, e ∉ range (edge N 41 a))
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (masked L ν s) (runK (masked (center a::L) ν s) (step a μ s)) ≤
      err d s + 2*C185Poisson.tv (window ν s) (window μ s) := by
  classical
  let G := squareField N s
  let B : Obs a → Field N := fun u => blank (center a::L) (assemble a u 0)
  have hb (w) : B (pack a w) = blank (center a::L) w := by
    funext e; by_cases h : e=center a
    · simp [B,blank,h]
    · simp [B,assemble_pack,write,blank,h]
  have nc : center a ∉ L := fun ha => clear _ ha ⟨_,rfl⟩
  have kr (u) : buffer a (B u)=u.1 := by
    rw [← assemble_buffer a u 0]
    funext b j
    have n := buffer_ne_center a (b,j)
    have h : letterAt a (b,j) ∉ L := fun ha => clear _ ha ⟨_,rfl⟩
    simp [B,buffer,blank,n,h]
  have bound := physical_reverse (walk N 41 a) (outer a s) (measurable_outer_fiber a s)
    (outer_exterior a s) H K hs h1 ht
  have eF : pack a ∘ G = keep (rawW (walk N 41 a) s) (outer a s) := funext fun x => congrArg
    Prod.fst (readAll_physical a s x)
  have eZ (x) : G x (center a)=rawEdge (walk N 41 a) s x 20 := congrArg Prod.snd
    (readAll_physical a s x)
  apply transfer (grid N ν) G (field_measurable N s) (pack a) (fun w => w (center a)) _ B
    (fun y => write a y.1 y.2) _ _ hb (write_back (center a) L nc)
  have eq : ((refK a μ s ∘ buffer a) ∘ B) = (fun u : Obs a => refK a μ s u.1) := by
    funext u
    change refK a μ s (buffer a (B u)) = refK a μ s u.1
    exact congrArg (refK a μ s) (kr u)
  simp only [eq,eF,eZ]
  have F' (x) : pack a (G x)=_ := congrFun eF x
  simp only [F']
  rw [← window_stationary a μ s,← window_stationary a ν s]
  exact bound
end C185Mix
