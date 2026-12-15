/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Mask

/-!
# Ends in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Multi C185Collar C185Screen C185Square C185Fine C185End
namespace C185Mix
variable {N k : ℕ} (a : Start N (k + 21))
/-- The edge of the terminal segment selected for reconstruction. -/
def tip := edge N (k+21) a (C185End.central k)
/-- The square edge indexed by an observed terminal buffer position. -/
def tile (e : Buf k) := edge N (k+21) a e.val
/-- Read the observed buffer letters of a terminal segment from the full field. -/
def endBuf (w : Field N) := fun j : Buf k => w (tile a j)
/-- The terminal buffer and all letters outside its segment. -/
abbrev EndObs := (Buf k → Fin 3) × (OuterEdge a → Fin 3)
/-- Extract the terminal buffer and the exterior field, omitting the target letter. -/
def endPack (w : Field N) : EndObs a := (endBuf a w,fun j => w j.val)
/-- Assemble a field from the terminal buffer and exterior, setting the target letter to zero. -/
def endBase (u : EndObs a) (e : Edge N) : Fin 3 := by
  classical
  exact if h : e ∈ range (edge N (k+21) a) then
    if q : h.choose=C185End.central k then 0 else u.1 ⟨h.choose,q⟩
    else u.2 ⟨e,h⟩
private theorem injEdge : Function.Injective (edge N (k+21) a) := by
  intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg (fun e : Edge N => e.1.val) h))
theorem tile_not_tip (j : Buf k) : tile a j ≠ tip a := fun h => j.property (injEdge a h)
theorem base_buffer (u : EndObs a) (j : Buf k) : endBase a u (tile a j)=u.1 j := by
  classical
  have h : tile a j ∈ range (edge N (k+21) a) := ⟨_,rfl⟩
  have he : h.choose=j.val := injEdge a h.choose_spec
  simp [endBase,h,he,j.property]
theorem base_pack (w : Field N) (e : Edge N) (h : e ≠ tip a) : endBase a (endPack a w) e=w e := by
  classical
  by_cases m : e ∈ range (edge N (k+21) a)
  · have n : m.choose ≠ C185End.central k := by
      intro q
      apply h
      exact m.choose_spec.symm.trans (congrArg _ q)
    simp only [endBase,m,dite_true,n,dite_false,endPack,endBuf,tile,m.choose_spec]
  · simp [endBase,m,endPack]
/-- Reference conditional law of the target terminal letter given the terminal buffer. -/
def endRef (μ : Measure ℝ) (s : ℝ) :=
  kernel (grid N μ) (rawBuf (walk N (k+21) a) s) (fun x => raw (walk N (k+21) a) s x
    (C185End.central k)) 0
/-- Fill the target terminal edge from its reference conditional law given the buffer. -/
def endStep (μ : Measure ℝ) (s : ℝ) := draw (fun y : Field N × Fin 3 => Function.update y.1
  (tip a) y.2)
    (endRef a μ s ∘ endBuf a)
theorem end_rows (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) : Rows (endStep a μ s) := by
  apply draw_rows
  intro _
  apply kernel_rows; intro y
  have hm : Measurable (fun x => raw (walk N (k+21) a) s x (C185End.central k)) := by
    unfold raw C185Square.code
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        measurable_const)
  exact hm (measurableSet_singleton _)
theorem end_stage (bd : onBoundary a) (hk : k ≤ 20) (L : List (Edge N))
    (clear : ∀ e ∈ L, e ∉ range (edge N (k + 21) a))
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (masked L ν s) (runK (masked (tip a::L) ν s) (endStep a μ s)) ≤
      errOne d s + 2*C185Poisson.tv (window ν s) (window μ s) := by
  classical
  let G := squareField N s
  let B : EndObs a → Field N := blank (tip a::L) ∘ endBase a
  have hb (w) : B (endPack a w) = blank (tip a::L) w := by
    funext e; by_cases m : e=tip a
    · simp [B,blank,m]
    · simp only [B,Function.comp_apply,blank,base_pack a w e m]
  have nc : tip a ∉ L := fun ha => clear _ ha ⟨_,rfl⟩
  have kr (u) : endBuf a (B u)=u.1 := by
    funext j
    have h : tile a j ∉ L := fun ha => clear _ ha ⟨_,rfl⟩
    simp [B,endBuf,blank,tile_not_tip a j,h,base_buffer]
  have b := physical_end_reverse (walk N (k+21) a) (outsideData a s) (meas_out a s)
    (free_exterior a bd s) H K hs h1 ht
  have eF : (endPack a ∘ G) = keep (rawBuf (walk N (k+21) a) s) (outsideData a s) := funext fun
    x => congrArg Prod.fst (read_end_physical a s x)
  have eZ (x) : G x (tip a)=raw (walk N (k+21) a) s x (C185End.central k) := congrArg Prod.snd
    (read_end_physical a s x)
  apply transfer (grid N ν) G (field_measurable N s) (endPack a) (fun w => w (tip a)) _ B
    (fun y => Function.update y.1 (tip a) y.2) _ _ hb (write_back (tip a) L nc)
  have eq : ((endRef a μ s ∘ endBuf a) ∘ B) = (fun u : EndObs a => endRef a μ s u.1) := by
    funext u
    change endRef a μ s (endBuf a (B u)) = endRef a μ s u.1
    exact congrArg (endRef a μ s) (kr u)
  simp only [eq,eF,eZ]
  have F' (x) : endPack a (G x)=_ := congrFun eF x
  simp only [F']
  exact b.trans (add_le_add_right (mul_le_mul_of_nonneg_left (clipped_tv a hk μ ν s) (by
    norm_num : (0:ℝ)≤2)) _)
end C185Mix
