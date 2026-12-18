/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqRose
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Balance

/-!
# Reading a parametrized list of edges in a bouquet

The first position in a list is the last one traversed in the path.
Separating that interval by a reparametrization realizes exactly the
order of multiplication in the fundamental group.
-/

@[expose] public section

open Set Topology CyclicTowers.Counting
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose

variable {Y R : Type*} [TopologicalSpace Y] {x : Y}

private theorem split_class {k : I} (r : Path (0 : I) k) (s : Path k (1 : I))
    (q a b : Path x x) (left : ∀ t, q (r t) = a t) (right : ∀ t, q (s t) = b t) :
    cls b * cls a = cls q := by
  let c := r.trans s
  have eq : q.reparam c c.continuous c.source c.target = a.trans b := by
    refine Path.ext (funext fun t => ?_)
    change q ((r.trans s) t) = (a.trans b) t
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact left _
    · exact right _
  have hom : q.Homotopic (a.trans b) := by
    rw [← eq]
    exact ⟨Path.Homotopy.reparam q c c.continuous c.source c.target⟩
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hom).symm

/-- Subdivide the parameter into an initial block of length n and a
final interval of length one, after scaling by n + 1. -/
private theorem divide_last (n : ℕ) :
    ∃ (k : I) (r : Path (0 : I) k) (s : Path k (1 : I)),
      (∀ t, (r t : ℝ) * ((n : ℝ) + 1) = (t : ℝ) * n) ∧
      (∀ t, (s t : ℝ) * ((n : ℝ) + 1) = n + (t : ℝ)) := by
  have ha : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hb : 0 < (n : ℝ) + 1 := by positivity
  let k : I := ⟨n / ((n : ℝ) + 1),div_nonneg ha hb.le,
    (div_le_one hb).mpr (le_add_of_nonneg_right zero_le_one)⟩
  let l (t : I) : I := ⟨(t : ℝ) * n / ((n : ℝ) + 1),
    div_nonneg (mul_nonneg t.property.1 ha) hb.le,
    (div_le_one hb).mpr ((mul_le_of_le_one_left ha t.property.2).trans
      (le_add_of_nonneg_right zero_le_one))⟩
  let u (t : I) : I := ⟨(n + (t : ℝ)) / ((n : ℝ) + 1),
    div_nonneg (add_nonneg ha t.property.1) hb.le,
    (div_le_one hb).mpr (add_le_add_right t.property.2 _)⟩
  let r : Path (0 : I) k := ⟨⟨l,by unfold l; fun_prop⟩,
    Subtype.ext (by simp [l]),Subtype.ext (by simp [l,k])⟩
  let s : Path k (1 : I) := ⟨⟨u,by unfold u; fun_prop⟩,
    Subtype.ext (by simp [u,k]),Subtype.ext (by simp [u,div_self hb.ne'])⟩
  exact ⟨k,r,s,fun _ => div_mul_cancel₀ _ hb.ne',fun _ => div_mul_cancel₀ _ hb.ne'⟩

/-- Read a nonempty list of loops on equal subintervals. The formula
includes their shared endpoints. -/
theorem read_intervals (l : List R) (hne : l ≠ []) (f : R → Path x x) (q : Path x x)
    (atPos : ∀ p u v, l = u ++ p :: v → ∀ t s : I,
      (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) → q s = f p t) :
    (l.map (fun p => cls (f p))).prod = cls q := by
  induction l generalizing q with
  | nil => exact (hne rfl).elim
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases h : l = []
    · subst l
      have eq : q = f p := Path.ext (funext fun t => atPos p [] [] rfl t t (by simp))
      simp [eq]
    obtain ⟨k,r,s,hr,hs⟩ := divide_last l.length
    have right (t : I) : q (s t) = f p t := by
      exact atPos p [] l rfl t (s t) (by
        rw [List.length_cons,Nat.cast_add,Nat.cast_one]
        exact hs t)
    have mid : q k = x := by
      have h0 := right 0
      rwa [s.source,(f p).source] at h0
    let a : Path x x := ⟨⟨fun t => q (r t),q.continuous.comp r.continuous⟩,
      (congrArg q r.source).trans q.source,(congrArg q r.target).trans mid⟩
    have aux (b : R) (u v : List R) (he : l = u ++ b :: v) (t w : I)
        (ht : (w : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ)) : a w = f b t := by
      apply atPos b (p :: u) v (congrArg (List.cons p) he) t (r w)
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,hr,ht]
    rw [ih h a aux]
    exact split_class r s q a (f p) (fun _ => rfl) right

variable {D A V E J P : Type}

private def directionPath (X : Diagram D A V E J P) (b : Bouquet A x) (i : D) : Path x x :=
  if (X.direction i).2 then b.edge (X.letter i) else (b.edge (X.letter i)).symm

private theorem read_direction (X : Diagram D A V E J P) (b : Bouquet A x) (i : D) :
    FreeGroup.lift (fun a => cls (b.edge a)) (signed X i) = cls (directionPath X b i) := by
  unfold signed directionPath
  split
  · exact FreeGroup.lift_apply_of
  · rw [map_inv,FreeGroup.lift_apply_of]
    rfl

/-- Read the signed incidence word directly from the parametrized loop. -/
theorem read_signed_intervals (X : Diagram D A V E J P) (l : List R) (hne : l ≠ [])
    (start : R → D) (b : Bouquet A x) (q : Path x x)
    (atPos : ∀ p u v, l = u ++ p :: v → ∀ t s : I,
      (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      q s = b.edge (X.letter (start p)) (if (X.direction (start p)).2 then t else
        unitInterval.symm t)) :
    FreeGroup.lift (fun a => cls (b.edge a)) (readWord X (l.map start)) = cls q := by
  have hi (p : R) (u v : List R) (he : l = u ++ p :: v) (t s : I)
      (ht : (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
      q s = directionPath X b (start p) t := by
    rw [atPos p u v he t s ht,directionPath]
    split <;> rfl
  rw [← read_intervals l hne (fun p => directionPath X b (start p)) q hi]
  simp only [readWord,map_list_prod,List.map_map,Function.comp_def,read_direction]

end WhiteheadDirect.Rose
