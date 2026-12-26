/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZoPhysicalCylinders
public import Mathlib.MeasureTheory.Constructions.Projective

/-! The irregular meshes ending at the right endpoint determine the entire
evaluation sigma-algebra, including observations at zero. Arbitrary finite
coordinate atoms split into the two possible right-endpoint completions. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Encode observation times as delays and colors and append a terminal-color observation. -/
def encode (T : ℝ) (v : Icc 0 T → Bool) (e : Bool) (a : ℝ) : List (Icc 0 T)→List (ℝ≥0×Bool)
  | [] => [((T-a).toNNReal,e)]
  | t::ls => (((t:ℝ)-a).toNNReal,v t)::encode T v e t ls
theorem encode_correct (T : ℝ) (v : Icc 0 T → Bool) (e : Bool) (a : ℝ) (aT : a ≤ T) (ls : List
    (Icc 0 T))
    (sorted : ls.Pairwise (· ≤ ·)) (lo : ∀ t ∈ ls, a ≤ (t : ℝ)) (m : ℝ → Bool) :
    meshStop a (encode T v e a ls)=T ∧
    (accepts a (encode T v e a ls) m ↔ (∀ t∈ls,m t=v t) ∧ m T=e) := by
  induction ls generalizing a with
  | nil => simp [encode,meshStop,accepts,Real.coe_toNNReal _ (sub_nonneg.mpr aT)]
  | cons t ls ih =>
    have h := ih (t:ℝ) t.property.2 sorted.of_cons ((List.pairwise_cons.mp sorted).1)
    have lt := lo t List.mem_cons_self
    simp [encode,meshStop,accepts,Real.coe_toNNReal _ (sub_nonneg.mpr lt),h.1,h.2,and_assoc]
theorem window_ext {T : ℝ} (hT : 0 ≤ T) (P Q : Measure (Icc 0 T → Bool)) [IsFiniteMeasure P]
    (h : ∀ ls, meshStop 0 ls = T → P (meshEvent T 0 ls) = Q (meshEvent T 0 ls)) : P=Q := by
  classical
  let fam (I : Finset (Icc 0 T)) := P.map (I.restrict (π:=fun _ => Bool))
  have lim : IsProjectiveLimit P fam := fun _ => rfl
  apply lim.unique;intro I
  apply Measure.ext_of_singleton;intro f
  change Q.map I.restrict {f}=P.map I.restrict {f}
  rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
      Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _)]
  let ls := I.sort (·≤·)
  let v (t : Icc 0 T) := if h : t∈I then f ⟨t,h⟩ else false
  let endpt : Icc 0 T := ⟨T,hT,le_rfl⟩
  let frac (e : Bool) := meshEvent T 0 (encode T v e 0 ls)
  have c (e m) := encode_correct T v e 0 hT ls (I.pairwise_sort _) (fun t _ => t.property.1) m
  have stop (e : Bool) := (c e (fun _ => false)).1
  have mem (e : Bool) (m : Icc 0 T→Bool) : m∈frac e ↔ I.restrict m=f ∧ m endpt=e := by
    change accepts 0 _ (extendMovie T m) ↔ _
    rw [(c e (extendMovie T m)).2]
    have vT : extendMovie T m T=m endpt := by simp [extendMovie,endpt,hT]
    rw [vT];apply and_congr_left;intro _
    constructor
    · intro hh;funext t
      have := hh t.val (by simp [ls]);simpa [v,extendMovie,t.property] using this
    · intro hh t ht
      have tt : t∈I := by simpa [ls] using ht
      simpa [v,extendMovie,tt] using congrFun hh ⟨t,tt⟩
  have un : I.restrict ⁻¹' ({f} : Set ((i:I)→Bool))=frac false ∪ frac true := by
    ext m;change (I.restrict m=f) ↔ _;simp only [mem_union,mem];cases m endpt <;> simp_all
  have dis : Disjoint (frac false) (frac true) := by
    apply disjoint_left.mpr;intro m h0 h1;simpa [(mem _ _).mp h0 |>.2] using ((mem _ _).mp h1).2
  rw [un,measure_union dis (meshEvent_meas ..),measure_union dis (meshEvent_meas ..)]
  exact congrArg₂ (·+·) (h _ (stop false)).symm (h _ (stop true)).symm
end A62U12.Path
