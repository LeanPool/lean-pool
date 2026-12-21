/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.ByContra

/-! Actual stationary binary grid Palm: the oriented crossing at tick
zero has a.s. as many complete nearest runs as requested on both sides.
Each exact record is identified by a single finite cylinder. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- Bi-infinite Boolean word indexed by integer grid times. -/
abbrev GridWord := ℤ → Bool

/-- Read a grid word with its origin shifted by an integer offset. -/
def translate (z : ℤ) (x : GridWord) : GridWord := fun t => x (t+z)
/-- Every integer translation preserves the grid-word law. -/
def stationaryGrid (P : Measure GridWord) := ∀ z : ℤ, MeasurePreserving (translate z) P P

/-- Grid words that change from false at index minus one to true at zero. -/
def ingress : Set GridWord := {x | x (-1)=false ∧ x 0=true}
/-- The grid word differs from its preceding value at the indicated index. -/
def changes (x : GridWord) (t : ℤ) := x (t-1) ≠ x t
/-- Index on the selected side of zero, starting at minus or plus one. -/
def sideTime (pre : Bool) (j : ℕ) : ℤ := if pre then -(j+1:ℤ) else (j+1:ℤ)
/-- A change of symbol at the selected offset before or after zero. -/
def hit (x : GridWord) (pre : Bool) (j : ℕ) := changes x (sideTime pre j)

theorem ingress_measurable : MeasurableSet ingress := by
  change MeasurableSet ((fun x : GridWord=>x (-1)) ⁻¹' ({false} : Set Bool) ∩
    (fun x : GridWord=>x 0) ⁻¹' ({true} : Set Bool))
  exact ((measurable_pi_apply (-1)) (measurableSet_singleton false)).inter
    ((measurable_pi_apply 0) (measurableSet_singleton true))

theorem changes_measurable (t : ℤ) : MeasurableSet {x : GridWord | changes x t} :=
  (measurableSet_eq_fun (measurable_pi_apply (t-1)) (measurable_pi_apply t)).compl

theorem ingress_change {x : GridWord} (hx : x ∈ ingress) : changes x 0 := by
  change x (-1)=false ∧ x 0=true at hx
  simp [changes, hx.1,hx.2]

theorem iterate_translate (pre : Bool) (n : ℕ) (x : GridWord) (t : ℤ) :
    (translate (if pre then -1 else 1))^[n] x t=x (t+ if pre then -(n:ℤ) else (n:ℤ)) := by
  induction n generalizing t with
  | zero => cases pre <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',translate,ih]
    cases pre <;> simp <;> congr 1 <;> omega

theorem recurrent_on_ingress (P : Measure GridWord) [IsFiniteMeasure P] (stat : stationaryGrid P)
    (pre : Bool) : ∀ᵐ x ∂P, x∈ingress → ∃ᶠ j in atTop, hit x pre j := by
  have A := (stat (if pre then -1 else 1)).conservative.ae_mem_imp_frequently_image_mem
    ingress_measurable.nullMeasurableSet
  filter_upwards [A] with x hx hx0
  rw [frequently_atTop]
  intro N
  obtain ⟨n,hn,hg⟩ := frequently_atTop.mp (hx hx0) (N+1)
  refine ⟨n-1,by omega,?_⟩
  have eq : n-1+1=n := by omega
  have hg' := ingress_change hg
  have e0 := iterate_translate pre n x 0
  have e1 := iterate_translate pre n x (-1)
  change (translate (if pre then -1 else 1))^[n] x (-1) ≠
    (translate (if pre then -1 else 1))^[n] x 0 at hg'
  rw [e0,e1] at hg'
  unfold hit changes sideTime
  have en : ((n-1:ℕ):ℤ)+1=n := by exact_mod_cast eq
  rw [en]
  cases pre <;> simpa [sub_eq_add_neg, add_comm] using hg'

/-- Exactly the first k hit locations, encoded as distance-minus-one.
No independence, renewal, or Markov premise is present. -/
def InitialHits (p : ℕ → Prop) (k : ℕ) (s : Finset ℕ) : Prop :=
  s.card=k ∧ (∀ j∈s,p j) ∧ ∀ j∈s,∀ i<j,p i→i∈s

theorem initial_hits_unique {p : ℕ → Prop} {k : ℕ} {s t : Finset ℕ}
    (hs : InitialHits p k s) (ht : InitialHits p k t) : s=t := by
  have ord : s⊆t ∨ t⊆s := by
    by_cases h : s⊆t
    · exact Or.inl h
    · have H : ∃ i∈s,i∉t := by
        by_contra hex
        apply h
        intro i hi
        by_contra hn
        exact hex ⟨i,hi,hn⟩
      obtain ⟨i,hi,hn⟩ := H
      right
      intro j hj
      have jlt : j < i := by
        by_contra nge
        have hij : i≤j := le_of_not_gt nge
        apply hn
        rcases hij.lt_or_eq with hij|eij
        · exact ht.2.2 j hj i hij (hs.2.1 _ hi)
        · rwa [eij]
      exact hs.2.2 i hi j jlt (ht.2.1 _ hj)
  rcases ord with h|h
  · exact Finset.eq_of_subset_of_card_le h (by rw [hs.1,ht.1])
  · exact (Finset.eq_of_subset_of_card_le h (by rw [hs.1,ht.1])).symm

theorem initial_hits_exist {p : ℕ → Prop} (inf : ∃ᶠ i in atTop, p i) (k : ℕ) :
    ∃ s,InitialHits p k s := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp [InitialHits]⟩
  | succ k ih =>
    obtain ⟨s,hs,vals,ini⟩:=ih
    obtain ⟨j,hj,hjp⟩ := frequently_atTop.mp inf (s.sup id+1)
    have ex : ∃ j,p j ∧ j∉s := ⟨j,hjp,fun jmem => by
      have q := Finset.le_sup (f:=id) jmem
      change j≤s.sup id at q
      omega⟩
    let a := Nat.find ex
    have ha := Nat.find_spec ex
    refine ⟨insert a s,Finset.card_insert_of_notMem ha.2 |>.trans (congrArg (·+1) hs),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ha.1
      · exact vals _ hj
    · intro j hj i ij pi
      rcases Finset.mem_insert.mp hj with rfl|hj
      · apply Finset.mem_insert_of_mem
        by_contra ni
        exact Nat.find_min ex ij ⟨pi,ni⟩
      · exact Finset.mem_insert_of_mem (ini _ hj _ ij pi)

/-- Pair of finite sets recording the change offsets on the two sides of an ingress. -/
abbrev RunRecord := Finset ℕ × Finset ℕ

/-- Ingress words whose prescribed initial changes on both sides give the supplied record. -/
def recordEvent (l r : ℕ) (v : RunRecord) : Set GridWord :=
  {x | x∈ingress ∧ InitialHits (hit x true) l v.1 ∧ InitialHits (hit x false) r v.2}

theorem hit_spec_measurable (pre : Bool) (k : ℕ) (s : Finset ℕ) :
    MeasurableSet {x : GridWord | InitialHits (hit x pre) k s} := by
  unfold InitialHits
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => changes_measurable _))
  · refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _=>?_))))
    by_cases h : i∈s
    · simp [h]
    · simp only [h,imp_false]
      exact (changes_measurable (sideTime pre i)).compl

theorem record_event_measurable (l r : ℕ) (v : RunRecord) :
    MeasurableSet (recordEvent l r v) :=
  ingress_measurable.inter
    ((hit_spec_measurable true l v.1).inter (hit_spec_measurable false r v.2))

theorem record_event_unique {l r : ℕ} {v w : RunRecord} {x : GridWord}
    (hv : x ∈ recordEvent l r v) (hw : x ∈ recordEvent l r w) : v=w :=
  Prod.ext (initial_hits_unique hv.2.1 hw.2.1) (initial_hits_unique hv.2.2 hw.2.2)

theorem record_event_exhaustion (P : Measure GridWord) [IsFiniteMeasure P] (stat : stationaryGrid P)
    (l r : ℕ) : (⋃ v : RunRecord,recordEvent l r v) =ᵐ[P] ingress := by
  filter_upwards [recurrent_on_ingress P stat true,recurrent_on_ingress P stat false] with x hL hR
  constructor
  · intro h
    obtain ⟨v,hv⟩:=Set.mem_iUnion.mp h
    exact hv.1
  · intro h
    obtain ⟨v,hv⟩:=initial_hits_exist (hL h) l
    obtain ⟨w,hw⟩:=initial_hits_exist (hR h) r
    exact Set.mem_iUnion.mpr ⟨(v,w),h,hv,hw⟩

/-- A literal finite set of grid indices determining every exact
nearest-run record atom. Distances differencing the ordered two lists
recovers all complete positive visit run lengths. -/
def indices (v : RunRecord) : Finset ℤ :=
  {-1,0} ∪
    ((Finset.range (v.1.sup id+1)).image (sideTime true) ∪
      ((Finset.range (v.1.sup id+1)).image (fun j=>sideTime true j-1))) ∪
    ((Finset.range (v.2.sup id+1)).image (sideTime false) ∪
      ((Finset.range (v.2.sup id+1)).image (fun j=>sideTime false j-1)))

theorem record_cylinder (l r : ℕ) (v : RunRecord) (x y : GridWord)
    (eq : ∀ t ∈ indices v, x t = y t) :
    x∈recordEvent l r v ↔ y∈recordEvent l r v := by
  have h0 : x∈ingress ↔ y∈ingress := by
    have em := eq (-1) (by simp [indices])
    have ep := eq 0 (by simp [indices])
    simp [ingress,em,ep]
  have hc (pre : Bool) (s : Finset ℕ) (k : ℕ)
      (hh : ∀ j≤s.sup id,hit x pre j ↔ hit y pre j) :
      InitialHits (hit x pre) k s ↔ InitialHits (hit y pre) k s := by
    have helper {f g : ℕ→Prop}
        (ee : ∀ j≤s.sup id,f j→g j) (ii : ∀ j≤s.sup id,g j→f j)
        (h : InitialHits f k s) : InitialHits g k s :=
      ⟨h.1,fun j hj=>ee j (Finset.le_sup (f:=id) hj) (h.2.1 _ hj),
        fun j hj i ij hgi=>h.2.2 j hj i ij (ii i (ij.le.trans (Finset.le_sup (f:=id) hj)) hgi)⟩
    exact ⟨helper (fun j h=>(hh j h).mp) (fun j h=>(hh j h).mpr),
      helper (fun j h=>(hh j h).mpr) (fun j h=>(hh j h).mp)⟩
  have lside := hc true v.1 l (by
    intro j hj
    have h : j∈Finset.range (v.1.sup id+1) := Finset.mem_range.mpr (by omega)
    have a := eq (sideTime true j) (by
      simp only [indices,Finset.mem_union]
      exact Or.inl (Or.inr (Or.inl (Finset.mem_image_of_mem _ h))))
    have b := eq (sideTime true j-1) (by
      simp only [indices,Finset.mem_union]
      exact Or.inl (Or.inr (Or.inr (Finset.mem_image_of_mem _ h))))
    simp [hit,changes,a,b])
  have rside := hc false v.2 r (by
    intro j hj
    have h : j∈Finset.range (v.2.sup id+1) := Finset.mem_range.mpr (by omega)
    have a := eq (sideTime false j) (by
      simp only [indices,Finset.mem_union]
      exact Or.inr (Or.inl (Finset.mem_image_of_mem _ h)))
    have b := eq (sideTime false j-1) (by
      simp only [indices,Finset.mem_union]
      exact Or.inr (Or.inr (Finset.mem_image_of_mem _ h)))
    simp [hit,changes,a,b])
  exact and_congr h0 (and_congr lside rside)

end
end U12B206
