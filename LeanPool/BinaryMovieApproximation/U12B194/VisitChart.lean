/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.ChartRotate
public import LeanPool.BinaryMovieApproximation.U12B172.CountChart

/-! Zero interior color switches is the true same-color support
of the completed visit, including every allowed microscopic repeat. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B164 U12B167 U12B169 U12B172
open A62U12.Path hiding flux
open scoped ENNReal
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (d : X → Bool)

/-- States on which the Boolean gate is true. -/
def localStates : Set X := {x | d x=true}

/-- Prior records whose labels are on the selected side, with no restriction on their real
components. -/
def priorStates (n : ℕ) : Set (Prior X n) :=
  univ.pi (fun _=>localStates d ×ˢ univ)

/-- Forget the inside-state subtype in a prior record, preserving its real components. -/
def priorIn {n : ℕ} (v : Prior (Inside d) n) : Prior X n :=
  fun i=>((v i).1.val,(v i).2)

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
theorem priorIn_meas {n : ℕ} : Measurable (priorIn d (n:=n)) := by
  exact Measurable.of_eval fun j=>(measurable_subtype_coe.comp (measurable_pi_apply j).fst).prodMk
    (measurable_pi_apply j).snd

omit [DecidableEq X] in
omit [Fintype X] in
theorem subtype_count [Finite X] : (Measure.count : Measure (Inside d)).map Subtype.val=
    (Measure.count : Measure X).restrict (localStates d) := by
  classical
  let := Fintype.ofFinite X
  ext S mS
  rw [Measure.map_apply measurable_subtype_coe mS,Measure.restrict_apply mS,
    Measure.count_apply (mS.preimage measurable_subtype_coe),
    Measure.count_apply (mS.inter ((localStates d).to_countable.measurableSet))]
  have eq : Subtype.val '' ((Subtype.val : Inside d→X) ⁻¹' S)=S∩localStates d := by
    ext y
    exact ⟨fun ⟨x,h,e⟩=>⟨e ▸ h,e ▸ x.property⟩,fun ⟨h,u⟩=>⟨⟨y,u⟩,h,rfl⟩⟩
  rw [←eq,Subtype.val_injective.encard_image]

omit [DecidableEq X] in
omit [Fintype X] in
theorem subtype_hold [Finite X] :
    (holdBase (X:=Inside d)).map (Prod.map Subtype.val (id : ℝ→ℝ))=
      (holdBase (X:=X)).restrict (localStates d ×ˢ univ) := by
  classical
  let := Fintype.ofFinite X
  unfold holdBase
  rw [←Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,subtype_count,
    Measure.map_id,Measure.restrict_prod_eq_prod_univ]

omit [Fintype X] in
omit [DecidableEq X] in
theorem prior_in_map [Finite X] (n : ℕ) :
    (priorRef (W:=Inside d) n).map (priorIn d)=
      (priorRef (W:=X) n).restrict (priorStates d n) := by
  let : Fintype X := Fintype.ofFinite X
  let g : Inside d×ℝ→X×ℝ := Prod.map Subtype.val id
  have mg : Measurable g := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hi : ∀ _ : Fin n,SigmaFinite ((holdBase (X:=Inside d)).map g) :=
    fun _=>by dsimp [g];rw [subtype_hold];infer_instance
  unfold priorRef priorStates
  rw [Measure.restrict_pi_pi]
  change (Measure.pi (fun _ : Fin n=>holdBase (X:=Inside d))).map
    (fun v i=>g (v i))=_
  rw [Measure.pi_map_pi (hμ:=hi) (fun _=>mg.aemeasurable)]
  simp_rw [g,subtype_hold]

omit [Fintype X] in
omit [DecidableEq X] in
theorem restricted_prior_product [Finite X] {n : ℕ} {F : Prior X n × ℝ → ℝ≥0∞}
    (mF : Measurable F) (vanish : ∀ p, p.1 ∉ priorStates d n → F p = 0) :
    (∫⁻ p, F p ∂(priorRef n).prod positiveTime) =
      ∫⁻ p, F (priorIn d p.1, p.2) ∂(priorRef n).prod positiveTime := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have h : MeasurableSet (priorStates d n : Set (Prior X n)) :=
    MeasurableSet.univ_pi fun _ =>
      ((localStates d).to_countable.measurableSet).prod MeasurableSet.univ
  have mh : MeasurableSet (priorStates d n ×ˢ (univ : Set ℝ)) := h.prod MeasurableSet.univ
  have e : (priorStates d n ×ˢ (univ : Set ℝ)).indicator F = F := by
    funext p
    by_cases hp : p.1 ∈ priorStates d n
    · exact
        Set.indicator_of_mem
          (show p ∈ priorStates d n ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩) _
    · have hq : p ∉ priorStates d n ×ˢ (univ : Set ℝ) := fun q => hp q.1
      rw [Set.indicator_of_notMem hq, vanish p hp]
  have ml : Measurable (Prod.map (priorIn d (n := n)) (id : ℝ → ℝ)) :=
    ((priorIn_meas d).comp measurable_fst).prodMk measurable_snd
  have em :
    ((priorRef n).prod positiveTime).restrict (priorStates d n ×ˢ univ) =
      ((priorRef n).prod positiveTime).map (Prod.map (priorIn d (n := n)) (id : ℝ → ℝ)) := by
    rw [← Measure.restrict_prod_eq_prod_univ, ← prior_in_map, ←
      Measure.map_prod_map _ _ (priorIn_meas d) measurable_id, Measure.map_id]
  change _ = ∫⁻ p, F (Prod.map (priorIn d (n := n)) id p) ∂(priorRef n).prod positiveTime
  rw [← lintegral_map mF ml, ← em, ← lintegral_indicator mh, e]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem chosen_monochrome {n : ℕ} {z : Trace X n} (hz : z ∈ accepted d 0) :
    ∀ i, d (z i).1=d (z 0).1 := by
  have sumzero : phases d z=0 := by simpa [accepted] using hz
  have step : ∀ i : Fin n, d (z i.castSucc).1=d (z i.succ).1 := by
    intro i
    by_contra diff
    have le : 1≤phases d z := by
      unfold phases
      simpa only [diff,ite_false] using
        (Finset.single_le_sum (fun (j : Fin n) _=>Nat.zero_le
          (if d (z j.castSucc).1=d (z j.succ).1 then 0 else 1)) (Finset.mem_univ i))
    omega
  exact Fin.induction rfl fun i ih=>(step i).symm.trans ih

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem mono_chosen {n : ℕ} {z : Trace X n} (hz : ∀ i, d (z i).1 = true) :
    z∈accepted d 0 := by
  simp [accepted,phases,hz]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem chart_gaps {n : ℕ} (x : X) (v : Prior X n) (r : ℝ) :
    nativeGaps (chronological x v r)=records v := by
  simp [nativeGaps,chronological,records]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem prior_gaps {n : ℕ} (v : Prior (Inside d) n) :
    records (priorIn d v)=(records v).map (fun p=>(p.1,(p.2:X))) := by
  simp [records,priorIn,List.map_ofFn,Function.comp_def]

end
end U12B194
