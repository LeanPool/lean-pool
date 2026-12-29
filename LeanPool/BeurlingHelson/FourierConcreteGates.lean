/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSmoothGate
public import LeanPool.BeurlingHelson.GroupCount

/-! # Finite families of concrete smoothing gates -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierConcreteGates
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates
open FourierSmoothGate FourierSmoothSelfCharge FourierMaskList
open scoped BigOperators

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The subsets of `Fin J` of cardinality at most `h`. -/
abbrev SmallSubsets (J h : ℕ) :=
    ↥(((Finset.univ : Finset (Fin J)).powerset).filter (fun A=>A.card≤h))

/-- Gate labels: a small index set, an optional partner index, a Boolean, and two mesh points. -/
abbrev GateLabel (J h : ℕ) (M δ : ℝ) :=
    SmallSubsets J h × Option (Fin J) × Bool × Fin (meshN M (smoothEps δ)+1) × Fin
        (meshN M (smoothEps δ)+1)

instance nonemptyGateLabel (J h : ℕ) (M δ : ℝ) : Nonempty (GateLabel J h M δ) :=
  ⟨⟨⟨∅,by simp⟩,none,false,0,0⟩⟩

theorem gateLabel_card (J h : ℕ) (M δ : ℝ) :
    Fintype.card (GateLabel J h M δ)≤((h+1)*(J+1)^h)*(J+1)*2*(meshN M (smoothEps δ)+1)^2 := by
  have hc := FourierGroupCount.bounded_subsets_count (Finset.univ : Finset (Fin J)) h
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  simp only [GateLabel,SmallSubsets,Fintype.card_prod,Fintype.card_coe,Fintype.card_option,
      Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ (h+1)*(J+1)^h*((J+1)*(2*((meshN M (smoothEps δ)+1)*(meshN M (smoothEps δ)+1)))) := by
      gcongr
    _ = _ := by ring

/-- The mask of the row chosen by `i`, or the constant mask one when `i` is `none`. -/
def chosenMask (L : List MaskRow) (i : Option (Fin L.length)) : ℝ→ℝ :=
  match i with
  | none => fun _=>1
  | some j => (L.get j).mask

/-- The base weight multiplied by the product of the row masks indexed by `A`. -/
def rawMask (base : ℝ → ℝ) (L : List MaskRow) (A : Finset (Fin L.length)) : ℝ→ℝ :=
  fun x=>base x * ∏ j∈A,(L.get j).mask x

theorem rawMask_bounds (base : ℝ → ℝ) (L : List MaskRow) (A : Finset (Fin L.length))
    (hb : unitBound base) (hL : ∀ i, unitBound (L.get i).mask) : unitBound (rawMask base L A) := by
  intro x
  unfold rawMask
  apply unitBound_mul base (fun x=>∏ j∈A,(L.get j).mask x) hb
  intro y
  refine ⟨Finset.prod_nonneg (fun i _=>(hL i y).1),?_⟩
  calc
    _ ≤ ∏ i∈A,(1:ℝ) := Finset.prod_le_prod₀ (fun i _=>(hL i y).1) (fun i _=>(hL i y).2)
    _ = 1 := by simp

theorem rawMask_measurable (base : ℝ → ℝ) (L : List MaskRow) (A : Finset (Fin L.length))
    (hb : Measurable base) (hL : ∀ i, Measurable (L.get i).mask) : Measurable (rawMask base L A) :=
        by
  unfold rawMask
  exact hb.mul (Finset.measurable_prod _ (fun i _=>hL i))

theorem chosenMask_bounds (L : List MaskRow) (i : Option (Fin L.length))
    (hL : ∀ i, unitBound (L.get i).mask) : unitBound (chosenMask L i) := by
  cases i
  · exact fun _=>by norm_num [chosenMask]
  · exact hL _

theorem chosenMask_measurable (L : List MaskRow) (i : Option (Fin L.length))
    (hL : ∀ i, Measurable (L.get i).mask) : Measurable (chosenMask L i) := by
  cases i
  · exact measurable_const
  · exact hL _

/-- The smooth gate on pairs determined by row `i` and the label `k`. -/
def concreteGate (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M : ℝ)
    (i : Fin L.length) (k : GateLabel L.length h M (m8delta M)) : ℝ×ℝ→ℝ :=
  smoothGate (rawMask base L k.1.val) (L.get i).mask (chosenMask L k.2.1) (m8delta M)
    (meshPoint _ k.2.2.2.1) (meshPoint _ k.2.2.2.2) k.2.2.1

theorem meshPoint_bounds (M δ : ℝ) (hM : 1 ≤ M) (hd : 0 < δ) (i : Fin (meshN M (smoothEps δ) + 1)) :
    0≤meshPoint _ i ∧ meshPoint _ i≤1 := by
  have he := smoothEps_pos δ hd
  have he1 := smoothEps_le_one δ hd
  have hh : 0<1600*M^2*(1-Real.log (smoothEps δ)) := by
    have hm : 0<M := by linarith
    have hlog := Real.log_nonpos he.le he1
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hm)) (by linarith)
  have hN : 0<(meshN M (smoothEps δ):ℝ) := hh.trans_le (Nat.le_ceil _)
  have hi : (i.val:ℝ)≤(meshN M (smoothEps δ):ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold meshPoint
  exact ⟨by positivity,(div_le_one hN).mpr hi⟩

omit [IsFiniteMeasure ν] in
theorem concreteGate_properties (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M γ η : ℝ)
    (hM : 1 ≤ M) (hb : unitBound base) (hbm : Measurable base)
    (hL : MaskListGood ν base M γ η L) (i : Fin L.length)
    (k : GateLabel L.length h M (m8delta M)) :
    Measurable (concreteGate base L h M i k) ∧
      (∀ xy,|concreteGate base L h M i k xy|≤rowResidual M (L.get i) xy) := by
  have hMp : 0<M := by linarith
  have hd : 0<m8delta M := by unfold m8delta; positivity
  have hm (j : Fin L.length) := (hL.each _ (List.get_mem L j)).cont.measurable
  have hu (j : Fin L.length) := (hL.each _ (List.get_mem L j)).bounds
  have hr := meshPoint_bounds M (m8delta M) hM hd k.2.2.2.1
  have hs := meshPoint_bounds M (m8delta M) hM hd k.2.2.2.2
  constructor
  · exact smoothGate_measurable _ _ _ _ _ _ _ (rawMask_measurable base L _ hbm hm) (hm i)
      (chosenMask_measurable L _ hm) (hu i) (chosenMask_bounds L _ hu) hd hr.1 hs.1
  · intro xy
    exact smoothGate_dominated _ _ _ _ _ _ _ (rawMask_bounds base L _ hb hu) (hu i)
      (chosenMask_bounds L _ hu) hd hr.1 hr.2 hs.1 xy

/-- The frequencies at which every concrete gate of row `i` has pair test of norm below `1/100`. -/
def gateOpen (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M : ℝ) (i : Fin L.length) : Set
    ℝ :=
  {t | ∀ k,‖pairTest ν θ t (concreteGate base L h M i k)‖<1/100}

/-- The complement of the union of the open gate sets, over all rows. -/
def concreteHit (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M : ℝ) : Set ℝ :=
  (⋃ i,gateOpen ν θ base L h M i)ᶜ

omit [IsFiniteMeasure ν] in
theorem concreteHit_iff_failure (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M x : ℝ) :
    x∈concreteHit ν θ base L h M ↔ ∀ i,∃ k,1/100≤‖pairTest ν θ x (concreteGate base L h M i k)‖ :=
        by
  change x∉(⋃ i,gateOpen ν θ base L h M i) ↔ _
  simp only [Set.mem_iUnion,not_exists,gateOpen,Set.mem_ofPred_eq,not_forall,not_lt]

theorem gateOpen_isOpen (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M γ η : ℝ)
    (hM : 1 ≤ M) (hb : unitBound base) (hbm : Measurable base)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1) (hL : MaskListGood ν base M γ η L)
        (i : Fin L.length) :
    IsOpen (gateOpen ν θ base L h M i) := by
  have hp (k : GateLabel L.length h M (m8delta M)) :=
    concreteGate_properties ν base L h M γ η hM hb hbm hL i k
  have hR := maskResidual_properties M _ (by linarith : 0<M)
    (hL.each _ (List.get_mem L i)).cont (hL.each _ (List.get_mem L i)).bounds
  simpa [gateOpen] using gate_set_open ν
      (Finset.univ : Finset (GateLabel L.length h M (m8delta M))) θ
    (concreteGate base L h M i) hθm hθ (fun k=>(hp k).1)
    (fun k xy=>((hp k).2 xy).trans ((hR.2 xy).2))

theorem concreteHit_closed (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M γ η : ℝ)
    (hM : 1 ≤ M) (hb : unitBound base) (hbm : Measurable base)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1) (hL : MaskListGood ν base M γ η L) :
    IsClosed (concreteHit ν θ base L h M) := by
  unfold concreteHit
  exact (isOpen_iUnion
      (fun i=>gateOpen_isOpen ν θ base L h M γ η hM hb hbm hθm hθ hL i)).isClosed_compl

theorem gateOpen_square (θ : ℝ → ℂ) (t : ℝ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ) (M γ η : ℝ)
    (A : SmallSubsets L.length h) (i j : Fin L.length) (r s : ℝ)
    {τ : Type*} [Fintype τ] (p : τ → ℝ) (shift : τ → ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hunit : ∀ x, ‖maskedFourier ν θ (fun _ => 1) x‖ = 1)
    (hb : unitBound base) (hbm : Measurable base) (hL : MaskListGood ν base M γ η L)
    (hUmean : ∀ y, witnessMean p shift y = (rawMask base L A.val y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : WeakMeasureCore.mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hU0 : rawMask base L A.val 0 = 1)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * m8delta M ≤ 1 / 50)
    (hi : t ∈ gateOpen ν θ base L h M i) (hj : t ∈ gateOpen ν θ base L h M j) :
    9/10 < ‖maskedFourier ν θ (fun x=>(rawMask base L A.val x *
      smoothPath (L.get i).mask (m8delta M) r x * smoothPath (L.get j).mask (m8delta M) s x:ℝ))
          t‖ := by
  have hm (k : Fin L.length) := (hL.each _ (List.get_mem L k)).cont.measurable
  have hu (k : Fin L.length) := (hL.each _ (List.get_mem L k)).bounds
  have hMp : 0<M := by linarith
  have hd : 0<m8delta M := by unfold m8delta; positivity
  apply smoothFullSquare_from_mesh ν θ t (rawMask base L A.val) (L.get i).mask (L.get j).mask p
      shift
    (m8delta M) M r s hM hν hθm hθ hunit
      (rawMask_measurable base L _ hbm hm) (hm i) (hm j)
      (rawMask_bounds base L _ hb hu) (hu i) (hu j) hUmean hp hp1 hweak hU0
      (hL.each _ (List.get_mem L i)).atzero (hL.each _ (List.get_mem L j)).atzero hd hr0 hr2 hs0
          hs2 hseam
  · intro a b
    exact (hi (A,some j,false,a,b)).le
  · intro a b
    exact (hj (A,some i,true,a,b)).le

theorem concrete_hit_level_zero_append {τ : Type*} [Fintype τ] [DecidableEq τ]
    (θ : ℝ → ℂ) (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c γ η : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : unitBound base)
    (hsup : ∀ v, ‖FourierMassDrop.rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q)
    (harg : ∀ y, FourierMassDrop.rawSignal ν θ base y =
        (‖FourierMassDrop.rawSignal ν θ base y‖ : ℂ) * FourierHitCover.phaseExp (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖FourierMassDrop.rawSignal ν θ base y‖)
    (L : List MaskRow) (h : ℕ) (hL : MaskListGood ν base M γ η L)
    (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (hhit : ∀ t ∈ S, s t ∈ concreteHit ν θ base L h M)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * Real.pi < FourierHitCover.phaseDefect q (s i - s j))
    (hSize : (20 : ℝ) ≤ (S.card : ℝ) * Real.exp (-(FourierJointSelector.jointC M (c / M) +
      FourierJointSelector.jointD M (8 * (Fintype.card (GateLabel L.length h M (m8delta M)) : ℝ)))
          * M)) :
    ∃ T : Finset τ, T.Nonempty ∧ T⊆S ∧ 20≤T.card ∧
      StrongEntropySelector.strongWeak ν (WeakSelectionCore.uniformOn T) (fun t=>χ (s t)) M
          ((c/M)^2) ∧
      let e : MaskRow := ⟨0,fun y=>‖witnessMean (WeakSelectionCore.uniformOn T) s y‖^2⟩
      MaskListGood ν base M γ η (L++[e]) ∧
      StrongEntropySelector.strongWeak ν (WeakVarianceCore.joint (WeakSelectionCore.uniformOn T)
        (fun _=>WeakSelectionCore.uniformOn T))
        (fun ij : τ×τ=>χ (s ij.2-s ij.1)) M (((c/M)^2)+((c/M)^2)) := by
  apply FourierAppend.actual_level_zero_append ν θ base q M c γ η hM hc hc1 hγ hν hθm hθ
    hBaseM hBase hsup hq harg hgood L hL (concreteGate base L h M)
    (fun i k=>(concreteGate_properties ν base L h M γ η hM hBase hBaseM hL i k).1)
    (fun i k=>(concreteGate_properties ν base L h M γ η hM hBase hBaseM hL i k).2) s S hS
  · exact fun t ht=>(concreteHit_iff_failure ν θ base L h M (s t)).mp (hhit t ht)
  · exact hsep
  · exact hSize

end FourierConcreteGates


end
end FourierBank
