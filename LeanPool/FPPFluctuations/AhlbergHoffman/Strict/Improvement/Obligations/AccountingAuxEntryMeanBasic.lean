/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxDefs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec

/-!
# Basic facts for `entryExit_mean`

Source: Part V, Section 7.2.

* the explicit forms of `entryTerm` and `exitTerm` once the crossings exist;
* the corner gauge `cornerGauge π i j`, the gauge of the `A`-road at its canonical crossing `(i,
j)`;
* the measurability of `entryTerm`, `exitTerm`, `cornerGauge`;
* `GridSpec`: the event that a grid crossing exists with its vertex and clock specification, which
holds almost surely
  on the divisible scales (`crossingVertex_spec`);
* the geometry of the windows of nominal levels around a cell used to apply the local cost bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

namespace AccountingAux

namespace EntryMean

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The corner gauge -/

/-- The gauge of the `A`-road on `ξ₂ = j` at its canonical crossing with the `B`-road on `ξ₁ = i`
(`0` if the crossing
is missing). -/
noncomputable def cornerGauge (π : RoadPair P g n) (i j : ℤ) (w : World π.U (Bool × ℤ)) : ℝ :=
  match gridCrossing π i j w with
  | some k => gaugeAt π (gridRoad g n 0 (false, j)) w (k.1 : ℝ)
  | none => 0

/-- The corner gauge difference `ψ_{A-top}(q_z) - ψ_{A-bot}(p_z)`. -/
noncomputable def cornerDiff (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (w : World π.U (Bool × ℤ)) : ℝ
:=
  cornerGauge π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) w -
    cornerGauge π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) w

/-! ### Explicit forms of the entry and exit terms -/

section Terms

variable (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (w : World π.U (Bool × ℤ))

theorem entryTerm_true {ℓ : Bool × ℤ} (hℓ : ℓ.1 = true) {p e : ℤ × ℤ}
    (hp : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) w = some p)
    (he : gridCrossing π ℓ.2 (z.2 - ((S / 2 : ℕ) : ℤ)) w = some e) :
    entryTerm π S z ℓ w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w) (p.1 :
      ℝ) (e.1 : ℝ) -
        gaugeAt π (gridRoad g n 0 ℓ) w (e.2 : ℝ) := by
  unfold entryTerm
  simp only [hℓ, ite_true, hp, he]

theorem entryTerm_false {ℓ : Bool × ℤ} (hℓ : ℓ.1 = false) {p e : ℤ × ℤ}
    (hp : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) w = some p)
    (he : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) ℓ.2 w = some e) :
    entryTerm π S z ℓ w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) w) (p.2 :
      ℝ) (e.2 : ℝ) -
        gaugeAt π (gridRoad g n 0 ℓ) w (e.1 : ℝ) := by
  unfold entryTerm
  simp only [hℓ, Bool.false_eq_true, ite_false, hp, he]

theorem exitTerm_true {ℓ' : Bool × ℤ} (hℓ : ℓ'.1 = true) {e q : ℤ × ℤ}
    (he : gridCrossing π ℓ'.2 (z.2 + ((S / 2 : ℕ) : ℤ)) w = some e)
    (hq : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) w = some q) :
    exitTerm π S z ℓ' w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) w) (e.1 :
      ℝ) (q.1 : ℝ) +
        gaugeAt π (gridRoad g n 0 ℓ') w (e.2 : ℝ) := by
  unfold exitTerm
  simp only [hℓ, ite_true, he, hq]

theorem exitTerm_false {ℓ' : Bool × ℤ} (hℓ : ℓ'.1 = false) {e q : ℤ × ℤ}
    (he : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) ℓ'.2 w = some e)
    (hq : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) w = some q) :
    exitTerm π S z ℓ' w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) w) (e.2 :
      ℝ) (q.2 : ℝ) +
        gaugeAt π (gridRoad g n 0 ℓ') w (e.1 : ℝ) := by
  unfold exitTerm
  simp only [hℓ, Bool.false_eq_true, ite_false, he, hq]

theorem cornerGauge_of_some {i j : ℤ} {k : ℤ × ℤ} (hk : gridCrossing π i j w = some k) :
    cornerGauge π i j w = gaugeAt π (gridRoad g n 0 (false, j)) w (k.1 : ℝ) := by
  unfold cornerGauge
  rw [hk]

end Terms

/-! ### Measurability -/

section Measurability

/-- Selecting by two random countable indices preserves measurability. -/
theorem measurable_select_opt2 {Ω : Type*} [MeasurableSpace Ω] {k₁ k₂ : Ω → Option (ℤ × ℤ)}
    (h₁ : ∀ v, MeasurableSet {x | k₁ x = v}) (h₂ : ∀ v, MeasurableSet {x | k₂ x = v})
    {F : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Ω → ℝ} (hF : ∀ a b, Measurable (F a b)) :
    Measurable (fun x => F (k₁ x) (k₂ x) x) := by
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hk₁ : Measurable k₁ := measurable_to_countable' h₁
  have hk₂ : Measurable k₂ := measurable_to_countable' h₂
  exact copyMeasurable_select (k := fun x => (k₁ x, k₂ x)) (hk₁.prodMk hk₂)
    (F := fun b x => F b.1 b.2 x) (fun b => hF b.1 b.2)

theorem measurable_select_opt1 {Ω : Type*} [MeasurableSpace Ω] {k₁ : Ω → Option (ℤ × ℤ)}
    (h₁ : ∀ v, MeasurableSet {x | k₁ x = v})
    {F : Option (ℤ × ℤ) → Ω → ℝ} (hF : ∀ a, Measurable (F a)) :
    Measurable (fun x => F (k₁ x) x) := by
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hk₁ : Measurable k₁ := measurable_to_countable' h₁
  exact copyMeasurable_select (k := k₁) hk₁ (F := F) hF

theorem measurableSet_gridCrossing_eq (π : RoadPair P g n) (i j : ℤ) (v : Option (ℤ × ℤ)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    MeasurableSet {x : World π.U (Bool × ℤ) | gridCrossing π i j x = v} :=
  measurableSet_crossingVertex_eq π _ _ _ v

theorem measurable_signedExcess (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (a b : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => signedExcess f.h n x.1 (copyWalk π c x) a b) := by
  let _ := worldMeasurableSpace π.U Λ
  have hr := copyMeasurable_walk π c
  by_cases hab : a ≤ b
  · simp only [signedExcess, hab, ite_true]
    exact copyMeasurable_forward f.h n measurable_fst hr measurable_const measurable_const
  · simp only [signedExcess, hab, ite_false]
    exact (copyMeasurable_forward f.h n measurable_fst hr measurable_const measurable_const).neg

theorem measurable_gaugeAt_const (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (u : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => gaugeAt π c x u) :=
  LinkMeasurableAux.gauge π c (u := fun _ => u) measurable_const

theorem measurable_cornerGauge (π : RoadPair P g n) (i j : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (cornerGauge π i j) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have := measurable_select_opt1 (k₁ := fun x : World π.U (Bool × ℤ) => gridCrossing π i j x)
    (measurableSet_gridCrossing_eq π i j)
    (F := fun a x => match a with
      | some k => gaugeAt π (gridRoad g n 0 (false, j)) x (k.1 : ℝ)
      | none => 0)
    (fun a => by
      rcases a with _ | k
      · exact measurable_const
      · exact measurable_gaugeAt_const π _ _)
  exact this

theorem measurable_entryTerm (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (entryTerm π S z ℓ) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  by_cases hℓ : ℓ.1 = true
  · have := measurable_select_opt2
      (k₁ := fun x : World π.U (Bool × ℤ) =>
        gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) x)
      (k₂ := fun x : World π.U (Bool × ℤ) => gridCrossing π ℓ.2 (z.2 - ((S / 2 : ℕ) : ℤ)) x)
      (measurableSet_gridCrossing_eq π _ _) (measurableSet_gridCrossing_eq π _ _)
      (F := fun a b x => match a, b with
        | some p, some e =>
            signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) x)
              (p.1 : ℝ) (e.1 : ℝ) - gaugeAt π (gridRoad g n 0 ℓ) x (e.2 : ℝ)
        | _, _ => 0)
      (fun a b => by
        rcases a with _ | p <;> rcases b with _ | e <;> first
          | exact measurable_const
          | exact (measurable_signedExcess π _ _ _).sub (measurable_gaugeAt_const π _ _))
    convert this using 1
    funext w
    unfold entryTerm
    simp only [hℓ, ite_true]
    rfl
  · have hℓ' : ℓ.1 = false := by simpa using hℓ
    have := measurable_select_opt2
      (k₁ := fun x : World π.U (Bool × ℤ) =>
        gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) x)
      (k₂ := fun x : World π.U (Bool × ℤ) => gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) ℓ.2 x)
      (measurableSet_gridCrossing_eq π _ _) (measurableSet_gridCrossing_eq π _ _)
      (F := fun a b x => match a, b with
        | some p, some e =>
            signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) x)
              (p.2 : ℝ) (e.2 : ℝ) - gaugeAt π (gridRoad g n 0 ℓ) x (e.1 : ℝ)
        | _, _ => 0)
      (fun a b => by
        rcases a with _ | p <;> rcases b with _ | e <;> first
          | exact measurable_const
          | exact (measurable_signedExcess π _ _ _).sub (measurable_gaugeAt_const π _ _))
    convert this using 1
    funext w
    unfold entryTerm
    simp only [hℓ', Bool.false_eq_true, ite_false]
    rfl

theorem measurable_exitTerm (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (ℓ' : Bool × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (exitTerm π S z ℓ') := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  by_cases hℓ : ℓ'.1 = true
  · have := measurable_select_opt2
      (k₁ := fun x : World π.U (Bool × ℤ) => gridCrossing π ℓ'.2 (z.2 + ((S / 2 : ℕ) : ℤ)) x)
      (k₂ := fun x : World π.U (Bool × ℤ) =>
        gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) x)
      (measurableSet_gridCrossing_eq π _ _) (measurableSet_gridCrossing_eq π _ _)
      (F := fun a b x => match a, b with
        | some e, some q =>
            signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) x)
              (e.1 : ℝ) (q.1 : ℝ) + gaugeAt π (gridRoad g n 0 ℓ') x (e.2 : ℝ)
        | _, _ => 0)
      (fun a b => by
        rcases a with _ | p <;> rcases b with _ | e <;> first
          | exact measurable_const
          | exact (measurable_signedExcess π _ _ _).add (measurable_gaugeAt_const π _ _))
    convert this using 1
    funext w
    unfold exitTerm
    simp only [hℓ, ite_true]
    rfl
  · have hℓ' : ℓ'.1 = false := by simpa using hℓ
    have := measurable_select_opt2
      (k₁ := fun x : World π.U (Bool × ℤ) => gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) ℓ'.2 x)
      (k₂ := fun x : World π.U (Bool × ℤ) =>
        gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) x)
      (measurableSet_gridCrossing_eq π _ _) (measurableSet_gridCrossing_eq π _ _)
      (F := fun a b x => match a, b with
        | some e, some q =>
            signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) x)
              (e.2 : ℝ) (q.2 : ℝ) + gaugeAt π (gridRoad g n 0 ℓ') x (e.1 : ℝ)
        | _, _ => 0)
      (fun a b => by
        rcases a with _ | p <;> rcases b with _ | e <;> first
          | exact measurable_const
          | exact (measurable_signedExcess π _ _ _).add (measurable_gaugeAt_const π _ _))
    convert this using 1
    funext w
    unfold exitTerm
    simp only [hℓ', Bool.false_eq_true, ite_false]
    rfl

end Measurability

/-! ### The specification of a grid crossing -/

/-- The canonical crossing `(i, j)` exists, the two copies pass through one vertex there, and their
clocks are within
`6 r` of the nominal parameters (`r = s / 1000`). -/
def GridSpec (π : RoadPair P g n) (i j : ℤ) (w : World π.U (Bool × ℤ)) : Prop :=
  ∃ a b : ℤ, gridCrossing π i j w = some (a, b) ∧
    (copyWalk π (gridRoad g n 0 (true, i)) w).val.1 b =
        (copyWalk π (gridRoad g n 0 (false, j)) w).val.1
    a ∧
    |(copyWalk π (gridRoad g n 0 (false, j)) w).val.2 a - (i : ℝ)| ≤ 6 * ((g.s : ℝ) / 1000) ∧
    |(copyWalk π (gridRoad g n 0 (true, i)) w).val.2 b - (j : ℝ)| ≤ 6 * ((g.s : ℝ) / 1000)

/-- Almost surely every grid crossing satisfies `GridSpec` (`crossingVertex_spec`). -/
theorem ae_gridSpec (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (hN : ∀ (cA cB : RoadCopy (Bool × ℤ)) (o : Plane), cA.isB = false → cB.isB = true →
      (∃ t : ℝ, copyNominal g n cA t = o) → (∃ t : ℝ, copyNominal g n cB t = o) →
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ kA kB : ℤ,
        crossingVertex π cA cB o x = some (kA, kB) ∧
        (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
        |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
        |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000))
    (i j : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), GridSpec π i j w := by
  have h := hN (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
    ((i : ℝ) • directionA g + (j : ℝ) • directionB g) (by simp [gridRoad]) (by simp [gridRoad])
    ⟨i, by rw [GridCornerPotentialMeanAux.copyNominal_gridRoad_false hb]⟩
    ⟨j, by rw [GridCornerPotentialMeanAux.copyNominal_gridRoad_true ha]⟩
  filter_upwards [h] with x hx
  obtain ⟨kA, kB, hcv, hv, hA, hB⟩ := hx
  rw [GridCornerPotentialMeanAux.copyParameterAt_gridRoad_false hb] at hA
  rw [GridCornerPotentialMeanAux.copyParameterAt_gridRoad_true ha] at hB
  exact ⟨kA, kB, hcv, hv, hA, hB⟩

/-! ### Windows of nominal levels about a cell -/

/-- The `(A, B)`-coordinate sup norm of the nominal point of a grid road about the cell center. -/
noncomputable def centerPt (g : RoadGeometry f) (z : ℤ × ℤ) : Plane :=
  (z.1 : ℝ) • directionA g + (z.2 : ℝ) • directionB g

/-- The lower end of the window of nominal levels of a copy: its longitudinal coordinate of the cell
minus `h + 1`.
-/
noncomputable def winLo (z : ℤ × ℤ) (h : ℤ) {Λ : Type} (c : RoadCopy Λ) : ℝ :=
  (longitudinal c.isB z : ℝ) - (h : ℝ) - 1

/-- The upper end of the window of nominal levels of a copy: its longitudinal coordinate of the cell
plus `h + 1`.
-/
noncomputable def winHi (z : ℤ × ℤ) (h : ℤ) {Λ : Type} (c : RoadCopy Λ) : ℝ :=
  (longitudinal c.isB z : ℝ) + (h : ℝ) + 1

theorem coord_add (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x + y) i = abCoord g x i + abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem abCoord_AB (g : RoadGeometry f) (c₁ c₂ : ℝ) (i : Fin 2) :
    abCoord g (c₁ • directionA g + c₂ • directionB g) i = ![c₁, c₂] i := by
  rw [coord_add, CommonPointExistsAux.coord_smul, CommonPointExistsAux.coord_smul,
    CommonPointExistsAux.coord_A, CommonPointExistsAux.coord_B]
  fin_cases i <;> simp

theorem six_r_le_one (g : RoadGeometry f) : 6 * ((g.s : ℝ) / 1000) ≤ 1 := by
  have := CommonPointExistsAux.s_lt' g
  linarith

/-- An occurrence whose clock is within `6 r` of an integer level inside the longitudinal range lies
in the window.
-/
theorem occ_mem_window (g : RoadGeometry f) (z : ℤ × ℤ) (h : ℤ) {Λ : Type} (c : RoadCopy Λ) {t : ℝ}
{i : ℤ}
    (hr : |t - (i : ℝ)| ≤ 6 * ((g.s : ℝ) / 1000))
    (hi : |(i : ℝ) - (longitudinal c.isB z : ℝ)| ≤ (h : ℝ)) :
    winLo z h c ≤ t ∧ t ≤ winHi z h c := by
  have h1 := six_r_le_one g
  have h2 := abs_le.1 hr
  have h3 := abs_le.1 hi
  unfold winLo winHi
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Along a grid road whose transverse coordinate is within `h + 1` of the cell, the window of
nominal levels stays
within `h + 1` of the cell center. -/
theorem nominal_norm_le {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (z : ℤ × ℤ) (h : ℤ) (ℓ'' : Bool × ℤ)
    (hℓ : |(ℓ''.2 : ℝ) - (transverse ℓ''.1 z : ℝ)| ≤ (h : ℝ) + 1) (t : ℝ)
    (ht : t ∈ Icc (winLo z h (gridRoad g n 0 ℓ'')) (winHi z h (gridRoad g n 0 ℓ''))) :
    ‖abCoord g (copyNominal g n (gridRoad g n 0 ℓ'') t - centerPt g z)‖ ≤ (h : ℝ) + 1 := by
  have hh : (0 : ℝ) ≤ (h : ℝ) + 1 := by
    have := (abs_nonneg _).trans hℓ
    exact this
  rcases ℓ'' with ⟨bb, k⟩
  have hisB : (gridRoad g n 0 (bb, k)).isB = bb := by cases bb <;> simp [gridRoad]
  unfold winLo winHi at ht
  rw [hisB] at ht
  cases bb
  · rw [GridCornerPotentialMeanAux.copyNominal_gridRoad_false hb k t]
    have hv : t • directionA g + (k : ℝ) • directionB g - centerPt g z =
        (t - (z.1 : ℝ)) • directionA g + ((k : ℝ) - (z.2 : ℝ)) • directionB g := by
      unfold centerPt
      module
    rw [hv]
    refine (pi_norm_le_iff_of_nonneg hh).2 fun i => ?_
    rw [abCoord_AB, Real.norm_eq_abs]
    simp only [longitudinal, transverse, Bool.cond_false] at ht hℓ
    obtain ⟨ht1, ht2⟩ := ht
    fin_cases i
    · change |t - (z.1 : ℝ)| ≤ (h : ℝ) + 1
      rw [abs_le]
      constructor <;> linarith
    · change |(k : ℝ) - (z.2 : ℝ)| ≤ (h : ℝ) + 1
      exact hℓ
  · rw [GridCornerPotentialMeanAux.copyNominal_gridRoad_true ha k t]
    have hv : (k : ℝ) • directionA g + t • directionB g - centerPt g z =
        ((k : ℝ) - (z.1 : ℝ)) • directionA g + (t - (z.2 : ℝ)) • directionB g := by
      unfold centerPt
      module
    rw [hv]
    refine (pi_norm_le_iff_of_nonneg hh).2 fun i => ?_
    rw [abCoord_AB, Real.norm_eq_abs]
    simp only [longitudinal, transverse, Bool.cond_true] at ht hℓ
    obtain ⟨ht1, ht2⟩ := ht
    fin_cases i
    · change |(k : ℝ) - (z.1 : ℝ)| ≤ (h : ℝ) + 1
      exact hℓ
    · change |t - (z.2 : ℝ)| ≤ (h : ℝ) + 1
      rw [abs_le]
      constructor <;> linarith


end EntryMean

end AccountingAux

end AhlbergHoffman.Strict.Improvement
