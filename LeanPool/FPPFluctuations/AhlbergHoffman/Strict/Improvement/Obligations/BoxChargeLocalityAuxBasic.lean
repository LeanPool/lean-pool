/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux

/-!
# Helpers for `boxCharge_locality`: pointwise locality of the box excess

Source: Part V, Section 7.1 ("The box cost reads inputs in `z + [-S/2-2-r₀, S/2+2+r₀]²`").

All statements are deterministic (for every world, not almost surely):

* `AgreeIn I w w'`: the worlds agree at every input located in `I` (physical weights and private
weight copies at the
  midpoint of their edge, private array entries at their location). `agreeIn_merge` : two merges of
  `x` and `y` along
  regions that coincide on `J` agree in `J`.
* `copyWalk_record_eq_of_agree`: the record of a copy walk over a window of levels depends only on
the inputs located in
  the radius-eleven tube of the copy (`AdmissibleRoad.locality`).
* `window_reindex`: equal records over a window give two shifts carrying the occurrences of the
window onto each other.
* `crossSearch` is the search of `crossingVertex`; `crossSearch_vertex_eq` says that the vertex it
selects is the same
  for walks reindexed on the windows of clocks within `6r` of the crossing parameters.
* `restrictedPassage_congr`: the restricted passage time depends only on the weights of the edges of
the box.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.R415.P1

namespace AhlbergHoffman.Strict.Improvement.BoxChargeLocality

/-! ### Agreement of worlds on a region -/

section Agree

variable {U : PrivateField} {Λ : Type}

/-- Two worlds agree at every input located in `I`: the physical weight and the private weight copy
of every label at
an edge with midpoint in `I`, and the entries of every private array at a location in `I`. -/
def AgreeIn (I : Set Plane) (w w' : World U Λ) : Prop :=
  (∀ e : Edge, edgeMidpoint e ∈ I → w.1 e = w'.1 e) ∧
  (∀ (ℓ : Λ) (e : Edge), edgeMidpoint e ∈ I → (w.2 ℓ).2 e = (w'.2 ℓ).2 e) ∧
  (∀ (ℓ : Λ) (i : U.Index), U.location i ∈ I → (w.2 ℓ).1 i = (w'.2 ℓ).1 i)

theorem AgreeIn.mono {I J : Set Plane} (h : I ⊆ J) {w w' : World U Λ} (hw : AgreeIn J w w') :
    AgreeIn I w w' :=
  ⟨fun e he => hw.1 e (h he), fun ℓ e he => hw.2.1 ℓ e (h he), fun ℓ i hi => hw.2.2 ℓ i (h hi)⟩

/-- Two merges of `x` and `y` along regions with the same trace on `J` agree in `J`. -/
theorem agreeIn_merge {I₁ I₂ J : Set Plane} (hJ : ∀ u ∈ J, (u ∈ I₁ ↔ u ∈ I₂)) (x y : World U Λ) :
    AgreeIn J (mergeWorld I₁ x y) (mergeWorld I₂ x y) := by
  refine ⟨fun e he => ?_, fun ℓ e he => ?_, fun ℓ i hi => ?_⟩
  · simp only [mergeWorld]
    by_cases h1 : edgeMidpoint e ∈ I₁
    · have h2 := (hJ _ he).mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : edgeMidpoint e ∉ I₂ := fun h => h1 ((hJ _ he).mpr h)
      simp only [h1, h2, ↓reduceIte]
  · simp only [mergeWorld]
    by_cases h1 : edgeMidpoint e ∈ I₁
    · have h2 := (hJ _ he).mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : edgeMidpoint e ∉ I₂ := fun h => h1 ((hJ _ he).mpr h)
      simp only [h1, h2, ↓reduceIte]
  · simp only [mergeWorld]
    by_cases h1 : U.location i ∈ I₁
    · have h2 := (hJ _ hi).mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : U.location i ∉ I₂ := fun h => h1 ((hJ _ hi).mpr h)
      simp only [h1, h2, ↓reduceIte]

end Agree

/-! ### Locality of the record of a copy walk -/

section Record

variable {μ : PlaneNorm} {f : FlatFace μ} {P : Measure Config} [IsProbabilityMeasure P]

/-- The record of a copy walk over a level window depends only on the inputs located in the
radius-eleven tube of
the copy over that window (`AdmissibleRoad.locality`; `n ≥ K_lat`). -/
theorem copyWalk_record_eq_of_agree {g : RoadGeometry f} {n : ℕ+} (hn : latticeConstant g ≤ (n : ℝ))
    (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) {A B : ℝ} (hAB : A ≤ B) {w w' : World π.U Λ}
    (h : AgreeIn (CopyWindowLocal.copyTube g n c A B) w w') :
    roadRecord (copyWalk π c w) A B hAB = roadRecord (copyWalk π c w') A B hAB := by
  have hω : ∀ e ∈ CopyWindowLocal.nomEdges n g.frame (copyDirection g c) A B,
      (mixConfig (stripEdges g n (copyDirection g c) c.shift) w.1 (w.2 c.label).2 ∘
          Bridge.edgeShift c.shift) e =
        (mixConfig (stripEdges g n (copyDirection g c) c.shift) w'.1 (w'.2 c.label).2 ∘
          Bridge.edgeShift c.shift) e := by
    intro e he
    have hmid := CopyWindowLocal.edgeMidpoint_edgeShift_mem g n hn c A B he
    simp only [Function.comp_apply, mixConfig]
    split_ifs
    · exact h.1 _ hmid
    · exact h.2.1 _ _ hmid
  have hu : ∀ i : π.U.Index,
      (1 / (n : ℝ)) • π.U.location i ∈ CopyWindowLocal.nomTube g.frame (copyDirection g c) A B →
      ((w.2 c.label).1 ∘ π.U.shift c.shift) i = ((w'.2 c.label).1 ∘ π.U.shift c.shift) i := by
    intro i hi
    obtain ⟨t, ht, hnorm⟩ := hi
    have hmem : π.U.location (π.U.shift c.shift i) ∈ CopyWindowLocal.copyTube g n c A B := by
      refine ⟨t, ht, ?_⟩
      have hvec : (1 / (n : ℝ)) • π.U.location (π.U.shift c.shift i) - copyNominal g n c t =
          (1 / (n : ℝ)) • π.U.location i - t • copyDirection g c := by
        rw [π.U.location_shift]
        simp only [copyNominal, smul_add]
        abel
      rw [hvec]
      linarith
    exact h.2.2 _ _ hmem
  have hex : ∃ R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U,
      R.rule = cond c.isB π.roadB.rule π.roadA.rule := by
    rcases c with ⟨isB, shift, label⟩
    cases isB
    · exact ⟨π.roadA, rfl⟩
    · exact ⟨π.roadB, rfl⟩
  obtain ⟨R, hR⟩ := hex
  have hρ := CopyWindowLocal.roadRecord_eq_of_inputs R hAB
    (mixConfig (stripEdges g n (copyDirection g c) c.shift) w.1 (w.2 c.label).2 ∘
        Bridge.edgeShift c.shift, (w.2 c.label).1 ∘ π.U.shift c.shift)
    (mixConfig (stripEdges g n (copyDirection g c) c.shift) w'.1 (w'.2 c.label).2 ∘
        Bridge.edgeShift c.shift, (w'.2 c.label).1 ∘ π.U.shift c.shift) hω hu
  simp only [copyWalk, ← hR]
  change roadRecord (translateRoad _ c.shift) A B hAB = roadRecord (translateRoad _ c.shift) A B hAB
  rw [roadRecord_translate, roadRecord_translate, hρ]

end Record

/-! ### Reindexing walks with equal records -/

/-- Vertices and clock of the occurrences with clock in the window `[A, B]` are carried by the shift
of a
`WindowAgree`. -/
theorem windowAgree_reindex {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : CopyWindowLocal.WindowAgree p q ω ω' A B κ) {k : ℤ} (hA : A ≤ p.val.2 k) (hB : p.val.2 k ≤
        B) :
    q.val.1 (k + κ) = p.val.1 k ∧ q.val.2 ((k + κ : ℤ) : ℝ) = p.val.2 k := by
  have h1 : cutParameter p A ≤ (k : ℝ) := (cutParameter_le_iff p A k).mpr hA
  have h2 : (k : ℝ) ≤ lastParameter p B := (le_lastParameter_iff p B k).mpr hB
  refine ⟨h.vertex k (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
  · exact (Int.floor_mono h1).trans_eq (Int.floor_intCast k)
  · exact (Int.ceil_intCast k).symm.le.trans (Int.ceil_mono h2)
  · have := h.clock (k : ℝ) ⟨h1, h2⟩
    rw [Int.cast_add]
    exact this

/-- Walks with equal records over a window `[A, B]` of levels are reindexings of each other on the
occurrences whose
clock lies in the window, by a shift `κ` and its inverse `κ'`. -/
theorem window_reindex {p q : ParametrizedWalk} {A B : ℝ} (hAB : A < B)
    (h : roadRecord p A B hAB.le = roadRecord q A B hAB.le) :
    ∃ κ κ' : ℤ, κ + κ' = 0 ∧
      (∀ k : ℤ, A ≤ p.val.2 k → p.val.2 k ≤ B →
        q.val.1 (k + κ) = p.val.1 k ∧ q.val.2 ((k + κ : ℤ) : ℝ) = p.val.2 k) ∧
      (∀ k : ℤ, A ≤ q.val.2 k → q.val.2 k ≤ B →
        p.val.1 (k + κ') = q.val.1 k ∧ p.val.2 ((k + κ' : ℤ) : ℝ) = q.val.2 k) := by
  obtain ⟨κ, hκ⟩ := CopyWindowLocal.windowAgree_of_record_eq (ω := fun _ => (0 : ℝ≥0))
    (ω' := fun _ => (0 : ℝ≥0)) hAB h (fun _ _ => rfl)
  exact ⟨κ, -κ, by omega, fun k hA hB => windowAgree_reindex hκ hA hB,
    fun k hA hB => windowAgree_reindex hκ.symm hA hB⟩

/-! ### The search of the canonical vertex -/

/-- The condition on the occurrence index `kA` of the `A`-walk in the search of `crossingVertex`:
its clock is within
`R` of `tA` and its vertex is a vertex occurrence of the `B`-walk with clock within `R` of `tB`. -/
def crossOkA (pA pB : ParametrizedWalk) (tA tB R : ℝ) (kA : ℤ) : Prop :=
  |pA.val.2 kA - tA| ≤ R ∧ ∃ kB : ℤ, pB.val.1 kB = pA.val.1 kA ∧ |pB.val.2 kB - tB| ≤ R

open Classical in
/-- The search of `crossingVertex` on two walks. -/
noncomputable def crossSearch (pA pB : ParametrizedWalk) (tA tB R : ℝ) : Option (ℤ × ℤ) :=
  if ∃ kA, crossOkA pA pB tA tB R kA then
    some (sInf {k | crossOkA pA pB tA tB R k},
      sInf {k | pB.val.1 k = pA.val.1 (sInf {k | crossOkA pA pB tA tB R k}) ∧ |pB.val.2 k - tB| ≤
          R})
  else none

variable {μ : PlaneNorm} {f : FlatFace μ} {P : Measure Config} [IsProbabilityMeasure P]
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem crossingVertex_eq_crossSearch (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    (x : World π.U Λ) :
    crossingVertex π cA cB o x =
      crossSearch (copyWalk π cA x) (copyWalk π cB x) (copyParameterAt g n cA o)
        (copyParameterAt g n cB o) (6 * ((g.s : ℝ) / 1000)) := rfl

/-- Walks reindexed on the windows of clocks within `R` of the crossing parameters have the same
selected vertex of
the `A`-walk in the search. -/
theorem crossSearch_vertex_eq {p p' q q' : ParametrizedWalk} {tA tB R : ℝ} {κ κ' ν ν' : ℤ}
    (hp : ∀ k : ℤ, |p.val.2 k - tA| ≤ R →
      p'.val.1 (k + κ) = p.val.1 k ∧ p'.val.2 ((k + κ : ℤ) : ℝ) = p.val.2 k)
    (hp' : ∀ k : ℤ, |p'.val.2 k - tA| ≤ R →
      p.val.1 (k + κ') = p'.val.1 k ∧ p.val.2 ((k + κ' : ℤ) : ℝ) = p'.val.2 k)
    (hq : ∀ k : ℤ, |q.val.2 k - tB| ≤ R →
      q'.val.1 (k + ν) = q.val.1 k ∧ q'.val.2 ((k + ν : ℤ) : ℝ) = q.val.2 k)
    (hq' : ∀ k : ℤ, |q'.val.2 k - tB| ≤ R →
      q.val.1 (k + ν') = q'.val.1 k ∧ q.val.2 ((k + ν' : ℤ) : ℝ) = q'.val.2 k)
    (hκ : κ + κ' = 0) :
    (crossSearch p' q' tA tB R).map (fun k => p'.val.1 k.1) =
      (crossSearch p q tA tB R).map (fun k => p.val.1 k.1) := by
  classical
  have E1 : ∀ k : ℤ, crossOkA p q tA tB R k → crossOkA p' q' tA tB R (k + κ) := by
    rintro k ⟨hk, kB, hv, hc⟩
    obtain ⟨h1, h2⟩ := hp k hk
    obtain ⟨h3, h4⟩ := hq kB hc
    refine ⟨by rw [h2]; exact hk, kB + ν, ?_, ?_⟩
    · rw [h3, hv, h1]
    · rw [h4]; exact hc
  have E2 : ∀ k : ℤ, crossOkA p' q' tA tB R k → crossOkA p q tA tB R (k + κ') := by
    rintro k ⟨hk, kB, hv, hc⟩
    obtain ⟨h1, h2⟩ := hp' k hk
    obtain ⟨h3, h4⟩ := hq' kB hc
    refine ⟨by rw [h2]; exact hk, kB + ν', ?_, ?_⟩
    · rw [h3, hv, h1]
    · rw [h4]; exact hc
  have hbdd : BddBelow {k | crossOkA p q tA tB R k} :=
    ((CrossingVertexSpecAux.finite_window p tA R).subset
      (t := {k | crossOkA p q tA tB R k}) fun _ h => h.1).bddBelow
  by_cases hex : ∃ k, crossOkA p q tA tB R k
  · have hne : {k | crossOkA p q tA tB R k}.Nonempty := hex
    have ha := Int.csInf_mem hne hbdd
    have hex' : ∃ k, crossOkA p' q' tA tB R k := ⟨_, E1 _ ha⟩
    have hleast : sInf {k | crossOkA p' q' tA tB R k} = sInf {k | crossOkA p q tA tB R k} + κ := by
      refine IsLeast.csInf_eq ⟨E1 _ ha, fun k hk => ?_⟩
      have := csInf_le hbdd (E2 k hk)
      omega
    unfold crossSearch
    simp only [hex, hex', ↓reduceIte, Option.map_some]
    rw [hleast]
    exact congrArg some (hp _ ha.1).1
  · have hex' : ¬ ∃ k, crossOkA p' q' tA tB R k := by
      rintro ⟨k, hk⟩
      exact hex ⟨_, E2 k hk⟩
    unfold crossSearch
    simp only [hex, hex', ↓reduceIte, Option.map_none]

/-! ### The restricted passage time -/

theorem restrictedPassage_congr {ω ω' : Config} {E : Set Edge} (h : ∀ e ∈ E, ω e = ω' e)
    (a b : ℤ × ℤ) : restrictedPassage ω E a b = restrictedPassage ω' E a b := by
  unfold restrictedPassage
  refine iInf_congr fun γ => iInf_congr fun hγ => ?_
  have : walkCost ω γ = walkCost ω' γ := by
    unfold walkCost
    rw [List.map_congr_left fun d hd => h _ (hγ d hd)]
  rw [this]

end AhlbergHoffman.Strict.Improvement.BoxChargeLocality
