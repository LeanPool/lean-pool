/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzziExhaustWindow
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzgCadlagUpper

/-! Supports the binary-movie formalization, beginning with `eventTV`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
open A62U12.Flow A62U12.Palm A62U12.Physical
/-- Discrete register measurable structure used in the upper approximation estimate. -/
local instance spaceUpper (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesUpper (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
/-- Supremum of absolute event-mass discrepancies over measurable events. -/
def eventTV {X : Type*} [MeasurableSpace X] (P Q : Measure X) : ℝ≥0∞ :=
  ⨆ E : {s : Set X // MeasurableSet s},max (P E.val-Q E.val) (Q E.val-P E.val)
theorem eventTV_le {X : Type*} [MeasurableSpace X] (P Q : Measure X) (ε : ℝ≥0∞) :
    eventTV P Q≤ε ↔ ∀ E,MeasurableSet E → P E≤Q E+ε ∧ Q E≤P E+ε := by
  unfold eventTV;rw [iSup_le_iff];simp only [max_le_iff,tsub_le_iff_right,add_comm ε]
  constructor
  · intro h E mE;exact h ⟨E,mE⟩
  · intro h E;exact h E.val E.property
theorem translated_ideal (k c hc d W) :
    (idealFilm k c hc).map (readWindow id d W)=(idealFilm k c hc).map (restrictFilm W) := by
  have e : readWindow id d W=restrictFilm W ∘ slide d := rfl
  rw [e,←Measure.map_map (restrict_meas _) (slide_meas _),ideal_stationary]
theorem translated_native {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (H : Measure (RegularPath S)) (hH : ∀ d, H.map (timeShift d) = H) (b : S → Bool) (d W : ℝ) :
    H.map (readWindow b d W ∘ Subtype.val)=H.map (readWindow b 0 W ∘ Subtype.val) := by
  classical
  let := Fintype.ofFinite S
  have eq : (readWindow b 0 W ∘ Subtype.val) ∘ timeShift d=readWindow b d W ∘ Subtype.val := by
    funext f t;simp [timeShift,translatePath,readWindow]
  rw [←eq,←Measure.map_map ((readWindow_meas ..).comp measurable_subtypeVal) (timeShift_meas _),hH]
theorem physical_to_physical (k : ℕ) (c W : ℝ) (hc : Real.log (3 / 2) ≤ c) (hW : 0 ≤ W) :
    ∃ F : ℝ,
      ∃ K : ℕ,
        1 ≤ F ∧
          ∀ ε : ℝ,
            0 < ε →
              ε ≤ 1 →
                ∃ J : ℕ,
                  (2 : ℝ) ^ J ≤ 2 * F / ε ∧
                    let B := 2 ^ (4 * J)
                    ∃ G : ∀ i, Guarantees B J ((s2 k c hc) i).D ((s2 k c hc) i).g (minMass k),
                      let A := wordMachine k (s2 k c hc) J B (minMass_pos k) G (s2_cal k c hc)
                      (∑ x, rho A x) = 1 ∧
                        (∑ x, ∑ y, flow A x y) ≤ (1 + coeff k (s2 k c hc)) * (2 * F / ε) ∧
                          entropy A ≤
                              (Real.log 2 * coeff k (s2 k c hc) +
                                  3 * ((25 + 3 * (K : ℝ)) * Real.log 2)) *
                                (2 * F / ε) ∧
                            (∀ x, (∑ y, physical A x y) ≤ 4 * (2 * F / ε) ^ 2) ∧
                              let _ : MeasurableSpace (Site A) := ⊤
                              let _ : MeasurableSingletonClass (Site A) := ⟨fun _ => trivial⟩
                              ∃ H : Measure (RegularPath (Site A)),
                                IsProbabilityMeasure H ∧
                                  (∀ nm,
                                      hiddenLaw (physicalSkeleton A nm) (H.map Subtype.val)) ∧
                                    (∀ d, H.map (timeShift d) = H) ∧
                                      ∀ d : ℝ,
                                        eventTV ((idealFilm k c hc).map (readWindow id d W))
                                            (H.map
                                              (readWindow (fun x => x.1.1.1) d W ∘
                                                Subtype.val)) ≤
                                          ENNReal.ofReal ε := by
  obtain ⟨F, K, hF, upper⟩ := s2_cadlag_upper k c W hc hW
  refine ⟨F, K, hF, ?_⟩; intro ε he he1
  obtain
    ⟨J, depth, G, nm, _, _, traffic, entr, escape, H, hH, hidden, stat, P, Q, _, _, obs, _, _,
      movie⟩ :=
    upper ε he he1
  let A := wordMachine k (s2 k c hc) J (2 ^ (4 * J)) (minMass_pos k) G (s2_cal k c hc)
  let _ : MeasurableSpace (Site A) := ⊤
  let _ : MeasurableSingletonClass (Site A) := ⟨fun _ => trivial⟩
  refine ⟨J, depth, G, nm, traffic, entr, escape, H, hH, hidden, stat, ?_⟩
  intro d
  rw [translated_ideal, translated_native H stat, ← obs, eventTV_le]
  intro E mE; obtain ⟨p, _, lo, hi⟩ := movie E mE
  have eq := (stopped_ideal_window k c hc W E mE).trans p.symm
  rw [eq]; exact ⟨lo, hi⟩
end A62U12.Ideal
