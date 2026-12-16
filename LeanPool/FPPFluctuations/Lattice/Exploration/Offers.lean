/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Exploration.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.MeasureTheory.Measure.Prod

/-! Finite source minima and the almost-sure absence of ties for almost every lag. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem offerTime_le_source (a b : ℤ) (ω : Config 1) (S : Finset (Vertex 1))
    (o : Vertex 1 → ℝ) (x : Vertex 1) {s : Vertex 1} (hs : s ∈ S) :
    offerTime a b ω S o x ≤ (o s : EReal) + (stripTime a b ω s x : EReal) :=
  iInf₂_le s hs

theorem exists_offerTime_eq_coe {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (S : Finset (Vertex 1)) (hS : S.Nonempty) (hstrip : ∀ s ∈ S, InStrip a b s)
    (o : Vertex 1 → ℝ) {x : Vertex 1} (hx : InStrip a b x) :
    ∃ s ∈ S, offerTime a b ω S o x = ((o s + (stripTime a b ω s x).toReal : ℝ) : EReal) := by
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (fun s => o s + (stripTime a b ω s x).toReal) hS
  have hcoe (t : Vertex 1) (ht : t ∈ S) :
      ((o t + (stripTime a b ω t x).toReal : ℝ) : EReal) =
        (o t : EReal) + (stripTime a b ω t x : EReal) := by
    rw [EReal.coe_add, EReal.coe_ennreal_toReal (stripTime_lt_top hab ω (hstrip t ht) hx).ne]
  refine ⟨s, hs, le_antisymm ?_ ?_⟩
  · rw [hcoe s hs]
    exact offerTime_le_source a b ω S o x hs
  · apply le_iInf₂
    intro t ht
    rw [← hcoe t ht]
    exact EReal.coe_le_coe_iff.mpr (hmin t ht)

theorem measurable_offerTime {Ω : Type*} [MeasurableSpace Ω] {ω : Ω → Config 1}
    (hω : Measurable ω) (a b : ℤ) (S : Finset (Vertex 1)) (o : Ω → Vertex 1 → ℝ)
    (ho : ∀ s, Measurable fun q => o q s) (x : Vertex 1) :
    Measurable fun q => offerTime a b (ω q) S (o q) x := by
  unfold offerTime
  exact Measurable.iInf fun s => Measurable.iInf fun _ =>
    (measurable_coe_real_ereal.comp (ho s)).add
      (((measurable_stripTime a b s x).comp hω).coe_ereal_ennreal)

private theorem offerTime_add_lag {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1)
    (S : Finset (Vertex 1)) (hS : S.Nonempty) (hstrip : ∀ s ∈ S, InStrip a b s)
    (o : Vertex 1 → ℝ) {x : Vertex 1} (hx : InStrip a b x) (c : ℝ) :
    offerTime a b ω S (fun s => o s + c) x =
      ((offerTime a b ω S o x).toReal + c : ℝ) := by
  obtain ⟨s, hs, he⟩ := exists_offerTime_eq_coe hab ω S hS hstrip o hx
  obtain ⟨t, ht, hc⟩ := exists_offerTime_eq_coe hab ω S hS hstrip (fun s => o s + c) hx
  have hcoe (r : Vertex 1) (hr : r ∈ S) :=
    EReal.coe_ennreal_toReal (stripTime_lt_top hab ω (hstrip r hr) hx).ne
  have hle := offerTime_le_source a b ω S o x ht
  have hle' := offerTime_le_source a b ω S (fun s => o s + c) x hs
  rw [← hcoe t ht, ← EReal.coe_add, he, EReal.coe_le_coe_iff] at hle
  rw [← hcoe s hs, ← EReal.coe_add, hc, EReal.coe_le_coe_iff] at hle'
  rw [he, EReal.toReal_coe, hc, EReal.coe_eq_coe_iff]
  linarith only [hle, hle']

private theorem ae_ae_offerTime_ne (P : Measure (Config 1)) [IsProbabilityMeasure P] {a b : ℤ}
    (hab : a + 2 ≤ b) (SA SB : Finset (Vertex 1)) (hA : SA.Nonempty) (hB : SB.Nonempty)
    (hSA : ∀ s ∈ SA, InStrip a b s) (hSB : ∀ s ∈ SB, InStrip a b s) (oA oB : Vertex 1 → ℝ)
    (x y : Vertex 1) (hx : InStrip a b x) (hy : InStrip a b y) :
    ∀ᵐ c : ℝ, ∀ᵐ ω ∂P, offerTime a b ω SA oA x ≠
      offerTime a b ω SB (fun s => oB s + c) y := by
  have hmA : Measurable (fun q : ℝ × Config 1 => offerTime a b q.2 SA oA x) :=
    measurable_offerTime (ω := Prod.snd) measurable_snd a b SA (fun _ => oA)
      (fun _ => measurable_const) x
  have hmB : Measurable (fun q : ℝ × Config 1 =>
      offerTime a b q.2 SB (fun s => oB s + q.1) y) :=
    measurable_offerTime (ω := Prod.snd) measurable_snd a b SB (fun q s => oB s + q.1)
      (fun _ => measurable_const.add measurable_fst) y
  have hm : MeasurableSet {q : ℝ × Config 1 | offerTime a b q.2 SA oA x ≠
      offerTime a b q.2 SB (fun s => oB s + q.1) y} :=
    (measurableSet_eq_fun hmA hmB).compl
  apply (Measure.ae_ae_comm (μ := volume) (ν := P) hm).2
  filter_upwards with ω
  obtain ⟨s, _, he⟩ := exists_offerTime_eq_coe hab ω SA hA hSA oA hx
  filter_upwards [volume.ae_ne (oA s + (stripTime a b ω s x).toReal -
    (offerTime a b ω SB oB y).toReal)] with c hc
  rw [offerTime_add_lag hab ω SB hB hSB oB hy c, he]
  intro h
  apply hc
  have h' := EReal.coe_eq_coe_iff.mp h
  linarith only [h']

/-- For almost every lag the no-tie event has full probability (lattice.tex l.232: "for fixed
weights the exceptional set is countable"); here for offers `oB + c`. -/
theorem ae_ae_offerNoTies (P : Measure (Config 1)) [IsProbabilityMeasure P] {a b : ℤ}
    (hab : a + 2 ≤ b) (SA SB : Finset (Vertex 1)) (hA : SA.Nonempty) (hB : SB.Nonempty)
    (hSA : ∀ s ∈ SA, InStrip a b s) (hSB : ∀ s ∈ SB, InStrip a b s) (oA oB : Vertex 1 → ℝ) :
    ∀ᵐ c : ℝ, ∀ᵐ ω ∂P, OfferNoTies a b ω SA oA SB (fun x => oB x + c) := by
  have h (x y : Vertex 1) :
      ∀ᵐ c : ℝ, ∀ᵐ ω ∂P, InStrip a b x → InStrip a b y →
        offerTime a b ω SA oA x ≠ offerTime a b ω SB (fun s => oB s + c) y := by
    by_cases hx : InStrip a b x
    · by_cases hy : InStrip a b y
      · filter_upwards [ae_ae_offerTime_ne P hab SA SB hA hB hSA hSB oA oB x y hx hy] with c hc
        filter_upwards [hc] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => (hy h).elim
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hx h).elim
  have hc := ae_all_iff.mpr (fun x => ae_all_iff.mpr (h x))
  filter_upwards [hc] with c hc
  exact ae_all_iff.mpr fun x => ae_all_iff.mpr (hc x)

end FPPLattice
