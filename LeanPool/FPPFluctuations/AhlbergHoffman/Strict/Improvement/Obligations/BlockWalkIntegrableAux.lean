/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrableAuxNodes

/-!
# The raw cost of the selected block walk is integrable (helpers for `blockWalk_integrable`)

Source: Part V, Section 9.5. By the excess identity of the block walk (`blockWalk_excess`) the raw
cost of the
selected walk is `β V_m + ψ_{t_{m+1}} - ψ_{t_m} + λ_n h(Δ)`, `Δ` the displacement from the vertex of
`c_{t_m}` to that of
`c_{t_{m+1}}`. The block price `V_m` is integrable (`blockPrice_integrable`). The gauge at the wall
occurrence of a selected primary node
is bounded by an integrable function of the completed world (`gaugeMaj`: the marked gauges, period
excess and period
slopes of the finitely many marked periods met by the clocks within `6r` of the crossing parameter,
with a constant from
tracking), and `|Δ|` by a constant (tracking of `G` and the nominal distance `t_{m+1} - t_m ≤ 36
L`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.BlockWalkIntegrableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The integrable majorant of the gauge at an occurrence of the copy `c` whose marked period is in
`I`.
-/
noncomputable def gaugeMaj (π : RoadPair P g n) (c : RoadCopy Λ) (I : Finset ℤ) (y : World π.U Λ) :
  ℝ :=
  ∑ i ∈ I, (|markedGauge π c y i| + (|copyForward π c y i 1| + 2 * dispConst g n c 1) +
    |periodSlope π c y i|)

theorem gaugeMaj_term_nonneg (π : RoadPair P g n) (c : RoadCopy Λ) (y : World π.U Λ) (i : ℤ) :
    0 ≤ |markedGauge π c y i| + (|copyForward π c y i 1| + 2 * dispConst g n c 1) +
      |periodSlope π c y i| := by
  have := dispConst_nonneg g n c (s := 1) zero_le_one
  positivity

theorem gaugeMaj_nonneg (π : RoadPair P g n) (c : RoadCopy Λ) (I : Finset ℤ) (y : World π.U Λ) :
    0 ≤ gaugeMaj π c I y :=
  Finset.sum_nonneg fun i _ => gaugeMaj_term_nonneg π c y i

theorem abs_gaugeAt_le_maj (π : RoadPair P g n) (c : RoadCopy Λ) (y : World π.U Λ) (hc : CopyTracks
  π c y)
    {u : ℝ} {I : Finset ℤ} (hI : ⌊(copyWalk π c y).val.2 u⌋ ∈ I) : |gaugeAt π c y u| ≤
        gaugeMaj π c I
      y :=
  (abs_gaugeAt_le π c y hc rfl).trans
    (Finset.single_le_sum (f := fun i => |markedGauge π c y i| +
      (|copyForward π c y i 1| + 2 * dispConst g n c 1) + |periodSlope π c y i|)
      (fun i _ => gaugeMaj_term_nonneg π c y i) hI)

theorem isProbabilityMeasure_worldLaw' (π : RoadPair P g n) (Λ : Type) :
    IsProbabilityMeasure (worldLaw P π.U Λ) := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  unfold worldLaw
  infer_instance

theorem integrable_gaugeMaj (π : RoadPair P g n) (c : RoadCopy Λ) (I : Finset ℤ)
    (hψ : ∀ i, Integrable (fun y : World π.U Λ => markedGauge π c y i) (worldLaw P π.U Λ))
    (hQ : ∀ i, Integrable (fun y : World π.U Λ => copyForward π c y i 1) (worldLaw P π.U Λ)) :
    Integrable (gaugeMaj π c I) (worldLaw P π.U Λ) := by
  have := isProbabilityMeasure_worldLaw' π Λ
  unfold gaugeMaj
  refine integrable_finsetSum _ fun i _ => ?_
  have hC : Integrable (fun y : World π.U Λ => periodSlope π c y i) (worldLaw P π.U Λ) :=
    ((hQ i).sub (hψ (i + 1))).add (hψ i)
  exact ((hψ i).abs.add ((hQ i).abs.add (integrable_const _))).add hC.abs

theorem pnat_dvd (q₁ q₂ q₃ q₄ : ℕ+) (n : ℕ+) (h : ((q₁ * q₂ * q₃ * q₄ : ℕ+) : ℕ) ∣ (n : ℕ)) :
    (q₁ : ℕ) ∣ (n : ℕ) ∧ (q₂ : ℕ) ∣ (n : ℕ) ∧ (q₃ : ℕ) ∣ (n : ℕ) ∧ (q₄ : ℕ) ∣ (n : ℕ) := by
  simp only [PNat.mul_coe] at h
  refine ⟨(Dvd.intro ((q₂ : ℕ) * (q₃ : ℕ) * (q₄ : ℕ)) (by ring)).trans h,
    (Dvd.intro ((q₁ : ℕ) * (q₃ : ℕ) * (q₄ : ℕ)) (by ring)).trans h,
    (Dvd.intro ((q₁ : ℕ) * (q₂ : ℕ) * (q₄ : ℕ)) (by ring)).trans h,
    (Dvd.intro ((q₁ : ℕ) * (q₂ : ℕ) * (q₃ : ℕ)) (by ring)).trans h⟩

/-- The raw cost of the selected block walk is integrable at a fixed block, given the ingredients
(see the module
docstring). -/
theorem integrable_main (π : RoadPair P g n) (L : ℕ) (hL : 0 < L) (φ : ℝ) (m : ℤ)
    (hFm : Measurable (fun x : World π.U BlockLabel =>
      (blockWalk π L φ m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 : ℝ))))
    (hV : Integrable (blockPrice π L φ m) (worldLaw P π.U BlockLabel))
    (hexc : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (w : AnyWalk) (g₀ w₀ g₁ w₁ : ℤ),
      blockWalk π L φ m x = some w →
      primaryNode π L φ (selectedEnd π L φ m x) x = some (g₀, w₀) →
      primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (g₁, w₁) →
      AnyWalk.excess f.h n x.1 w =
        π.value * blockPrice π L φ m x +
          gaugeAt π (wall g n φ (selectedEnd π L φ (m + 1) x)) (completionWorld π L .primary x) (w₁
          : ℝ) -
          gaugeAt π (wall g n φ (selectedEnd π L φ m x)) (completionWorld π L .primary x) (w₀ : ℝ))
    (hchain : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ w : AnyWalk, blockWalk π L φ m x = some w ∧
      (∀ gm wm : ℤ, primaryNode π L φ (selectedEnd π L φ m x) x = some (gm, wm) →
        w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm) ∧
      (∀ gm wm : ℤ, primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (gm, wm) →
        w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 gm))
    (hψ : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      Integrable (fun y : World π.U (Bool × ℤ) => markedGauge π c y i) (worldLaw P π.U (Bool × ℤ)))
    (hQ : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      Integrable (fun y : World π.U (Bool × ℤ) => copyForward π c y i 1) (worldLaw P π.U (Bool ×
      ℤ)))
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)))
    (htr : ∀ c : RoadCopy (Bool × ℤ),
      ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), CopyTracks π c y) :
    Integrable (fun x : World π.U BlockLabel =>
      (blockWalk π L φ m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 : ℝ)))
      (worldLaw P π.U BlockLabel) := by
  classical
  have := isProbabilityMeasure_worldLaw' π BlockLabel
  have := isProbabilityMeasure_worldLaw' π (Bool × ℤ)
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  set r6 : ℝ := 6 * ((g.s : ℝ) / 1000) with hr6
  have hr6nn : 0 ≤ r6 := by rw [hr6]; positivity
  let T0 : ℤ → ℝ := fun T => copyParameterAt g n (wall g n φ T) ((T : ℝ) • directionA g)
  have hT0 : ∀ T, T0 T = copyParameterAt g n (wall g n φ T) ((T : ℝ) • directionA g) := fun _ => rfl
  let IT : ℤ → Finset ℤ := fun T => Finset.Icc ⌊T0 T - r6⌋ ⌊T0 T + r6⌋
  let TS : Finset ℤ :=
    {m * blockLength L, m * blockLength L + blockShift L, (m + 1) * blockLength L,
      (m + 1) * blockLength L + blockShift L}
  let Mg : World π.U (Bool × ℤ) → ℝ := fun z => ∑ T ∈ TS, gaugeMaj π (wall g n φ T) (IT T) z
  have hMg : Integrable Mg (worldLaw P π.U (Bool × ℤ)) :=
    integrable_finsetSum _ fun T _ => integrable_gaugeMaj π _ _ (hψ _) (hQ _)
  let Kd : ℝ := dispConst g n (longRoad g n) (36 * (L : ℝ) + 2 * r6)
  let M : World π.U BlockLabel → ℝ := fun x =>
    Kd + |π.value| * |blockPrice π L φ m x| + 2 * Mg (completionWorld π L .primary x)
  have hM : Integrable M (worldLaw P π.U BlockLabel) :=
    ((integrable_const Kd).add (hV.abs.const_mul |π.value|)).add
      ((hmp.integrable_comp_of_integrable hMg).const_mul 2)
  have htrack : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      CopyTracks π (longRoad g n) (completionWorld π L .primary x) ∧
        ∀ T : ℤ, CopyTracks π (wall g n φ T) (completionWorld π L .primary x) := by
    have h2 : ∀ᵐ z ∂(worldLaw P π.U (Bool × ℤ)), ∀ T : ℤ, CopyTracks π (wall g n φ T) z :=
      ae_all_iff.mpr fun T => htr _
    filter_upwards [hmp.quasiMeasurePreserving.ae (htr (longRoad g n)),
      hmp.quasiMeasurePreserving.ae h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  have hMnn : ∀ x, 0 ≤ M x := by
    intro x
    have h1 : 0 ≤ Kd := dispConst_nonneg g n _ (by positivity)
    have h2 : 0 ≤ Mg (completionWorld π L .primary x) :=
      Finset.sum_nonneg fun T _ => gaugeMaj_nonneg π _ _ _
    positivity
  refine hM.mono' hFm.aestronglyMeasurable ?_
  filter_upwards [hexc, hchain, htrack] with x hx hc ht
  obtain ⟨w, hw, hstart, hfin⟩ := hc
  obtain ⟨⟨g₀, w₀, h₀⟩, ⟨g₁, w₁, h₁⟩⟩ := blockWalk_nodes π L φ m x hw
  have hex := hx w g₀ w₀ g₁ w₁ hw h₀ h₁
  have hst := hstart g₀ w₀ h₀
  have hfi := hfin g₁ w₁ h₁
  have hFx : (blockWalk π L φ m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 : ℝ)) =
      (walkCost x.1 w.2.2 : ℝ) := by rw [hw]; rfl
  rw [Real.norm_eq_abs, hFx]
  have hcost : (walkCost x.1 w.2.2 : ℝ) =
      AnyWalk.excess f.h n x.1 w + tilt n * f.h (toPlane w.2.1 - toPlane w.1) := by
    unfold AnyWalk.excess walkExcess
    ring
  -- the displacement
  have hΔ : |tilt n * f.h (toPlane w.2.1 - toPlane w.1)| ≤ Kd := by
    have e1 : toPlane w.2.1 =
        walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) (g₁ : ℝ) := by
      rw [walkPoint_intCast]
      exact congrArg toPlane hfi
    have e0 : toPlane w.1 =
        walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) (g₀ : ℝ) := by
      rw [walkPoint_intCast]
      exact congrArg toPlane hst
    rw [e1, e0]
    refine abs_tilt_apply_le π (longRoad g n) _ ht.1 _ _ ?_
    obtain ⟨c0, -⟩ := node_clocks π L φ _ x h₀
    obtain ⟨c1, -⟩ := node_clocks π L φ _ x h₁
    have hd : (selectedEnd π L φ (m + 1) x : ℝ) - (selectedEnd π L φ m x : ℝ) ≤ 36 * (L : ℝ) ∧
        0 ≤ (selectedEnd π L φ (m + 1) x : ℝ) - (selectedEnd π L φ m x : ℝ) := by
      have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      rcases selectedEnd_mem π L φ m x with h | h <;>
        rcases selectedEnd_mem π L φ (m + 1) x with h' | h' <;>
        · rw [h, h']
          simp only [blockLength, blockShift]
          push_cast
          constructor <;> nlinarith only [hL']
    have h0 := abs_le.mp c0
    have h1 := abs_le.mp c1
    rw [abs_le]
    constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, hd.1, hd.2, hr6]
  -- the gauges
  have hgauge : ∀ (T : ℤ) (gT wT : ℤ), primaryNode π L φ T x = some (gT, wT) → T ∈ TS →
      |gaugeAt π (wall g n φ T) (completionWorld π L .primary x) (wT : ℝ)| ≤
        Mg (completionWorld π L .primary x) := by
    intro T gT wT hT hTS
    obtain ⟨-, c1⟩ := node_clocks π L φ _ x hT
    have h1 := abs_le.mp c1
    have hI : ⌊(copyWalk π (wall g n φ T) (completionWorld π L .primary x)).val.2
        (wT : ℝ)⌋ ∈ IT T :=
    by
      refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · linarith only [h1.1, hr6, hT0 T]
      · linarith only [h1.2, hr6, hT0 T]
    refine (abs_gaugeAt_le_maj π _ _ (ht.2 T) hI).trans ?_
    exact Finset.single_le_sum (f := fun T => gaugeMaj π (wall g n φ T) (IT T)
      (completionWorld π L .primary x)) (fun T _ => gaugeMaj_nonneg π _ _ _) hTS
  have hmem0 : selectedEnd π L φ m x ∈ TS := by
    rcases selectedEnd_mem π L φ m x with h | h <;> simp [TS, h]
  have hmem1 : selectedEnd π L φ (m + 1) x ∈ TS := by
    rcases selectedEnd_mem π L φ (m + 1) x with h | h <;> simp [TS, h]
  have hψ1 := hgauge _ g₁ w₁ h₁ hmem1
  have hψ0 := hgauge _ g₀ w₀ h₀ hmem0
  rw [hcost, hex]
  have hβ : |π.value * blockPrice π L φ m x| = |π.value| * |blockPrice π L φ m x| := abs_mul _ _
  have t1 := abs_add_le (π.value * blockPrice π L φ m x +
    gaugeAt π (wall g n φ (selectedEnd π L φ (m + 1) x)) (completionWorld π L .primary x) (w₁ : ℝ) -
    gaugeAt π (wall g n φ (selectedEnd π L φ m x)) (completionWorld π L .primary x) (w₀ : ℝ))
    (tilt n * f.h (toPlane w.2.1 - toPlane w.1))
  have t2 := abs_sub (π.value * blockPrice π L φ m x +
    gaugeAt π (wall g n φ (selectedEnd π L φ (m + 1) x)) (completionWorld π L .primary x) (w₁ : ℝ))
    (gaugeAt π (wall g n φ (selectedEnd π L φ m x)) (completionWorld π L .primary x) (w₀ : ℝ))
  have t3 := abs_add_le (π.value * blockPrice π L φ m x)
    (gaugeAt π (wall g n φ (selectedEnd π L φ (m + 1) x)) (completionWorld π L .primary x) (w₁ : ℝ))
  change _ ≤ Kd + |π.value| * |blockPrice π L φ m x| + 2 * Mg (completionWorld π L .primary x)
  linarith only [t1, t2, t3, hβ, hψ1, hψ0, hΔ]

end AhlbergHoffman.Strict.Improvement.BlockWalkIntegrableAux
