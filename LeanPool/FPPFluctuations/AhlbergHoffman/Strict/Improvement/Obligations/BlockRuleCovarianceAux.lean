/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovariance
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleCovarianceAuxDet

/-!
# The covariance of the output rule, as a helper of `blockRule_covariance`

Source: Part V, Section 9.5. This is the statement of `blockRule_covariance`, proved here as a
helper:
for `L ≥ L₀`, `D` divisible by the block length, a near-face geometry, `n` large and divisible,
every rule of the shared
description commutes with the translation of the master world through `i D / b` blocks.

Proof: a.s. in the master world, at the world `x` and at the translated world `T x` (`T` is measure
preserving,
`blockWalk_covariance`), the localized block walks are the unlocalized ones (`hy₀`), all block walks
exist with a good clock
(`blockWalk_tracking`) and consecutive walks join (`blockWalk_chain`, with the existence of the
nodes `primaryNode_spec`),
so the rule visits the vertices of the block walks in succession with their nominal clocks
(`RuleData`). The walk of the
block `m + K` of `x` is the translate by `z` of that of block `m` of `T x`, with selected ends
shifted by `i D`, and
`covariance_of_data` concludes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockRuleCovarianceAux

/-- Every rule of the shared description commutes with translation by one output period (Part V,
Section 9.5).
-/
theorem blockRule_covariance_near
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ s₁ : ℝ, 0 < s₁ ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₁ →
      ∀ D : ℕ+, (blockLength L).toNat ∣ (D : ℕ) →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ (Lb : ℝ) (tube : ℤ → Set Plane)
              (_htube : ∀ m : ℤ, tube m = {z : Plane | ∃ τ ∈ Icc (((m * blockLength L : ℤ) : ℝ))
                  ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
                  ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb})
              (y₀ : World π.U BlockLabel)
              (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (_hconn : ∀ a : ℤ × ℤ, (conn a a).length = 0)
              (blk : ℤ → AnyWalk) (_hblk : ∀ m : ℤ, 1 ≤ (blk m).length)
              (Rw : World π.U BlockLabel → ParametrizedWalk)
              (_hRw : ∀ x : World π.U BlockLabel,
                ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ) (good : ℤ →
                  AnyWalk → Prop),
                  idx 0 = 0 ∧
                  (∀ m : ℤ, T m = selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x
                    y₀)) ∧
                  (∀ (m : ℤ) (w : AnyWalk), good m w ↔
                    (1 ≤ w.length ∧
                      ContinuousOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ)
                        (w.length : ℝ)) ∧
                      StrictMonoOn (walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) (Icc (0 : ℝ)
                        (w.length : ℝ)) ∧
                      walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w 0 = (T m : ℝ) ∧ walkClock g n (T m
                        : ℝ) (T (m + 1) : ℝ) w (w.length : ℝ) = (T (m + 1) : ℝ))) ∧
                  (∀ (m : ℤ) (w : AnyWalk),
                    blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = some w →
                      good m w →
                      W m = w ∧ θ m = walkClock g n (T m : ℝ) (T (m + 1) : ℝ) w) ∧
                  (∀ m : ℤ, (¬ ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld
                    (tube m) x y₀) = some w ∧ good m w) →
                    W m = blk m ∧ ∀ y : ℝ, θ m y =
                      (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))) ∧
                  (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length :
                    ℤ) + ((W m).length : ℤ)) ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
                    (Rw x).val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W
                      m).start).getVert i) ∧
                  (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
                    (Rw x).val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i :
                      ℤ) + k) = (W m).2.2.getVert i) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length :
                    ℝ) →
                    (Rw x).val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
                  (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
                    (Rw x).val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k :
                      ℤ) : ℝ) + y) = θ m y / (D : ℝ)))
              (_hy₀ : ∀ m : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
                selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) =
                  selectedEnd π L ((a : ℝ) * rowSpacing g) m x ∧
                selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (mergeWorld (tube m) x y₀) =
                  selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x ∧
                blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = blockWalk π L
                  ((a : ℝ) * rowSpacing g) m x),
              ∀ (i : ℤ) (z : ℤ × ℤ), toPlane z = ((D * n : ℕ+) : ℝ) • ((i : ℝ) • directionA g) →
                ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ k' : ℤ,
                  (∀ j : ℤ, (Rw x).val.1 (j + k') =
                    (Rw (translateBlockWorld π z (i * (D : ℤ)) (i * (D : ℤ) / blockLength L)
                      x)).val.1 j + z) ∧
                  ∀ t : ℝ, (Rw x).val.2 (t + k') =
                    (Rw (translateBlockWorld π z (i * (D : ℤ)) (i * (D : ℤ) / blockLength L)
                      x)).val.2 t + i := by
  obtain ⟨δt, hδt, Lt, hLt, htr⟩ := blockWalk_tracking P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δc, hδc, Lc, hLc, hch⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δt δc, lt_min hδt hδc, max Lt Lc, hLt.trans (le_max_left _ _), ?_⟩
  intro L hL
  obtain ⟨C, s₁, hC, hs₁, htr'⟩ := htr L ((le_max_left _ _).trans hL)
  refine ⟨min s₁ (1 / 10), lt_min hs₁ (by norm_num), ?_⟩
  intro q_s hq hs D hD g hgs hnear
  have hs₁' : 8000 / (q_s : ℝ) < s₁ := hs.trans_le (min_le_left _ _)
  have hs10 : 8000 / (q_s : ℝ) < 1 / 10 := hs.trans_le (min_le_right _ _)
  obtain ⟨Nt, qt, ht⟩ := htr' q_s hq hs₁' g hgs (hnear.mono (min_le_left _ _))
  obtain ⟨Nc, qc, hc⟩ := hch L ((le_max_right _ _).trans hL) q_s hq hs10 g hgs
    (hnear.mono (min_le_right _ _))
  obtain ⟨Nn, qn, hn⟩ := primaryNode_spec P F hPF p hp hMoment hAtom μ hμ f g q_s hq hgs
  obtain ⟨Nv, qv, hv⟩ := blockWalk_covariance P F hPF p hp hMoment hAtom μ hμ f g q_s hq hgs
  refine ⟨max Nt (max Nc (max Nn Nv)), qt * (qc * (qn * qv)), ?_⟩
  intro n hnN hqn π a ha
  have hnt : Nt ≤ n := (le_max_left _ _).trans hnN
  have hnc : Nc ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnN
  have hnn : Nn ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hnN
  have hnv : Nv ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hnN
  have hqn' : (qt : ℕ) * ((qc : ℕ) * ((qn : ℕ) * (qv : ℕ))) ∣ (n : ℕ) := hqn
  have hqt : (qt : ℕ) ∣ (n : ℕ) := dvd_of_mul_right_dvd hqn'
  have hqcnv : (qc : ℕ) * ((qn : ℕ) * (qv : ℕ)) ∣ (n : ℕ) := dvd_of_mul_left_dvd hqn'
  have hqc : (qc : ℕ) ∣ (n : ℕ) := dvd_of_mul_right_dvd hqcnv
  have hqnv : (qn : ℕ) * (qv : ℕ) ∣ (n : ℕ) := dvd_of_mul_left_dvd hqcnv
  have hqnn : (qn : ℕ) ∣ (n : ℕ) := dvd_of_mul_right_dvd hqnv
  have hqvv : (qv : ℕ) ∣ (n : ℕ) := dvd_of_mul_left_dvd hqnv
  let := worldMeasurableSpace π.U BlockLabel
  intro Lb tube htube y₀ conn hconn blk hblk Rw hRw hy₀ i z hz
  -- the block shift `K = i D / b` and the translation datum
  have hbdvd : blockLength L ∣ (D : ℤ) := by
    have h1 := Int.natCast_dvd_natCast.2 hD
    rwa [Int.toNat_of_nonneg (by unfold blockLength; positivity)] at h1
  have hKb : (i * (D : ℤ) / blockLength L) * blockLength L = i * (D : ℤ) :=
    Int.ediv_mul_cancel (hbdvd.mul_left i)
  have hz' : toPlane z =
      ((((i * (D : ℤ) / blockLength L) * blockLength L : ℤ)) : ℝ) • ((n : ℝ) • directionA g) := by
    rw [hz, hKb, smul_smul, smul_smul]
    congr 1
    push_cast [PNat.mul_coe]
    ring
  obtain ⟨hmp, hcov⟩ := hv n hnv hqvv π L a ha (i * (D : ℤ) / blockLength L) z hz'
  rw [hKb] at hmp hcov
  rw [hKb] at hz'
  -- the data of the rule in the worlds where the block walks are good
  have hkey : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ w : ℤ → AnyWalk,
      (∀ m : ℤ, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some (w m)) ∧
      RuleData g n D
        (fun m => selectedEnd π L ((a : ℝ) * rowSpacing g) m x) w (Rw x) := by
    filter_upwards [ht n hnt hqt π a ha, hc n hnc hqc π a ha, hn n hnn hqnn π L a ha,
      ae_all_iff.2 hy₀] with y hxt hxc hxn hxy
    obtain ⟨k, idx, W, T, θ, good, h0, hT, hgood, hWgood, -, hidx, -, hvW, -, hcW⟩ := hRw y
    have hTx : ∀ m : ℤ, (T m : ℝ) = (selectedEnd π L ((a : ℝ) * rowSpacing g) m y : ℝ) := fun m =>
      by
      rw [hT m, (hxy m).1]
    have hex : ∀ m : ℤ, ∃ w : AnyWalk, 1 ≤ w.length ∧ W m = w ∧
        θ m = walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m y : ℝ)
          (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) y : ℝ) w ∧
        blockWalk π L ((a : ℝ) * rowSpacing g) m y = some w ∧
        (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) *
          rowSpacing g) m y) y =
            some (gm, wm) →
          w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary y)).val.1 gm) ∧
        (∀ gm wm : ℤ, primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) *
          rowSpacing g) (m + 1) y) y =
            some (gm, wm) →
          w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary y)).val.1 gm) := by
      intro m
      obtain ⟨w, hw, hwlen, hst, hfin⟩ := hxc.1 m
      obtain ⟨hcont, hmono, h00, h1, -⟩ := hxt m w hw
      have hgw : good m w := by
        refine (hgood m w).2 ⟨hwlen, ?_, ?_, ?_, ?_⟩
        · rw [hTx m, hTx (m + 1)]; exact hcont
        · rw [hTx m, hTx (m + 1)]; exact hmono
        · rw [hTx m, hTx (m + 1)]; exact h00
        · rw [hTx m, hTx (m + 1)]; exact h1
      obtain ⟨hWm, hθm⟩ := hWgood m w ((hxy m).2.2.trans hw) hgw
      rw [hTx m, hTx (m + 1)] at hθm
      exact ⟨w, hwlen, hWm, hθm, hw, hst, hfin⟩
    choose w hwlen hWw hθw hbw hstart hfinish using hex
    have hjoin : ∀ m : ℤ, (W (m - 1)).finish = (W m).start := by
      intro m
      obtain ⟨gj, wj, -, -, hnode, -⟩ := hxn.1 (selectedEnd π L ((a : ℝ) * rowSpacing g) m y)
      rw [hWw (m - 1), hWw m, hfinish (m - 1) gj wj (by rwa [sub_add_cancel]), hstart m gj wj hnode]
    have hclen : ∀ m : ℤ, (conn (W (m - 1)).finish (W m).start).length = 0 := by
      intro m
      have : ∀ a b : ℤ × ℤ, a = b → (conn a b).length = 0 := by
        rintro a b rfl
        exact hconn a
      exact this _ _ (hjoin m)
    refine ⟨w, hbw, k, idx, h0, hwlen, ?_, ?_, ?_⟩
    · intro m
      rw [hidx m, hclen m, hWw m]
      simp
    · intro m j hj
      have h := hvW m j (by rw [hWw m]; exact hj)
      rwa [hclen m, Nat.cast_zero, add_zero, hWw m] at h
    · intro m y' h0' h1'
      have h := hcW m y' h0' (by rw [hWw m]; exact h1')
      rwa [hclen m, Nat.cast_zero, add_zero, hθw m] at h
  filter_upwards [hkey, hmp.quasiMeasurePreserving.ae hkey, hcov] with x hx hx' hcx
  obtain ⟨w, hw, hdat⟩ := hx
  obtain ⟨w', hw', hdat'⟩ := hx'
  have hwK : ∀ m : ℤ, w (m + i * (D : ℤ) / blockLength L) = (w' m).translate z := by
    intro m
    have h := (hcx m).2
    rw [hw, hw'] at h
    exact Option.some.inj h
  exact covariance_of_data hz' hdat hdat' hwK (fun m => (hcx m).1)

end AhlbergHoffman.Strict.Improvement.BlockRuleCovarianceAux
