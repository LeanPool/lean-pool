/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryClosePathLimitSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteJointOptimizerLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetRescaledSuffix
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteAdjacentRowSeam
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalPathTransport

/-! # Brownian melon jump limit suffix -/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs (LineEnsemble)

/-- A common affine drift changes the length of every fixed candidate path
only by its endpoint increment (DOV E:Azkx2). -/
theorem pathLength_common_affine {k : ℕ} (f g : RowProfiles k)
    (a b : ℝ) (xy : TimeInterval) (t : jumpSimplex k xy)
    (hg : ∀ i s, g i s = f i s + a * s + b) :
    pathLength g xy t = pathLength f xy t + a * (xy.val.2 - xy.val.1) := by
  have hgap : gapSum g t = gapSum f t := by
    unfold gapSum gap
    apply Finset.sum_congr rfl
    intro i _
    rw [hg, hg]
    ring
  rw [pathLength_eq_endpoints_sub_gapSum_aux,
    pathLength_eq_endpoints_sub_gapSum_aux, hgap, hg, hg]
  ring

/-- The actual finite melon jump at a real positive source coordinate, on
its ordered physical window (DOV E:pi-tt). -/
noncomputable def sheetMelonRealJump {n : ℕ} (w : Fin (n + 1) → NonnegativePath)
    (x : ℝ) (hx : 0 < x)
    (hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ 0) (j : Fin n) : ℝ :=
  sheetMelonJumpAt w ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x,
    rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ 0), hg⟩
      (by unfold airySheetPhysicalStart; positivity) j

/-- On a valid physical window, the rational coordinate agrees with the
real-coordinate readout, by `sheetMelonJumpReadout` (DOV E:pi-tt). -/
theorem sheetMelonJumpReadout_eq_real {n : ℕ}
    (w : Fin (n + 1) → NonnegativePath) (a : SheetJumpIndex)
    (hy : a.2.2 = 0) (hj : a.1 < n)
    (hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ (a.2.1.val : ℝ) ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ 0) :
    sheetMelonJumpReadout n w a =
      sheetMelonRealJump w (a.2.1.val : ℝ) (by exact_mod_cast a.2.1.property) hg ⟨a.1, hj⟩ := by
  simp [sheetMelonJumpReadout, sheetMelonRealJump, hj, hg, hy]

private theorem finite_real_jump_suffix {n k : ℕ} (B : SheetBrownianEnvironment)
    (x : ℝ) (hx : 0 < x)
    (hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ 0)
    (q : Fin (n + 1)) (hcut : n - q.val = k) (hk : 0 < k) (hkn : k < n) :
    let w := sheetBrownianMelon n B
    let J (j : Fin (k + 1)) := sheetMelonRealJump w x hx hg ⟨j.val, by omega⟩
    let g : RowProfiles k := fun i => sheetBrownianEnsemble n B i.rev.val
    ∃ (I : TimeInterval) (t : jumpSimplex k I),
      I.val = (J (Fin.last k), 0) ∧
      (∀ i : Fin k, t.val i = J i.rev.castSucc) ∧
      pathLength g I t = lastPassage g I := by
  subst k
  intro w J g
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let W : TimeInterval := ⟨(airySheetPhysicalStart N x, rescaledMelonTime N 0), hg⟩
  let f := sheetMelonRows w
  let γ := greatestOptimizer f W
  have hq : 0 < q.val := by omega
  have hqn : q.val < n := by omega
  let j : Fin n := ⟨q.val - 1, by omega⟩
  let s := γ.val j
  -- In bottom-to-top order the row entered by the incoming jump is q.
  have ho : pathOccupies 0 (Fin.last n) W γ s q := by
    dsimp only [pathOccupies, Fin.val_last, Fin.val_zero, Nat.sub_zero]
    refine ⟨q, by simp, ?_, ?_⟩
    · rw [withEndpoints_eq_interior _ _ _ _ j (by dsimp [j]; omega)]
    · rw [withEndpoints_eq_interior _ _ _ _ ⟨q.val, hqn⟩ (by simp)]
      exact γ.property.2 (show j ≤ ⟨q.val, hqn⟩ from by change q.val - 1 ≤ q.val; omega)
  have hmax : pathLength (rowSlice f 0 (Fin.last n) (by simp)) W γ =
      lastPassage (rowSlice f 0 (Fin.last n) (by simp)) W := by
    rw [sheetMelonRows_fullSlice]
    exact (extremalOptimizer_spec f W).2.1
  -- Restrict at the occupied point, retaining all outgoing jumps.
  obtain ⟨δ, hδ, hcoords⟩ := optimizer_suffix_coordinates f (l := 0) (r := Fin.last n) (by simp) W γ
    hmax ho
  let a := 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))
  let p := rescaledMelonScale N
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < p := by dsimp [p, rescaledMelonScale]; positivity
  have htime (u : ℝ) : rescaledMelonTime N u = 1 + a * u := by
    unfold rescaledMelonTime a
    ring
  have hend : W.val.2 = 1 := by simp [W, htime]
  let I : TimeInterval := ⟨((s - 1) / a, 0), by
    apply (div_le_iff₀ ha).2
    rw [zero_mul]
    exact sub_nonpos.mpr (hend ▸ γ.property.1.2 j)⟩
  have hI : affineTimeInterval 1 a ha I =
      ⟨(s, W.val.2), (pathOccupies_bounds (by simp : (0 : Fin (n + 1)) ≤ Fin.last n) ho).2.2.2⟩
        := by
    apply Subtype.ext
    apply Prod.ext
    · change 1 + a * ((s - 1) / a) = s
      rw [mul_div_cancel₀ _ ha.ne']
      ring
    · change 1 + a * 0 = W.val.2
      rw [mul_zero, add_zero, hend]
  let wtop : Fin (n - q.val + 1) → NonnegativePath := fun i =>
    w ⟨i.rev.val, by have := i.rev.isLt; omega⟩
  let phys : RowProfiles (n - q.val) := fun i =>
    (wtop i).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  have hphys : rowSlice f q (Fin.last n) (pathOccupies_bounds (by simp) ho).2.1 = phys := by
    funext i
    unfold phys wtop rowSlice f sheetMelonRows
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]
    have := i.isLt
    omega
  have hrows : g = fun i => rescaledBrownianMelonRow N (wtop i) := by
    funext i
    exact sheetBrownianEnsemble_valid n B ⟨i.rev.val, by have := i.rev.isLt; omega⟩
  let δ' : jumpSimplex (n - q.val) (affineTimeInterval 1 a ha I) := hI.symm ▸ δ
  let t := (affineJumpSimplexEquiv 1 a ha I).symm δ'
  rw [hphys] at hδ
  have htransport (Y : TimeInterval)
      (e : Y = ⟨(s, W.val.2), (pathOccupies_bounds
        (by simp : (0 : Fin (n + 1)) ≤ Fin.last n) ho).2.2.2⟩) :
      let u : jumpSimplex (n - q.val) Y := e.symm ▸ δ
      pathLength phys Y u = lastPassage phys Y ∧ ∀ i, u.val i = δ.val i := by
    subst Y
    exact ⟨hδ, fun _ => rfl⟩
  obtain ⟨hδ', hvals⟩ := htransport (affineTimeInterval 1 a ha I) hI
  change pathLength phys _ δ' = _ at hδ'
  change ∀ i, δ'.val i = δ.val i at hvals
  refine ⟨I, t, ?_, ?_, ?_⟩
  · have hj : (⟨n - q.val, hkn⟩ : Fin n).rev = j := by
      apply Fin.ext
      simp only [Fin.val_rev, j]
      omega
    change ((s - 1) / a, 0) =
      (airySheetClockInverse N (γ.val (⟨n - q.val, hkn⟩ : Fin n).rev), 0)
    rw [hj]
    rfl
  · intro i
    have hi : (⟨i.rev.val, by have := i.rev.isLt; omega⟩ : Fin n).rev =
        ⟨q.val - 0 + i.val, by have := i.isLt; omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      have := i.isLt
      omega
    change (δ'.val i - 1) / a =
      airySheetClockInverse N (γ.val (⟨i.rev.val, _⟩ : Fin n).rev)
    rw [hvals, hcoords, hi]
    rfl
  -- The positive height scale and common drift give the same transformation
  -- for the chosen suffix and for its optimal value.
  let clock : C(ℝ, ℝ) := ⟨fun u => 1 + a * u, by fun_prop⟩
  let base : RowProfiles (n - q.val) := fun i => p • (phys i).comp clock
  have hb (i : Fin (n - q.val + 1)) (u : ℝ) :
      base i u = phys i (1 + a * u) / (1 / p) - (0 : ℝ) := by
    change p * phys i (1 + a * u) = _
    rw [div_div_eq_mul_div, sub_zero, div_one]
    ring
  have hlen := pathLength_affine phys base 1 a (1 / p) ha (by positivity)
    (fun _ => 0) hb I t
  change pathLength phys _ (affineJumpSimplexEquiv 1 a ha I
    ((affineJumpSimplexEquiv 1 a ha I).symm δ')) = _ at hlen
  rw [Equiv.apply_symm_apply, hδ'] at hlen
  have hscale : pathLength base I t =
      p * lastPassage phys (affineTimeInterval 1 a ha I) := by
    rw [one_div, inv_mul_eq_div, eq_div_iff hp.ne'] at hlen
    simpa only [mul_comm] using hlen.symm
  have hdrift (i : Fin (n - q.val + 1)) (u : ℝ) :
      g i u = base i u + (-2 * p ^ 2) * u + (-2 * p * Real.sqrt (N : ℝ)) := by
    rw [hrows]
    change p * (wtop i (Real.toNNReal (rescaledMelonTime N u)) -
      2 * Real.sqrt (N : ℝ) - 2 * u * p) =
      p * wtop i (Real.toNNReal (1 + a * u)) + _ + _
    rw [htime]
    ring
  rw [pathLength_common_affine base g _ _ I t hdrift, hscale, hrows,
    lastPassage_rescaled_suffix N wtop I]
  change p * lastPassage phys (affineTimeInterval 1 a ha I) + _ =
    p * lastPassage phys (affineTimeInterval 1 a ha I) - _
  ring

/-- The actual Brownian melon jump limits form a maximizing suffix on the
limiting top rows, as in DOV L:close-not-dj after E:kinfty. Here paper rank
is one plus the zero-based index, so the cut is at paper rank `k + 1`. -/
theorem melon_jump_limit_suffix_is_optimal
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (B : ℕ → SheetBrownianEnvironment) (x : ℝ) (hx : 0 < x)
    (k : ℕ) (hk : 0 < k) (A : LineEnsemble) (Z : Fin (k + 1) → ℝ)
    (hA : Tendsto (fun m => (fun i : Fin (k + 1) =>
      sheetBrownianEnsemble (n m) (B m) i.rev.val)) atTop
        (𝓝 (fun i : Fin (k + 1) => A i.rev.val)))
    (hZ : Tendsto (fun m (j : Fin (k + 1)) =>
      if hj : j.val < n m then
        if hg : airySheetPhysicalStart ⟨n m + 1, Nat.succ_pos (n m)⟩ x ≤
          rescaledMelonTime ⟨n m + 1, Nat.succ_pos (n m)⟩ 0 then
          sheetMelonRealJump (sheetBrownianMelon (n m) (B m)) x hx hg ⟨j.val, hj⟩
        else 0
      else 0) atTop (𝓝 Z)) :
    ∃ (h : Z (Fin.last k) ≤ 0)
      (hu : (fun i : Fin k => Z i.rev.castSucc) ∈ jumpSimplex k
        ⟨(Z (Fin.last k), 0), h⟩),
      pathLength (fun i => A i.rev.val) ⟨(Z (Fin.last k), 0), h⟩ ⟨_, hu⟩ =
        lastPassage (fun i : Fin (k + 1) => A i.rev.val) ⟨(Z (Fin.last k), 0), h⟩ := by
  -- Shift past the finite prefix where the cut rank or source window is invalid.
  let J (m : ℕ) (j : Fin (k + 1)) : ℝ :=
    if hj : j.val < n m then
      if hg : airySheetPhysicalStart ⟨n m + 1, Nat.succ_pos (n m)⟩ x ≤
        rescaledMelonTime ⟨n m + 1, Nat.succ_pos (n m)⟩ 0 then
        sheetMelonRealJump (sheetBrownianMelon (n m) (B m)) x hx hg ⟨j.val, hj⟩
      else 0
    else 0
  have hv := (hn.eventually (eventually_ge_atTop (k + 1))).and
    (hn.eventually (eventually_sheetMelonWindow x 0))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hv
  let r (m : ℕ) := n (m + M)
  let f (m : ℕ) : RowProfiles k := fun i =>
    sheetBrownianEnsemble (r m) (B (m + M)) i.rev.val
  have hsuffix (m : ℕ) : ∃ (I : TimeInterval) (t : jumpSimplex k I),
      I.val = (J (m + M) (Fin.last k), 0) ∧
      (∀ i : Fin k, t.val i = J (m + M) i.rev.castSucc) ∧
      pathLength (f m) I t = lastPassage (f m) I := by
    obtain ⟨hr, hw⟩ := hM (m + M) (by omega)
    have hkr : k < r m := hr
    let q : Fin (r m + 1) := ⟨r m - k, by omega⟩
    obtain ⟨I, t, hI, ht, ho⟩ :=
      finite_real_jump_suffix (B (m + M)) x hx hw q (by change r m - (r m - k) = k; omega) hk hkr
    have hread (j : Fin (k + 1)) : J (m + M) j =
        sheetMelonRealJump (sheetBrownianMelon (r m) (B (m + M))) x hx hw
          ⟨j.val, by have := j.isLt; exact lt_of_lt_of_le this hr⟩ := by
      simp only [J, dite_eq_left (show j.val < n (m + M) from lt_of_lt_of_le j.isLt hr),
        dite_eq_left hw]
      rfl
    exact ⟨I, t, by rw [hread]; exact hI, fun i => by rw [hread]; exact ht i, ho⟩
  choose I t hI ht ho using hsuffix
  have hshift := tendsto_add_atTop_nat M
  have hJ : Tendsto (fun m => J (m + M)) atTop (𝓝 Z) := hZ.comp hshift
  have hstart := ((continuous_apply (Fin.last k)).tendsto Z).comp hJ
  have hle (m : ℕ) : J (m + M) (Fin.last k) ≤ 0 := by
    have hp := (I m).property
    rw [hI m] at hp
    exact hp
  have hz : Z (Fin.last k) ≤ 0 :=
    le_of_tendsto hstart (Eventually.of_forall hle)
  let xy : TimeInterval := ⟨(Z (Fin.last k), 0), hz⟩
  have hxy : Tendsto I atTop (𝓝 xy) := by
    apply tendsto_subtype_rng.mpr
    exact (hstart.prodMk_nhds tendsto_const_nhds).congr (fun m => (hI m).symm)
  have hjumps : Tendsto (fun m => (t m).val) atTop
      (𝓝 (fun i : Fin k => Z i.rev.castSucc)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (((continuous_apply i.rev.castSucc).tendsto Z).comp hJ).congr
      (fun m => (ht m i).symm)
  -- The joint closed-limit theorem applies to the rows, endpoints and jumps.
  obtain ⟨hu, hopt⟩ := joint_optimizer_closed_limit atTop f _ I xy t _
    (hA.comp hshift) hxy hjumps ho
  exact ⟨hz, hu, hopt⟩

end PathLaws.DL

end
