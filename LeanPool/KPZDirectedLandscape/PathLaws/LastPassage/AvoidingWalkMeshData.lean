/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.BridgeFiniteDistributions
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeCellGluing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridInterpolation
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-! Parity lattice data for Corwin–Hammond §6, Lemmas 2.6–2.7. -/

@[expose] public section

namespace PathLaws.AvoidingWalk

/-- At a fixed index, the parity-cell rounding is monotone, as in
`RandomWalk.mem_bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem bridgeCellSite_mono (i : ℕ) {a x y : ℝ} (ha : 0 < a) (hxy : x ≤ y) :
    RandomWalk.bridgeCellSite i a x ≤ RandomWalk.bridgeCellSite i a y := by
  -- Positive scaling and the floor both preserve order.
  unfold RandomWalk.bridgeCellSite
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Int.floor_mono
  exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hxy ha.le) _) (by
    norm_num)

/-- A rounded site has the parity of its grid index, by the definition of
`RandomWalk.bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem bridgeCellSite_parity (i : ℕ) (a x : ℝ) :
    Even (RandomWalk.bridgeCellSite i a x - (i : ℤ)) := by
  -- The difference is twice an integer.
  refine ⟨⌊(x / a - i) / 2⌋, ?_⟩
  simp only [RandomWalk.bridgeCellSite]
  ring

open Filter
open scoped Topology

/-- Integer samples of a barrier on the uniform grid, using the parity cells of
`RandomWalk.bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
noncomputable def barrierSite (T : ℝ) (m i : ℕ) (f : ℝ → ℝ) : ℤ :=
  RandomWalk.bridgeCellSite i (Real.sqrt (T / (m + 1))) (f (i * (T / (m + 1))))

/-- Parity-cell endpoint data on the uniform grid, using `RandomWalk.bridgeCellSite`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
noncomputable def endpointSite (T : ℝ) (m i : ℕ) (x : ℝ) : ℤ :=
  RandomWalk.bridgeCellSite i (Real.sqrt (T / (m + 1))) x

/-- The uniform-grid time step vanishes, as used in `RandomWalk.tendsto_bridgeCellSite`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_mesh (T : ℝ) :
    Tendsto (fun m : ℕ => T / (m + 1)) atTop (𝓝 0) := by
  -- The reciprocal of the number of cells tends to zero.
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T

/-- The rescaled endpoint sites tend to the prescribed endpoint, by
`RandomWalk.tendsto_bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_endpointSite (T : ℝ) (hT : 0 < T) (i : ℕ → ℕ) (x : ℝ) :
    Tendsto (fun m => (endpointSite T m (i m) x : ℝ) * Real.sqrt (T / (m + 1)))
      atTop (𝓝 x) := by
  -- Apply the cell convergence theorem to the uniform mesh.
  exact RandomWalk.tendsto_bridgeCellSite i _ x (fun m => by positivity) (tendsto_mesh T)

/-- A rescaled parity-cell rounding lies strictly within one cell width, by
`RandomWalk.mem_bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem bridgeCellSite_error (i : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |(RandomWalk.bridgeCellSite i a x : ℝ) * a - x| < 2 * a := by
  -- The sample lies between the two ends of its parity cell.
  have h := RandomWalk.mem_bridgeCellSite i ha x
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- A rescaled endpoint lies strictly within one parity-cell width, by
`bridgeCellSite_error` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem endpointSite_error (T : ℝ) (hT : 0 < T) (m i : ℕ) (x : ℝ) :
    |(endpointSite T m i x : ℝ) * Real.sqrt (T / (m + 1)) - x| <
      2 * Real.sqrt (T / (m + 1)) := by
  -- Apply the common rounding bound at the mesh step.
  exact bridgeCellSite_error i (by positivity) x

/-- Each rescaled barrier sample lies strictly within one parity-cell width, by
`endpointSite_error` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierSite_error (T : ℝ) (hT : 0 < T) (m i : ℕ) (f : ℝ → ℝ) :
    |(barrierSite T m i f : ℝ) * Real.sqrt (T / (m + 1)) -
      f (i * (T / (m + 1)))| < 2 * Real.sqrt (T / (m + 1)) := by
  -- The barrier sample is endpoint rounding at the grid time.
  exact endpointSite_error T hT m i (f (i * (T / (m + 1))))

/-- Strict endpoint gaps persist under parity rounding, by
`RandomWalk.tendsto_bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem eventually_endpointSite_lt (T : ℝ) (hT : 0 < T) (i : ℕ → ℕ)
    {x y : ℝ} (hxy : x < y) :
    ∀ᶠ m in atTop, endpointSite T m (i m) x < endpointSite T m (i m) y := by
  -- Limits preserve a strict gap, then positive scaling reflects the order.
  have h := (tendsto_endpointSite T hT i x).eventually_lt
    (tendsto_endpointSite T hT i y) hxy
  filter_upwards [h] with m hm
  have hs : 0 < Real.sqrt (T / (m + 1)) := by positivity
  exact_mod_cast (lt_of_mul_lt_mul_right hm hs.le :
    (endpointSite T m (i m) x : ℝ) < (endpointSite T m (i m) y : ℝ))

/-- A strict initial gap persists between the barrier and endpoint samples, by
`eventually_endpointSite_lt` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem eventually_barrierSite_lt_initial (T : ℝ) (hT : 0 < T)
    (f : ℝ → ℝ) (x : ℝ) (hgap : f 0 < x) :
    ∀ᶠ m in atTop, barrierSite T m 0 f < endpointSite T m 0 x := by
  -- The grid time is exactly zero; both samples use index zero and its parity lattice.
  simpa only [barrierSite, endpointSite, Nat.cast_zero, zero_mul] using
    (eventually_endpointSite_lt T hT (fun _ => 0) hgap)

/-- A strict terminal gap persists between the barrier and endpoint samples, by
`eventually_endpointSite_lt` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem eventually_barrierSite_lt_terminal (T : ℝ) (hT : 0 < T)
    (f : ℝ → ℝ) (x : ℝ) (hgap : f T < x) :
    ∀ᶠ m in atTop, barrierSite T m (m + 1) f < endpointSite T m (m + 1) x := by
  -- The grid time is exactly T; both samples use index m + 1 and its parity lattice.
  have h := eventually_endpointSite_lt T hT (fun m => m + 1) hgap
  filter_upwards [h] with m hm
  have hn : (m + 1 : ℝ) ≠ 0 := by positivity
  simpa only [barrierSite, endpointSite, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ T hn] using hm


/-- The barrier sample has the parity of its grid index, by
`RandomWalk.bridgeCellSite` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierSite_parity (T : ℝ) (m i : ℕ) (f : ℝ → ℝ) :
    Even (barrierSite T m i f - (i : ℤ)) := by
  -- Apply the parity of the common rounding rule.
  exact bridgeCellSite_parity i _ _

/-- Ordered barrier samples remain ordered, by `bridgeCellSite_mono`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierSite_mono (T : ℝ) (hT : 0 < T) (m i : ℕ) (f g : ℝ → ℝ)
    (hfg : f (i * (T / (m + 1))) ≤ g (i * (T / (m + 1)))) :
    barrierSite T m i f ≤ barrierSite T m i g := by
  -- Both samples use the common grid index and its parity lattice.
  exact bridgeCellSite_mono i (by positivity) hfg

/-- The affine combination of two rounded samples is controlled by the cell width
and the oscillation of the barrier, using `barrierSite_error`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrier_affine_error (T : ℝ) (hT : 0 < T) (m i : ℕ) (f : ℝ → ℝ)
    (t w δ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hleft : |f (i * (T / (m + 1))) - f t| ≤ δ)
    (hright : |f ((i + 1 : ℕ) * (T / (m + 1))) - f t| ≤ δ) :
    |(1 - w) * ((barrierSite T m i f : ℝ) * Real.sqrt (T / (m + 1))) +
      w * ((barrierSite T m (i + 1) f : ℝ) * Real.sqrt (T / (m + 1))) - f t| ≤
        2 * Real.sqrt (T / (m + 1)) + δ := by
  -- Bound each rounded node's distance from the value at t.
  have hl : |(barrierSite T m i f : ℝ) * Real.sqrt (T / (m + 1)) - f t| ≤
      2 * Real.sqrt (T / (m + 1)) + δ := by
    calc
      _ ≤ |(barrierSite T m i f : ℝ) * Real.sqrt (T / (m + 1)) -
        f (i * (T / (m + 1)))| + |f (i * (T / (m + 1))) - f t| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (barrierSite_error T hT m i f).le hleft
  have hr : |(barrierSite T m (i + 1) f : ℝ) * Real.sqrt (T / (m + 1)) - f t| ≤
      2 * Real.sqrt (T / (m + 1)) + δ := by
    calc
      _ ≤ |(barrierSite T m (i + 1) f : ℝ) * Real.sqrt (T / (m + 1)) -
        f ((i + 1 : ℕ) * (T / (m + 1)))| + |f ((i + 1 : ℕ) * (T / (m + 1))) - f t| := abs_sub_le _ _
          _
      _ ≤ _ := add_le_add (barrierSite_error T hT m (i + 1) f).le hright
  -- The common affine estimate transfers the node bounds to the cell.
  have h := PathLaws.DL.norm_temporalGridAffine_difference_le
    ((barrierSite T m i f : ℝ) * Real.sqrt (T / (m + 1)))
    ((barrierSite T m (i + 1) f : ℝ) * Real.sqrt (T / (m + 1)))
    (f t) (f t) w (2 * Real.sqrt (T / (m + 1)) + δ) hw0 hw1
    (by simpa only [Real.norm_eq_abs] using hl) (by simpa only [Real.norm_eq_abs] using hr)
  simp only [PathLaws.DL.temporalGridAffine, smul_eq_mul, Real.norm_eq_abs] at h
  have heq : (1 - w) * f t + w * f t = f t := by ring
  rw [heq] at h
  exact h

/-- The physical reach of the walk diverges, using `Real.tendsto_sqrt_atTop`
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_mesh_reach (T : ℝ) (hT : 0 < T) :
    Tendsto (fun m : ℕ => (m + 1 : ℝ) * Real.sqrt (T / (m + 1))) atTop atTop := by
  -- Rewrite the reach as the product of the two square roots.
  have hcoe : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop := by
    have hh : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hlim := (Real.tendsto_sqrt_atTop.comp hcoe).const_mul_atTop (Real.sqrt_pos.2 hT)
  apply hlim.congr'
  filter_upwards with m
  have hn : (0 : ℝ) < m + 1 := by positivity
  have hs : Real.sqrt (m + 1 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div hT.le]
  field_simp
  exact Real.sq_sqrt hn.le


/-- Endpoint displacements eventually lie in the bridge cone, using
`tendsto_endpointSite` and `tendsto_mesh_reach` (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem eventually_endpoint_cone (T : ℝ) (hT : 0 < T) (x y : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      |endpointSite T m (m + 1) y - endpointSite T m 0 x| ≤ (m + 1 : ℤ) := by
  -- The physical displacement converges and therefore stays bounded.
  have hlim := ((tendsto_endpointSite T hT (fun m => m + 1) y).sub
    (tendsto_endpointSite T hT (fun _ => 0) x)).abs
  have hb := hlim.eventually_lt_const (show |y - x| < |y - x| + 1 by linarith)
  -- The physical cone radius tends to infinity.
  have hr := (tendsto_mesh_reach T hT).eventually_gt_atTop (|y - x| + 1)
  filter_upwards [hb, hr] with m hb hr
  have hs : 0 < Real.sqrt (T / (m + 1)) := by positivity
  have hp : |((endpointSite T m (m + 1) y - endpointSite T m 0 x : ℤ) : ℝ)| *
      Real.sqrt (T / (m + 1)) < (m + 1 : ℝ) * Real.sqrt (T / (m + 1)) := by
    rw [← abs_of_pos hs, ← abs_mul]
    push_cast
    simp only [abs_of_pos hs, sub_mul]
    nlinarith only [hb, hr]
  have hc := lt_of_mul_lt_mul_right hp hs.le
  have hd : |endpointSite T m (m + 1) y - endpointSite T m 0 x| < (m + 1 : ℤ) := by
    exact_mod_cast hc
  exact hd.le


/-- The bridge displacement has the parity of the number of steps, by
`bridgeCellSite_parity` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem endpoint_displacement_parity (T : ℝ) (m : ℕ) (x y : ℝ) :
    Even (endpointSite T m (m + 1) y - endpointSite T m 0 x - (m + 1 : ℤ)) := by
  -- Subtract the even parity remainders at the two endpoints.
  have hy := bridgeCellSite_parity (m + 1) (Real.sqrt (T / (m + 1))) y
  have hx := bridgeCellSite_parity 0 (Real.sqrt (T / (m + 1))) x
  change Even (endpointSite T m (m + 1) y - ((m + 1 : ℕ) : ℤ)) at hy
  change Even (endpointSite T m 0 x - (0 : ℤ)) at hx
  convert hy.sub hx using 1
  push_cast
  ring

open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing

/-- The affine pieces between rounded samples on the physical mesh
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
noncomputable def barrierPhysicalCells (T : ℝ) (m : ℕ) (f : ℝ → ℝ)
    (r : Fin (m + 1)) :
    C(Set.Icc (meshTime T (m + 1) r.castSucc) (meshTime T (m + 1) r.succ), ℝ) :=
  ⟨fun t =>
    (1 - (t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) *
        ((barrierSite T m r.val f : ℝ) * Real.sqrt (T / (m + 1))) +
      ((t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) *
        ((barrierSite T m (r.val + 1) f : ℝ) * Real.sqrt (T / (m + 1))), by
    fun_prop⟩

/-- Adjacent rounded affine pieces agree at the common mesh node, using
`barrierPhysicalCells` and `meshTime` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierPhysicalCells_matching (T : ℝ) (hT : 0 < T) (m : ℕ) (f : ℝ → ℝ) :
    AdjacentMatching T (m + 1)
      (physicalCells T hT (m + 1) (by omega) (barrierPhysicalCells T m f)) := by
  -- At a common node, the left weight is one and the right weight is zero.
  intro r s hrs x hr hs hx
  have hd : T / (m + 1 : ℝ) ≠ 0 := by positivity
  have hnode : meshTime T (m + 1) (⟨s.val, by omega⟩ : Fin (m + 2)) -
      meshTime T (m + 1) r.castSucc = T / (m + 1) := by
    simp only [meshTime, Fin.val_castSucc, hrs, Nat.cast_add, Nat.cast_one]
    ring
  change (1 - (x.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) * _ +
      ((x.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) * _ =
    (1 - (x.val - meshTime T (m + 1) s.castSucc) / (T / (m + 1))) * _ +
      ((x.val - meshTime T (m + 1) s.castSucc) / (T / (m + 1))) * _
  rw [hx, hnode]
  have he : meshTime T (m + 1) (⟨s.val, by omega⟩ : Fin (m + 2)) =
      meshTime T (m + 1) s.castSucc := rfl
  rw [he, sub_self, zero_div, div_self hd]
  simp only [sub_self, zero_mul, one_mul, sub_zero, add_zero, zero_add, hrs]

/-- The rounded lower wall obtained by concatenating its physical affine cells
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
noncomputable def barrierInterpolant (T : ℝ) (hT : 0 < T) (m : ℕ) (f : ℝ → ℝ) :
    C(Set.Icc (0 : ℝ) T, ℝ) :=
  concatenate T hT (m + 1) (by omega)
    ⟨physicalCells T hT (m + 1) (by omega) (barrierPhysicalCells T m f),
      barrierPhysicalCells_matching T hT m f⟩

/-- On each physical cell the glued wall is the affine combination of its rounded
samples, by `concatenate_apply` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierInterpolant_cell (T : ℝ) (hT : 0 < T) (m : ℕ) (f : ℝ → ℝ)
    (r : Fin (m + 1)) (t : Set.Icc (0 : ℝ) T) (ht : t ∈ cell T (m + 1) r) :
    barrierInterpolant T hT m f t =
      (1 - (t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) *
        ((barrierSite T m r.val f : ℝ) * Real.sqrt (T / (m + 1))) +
      ((t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) *
        ((barrierSite T m (r.val + 1) f : ℝ) * Real.sqrt (T / (m + 1))) := by
  -- Restrict the concatenation to this cell.
  exact concatenate_apply T hT (m + 1) (by omega) _ r ⟨t, ht⟩

/-- Ordered walls have ordered interpolants, by `barrierSite_mono` and
`concatenate_apply` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem barrierInterpolant_mono (T : ℝ) (hT : 0 < T) (m : ℕ) (f g : ℝ → ℝ)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) T, f t ≤ g t)
    (t : Set.Icc (0 : ℝ) T) : barrierInterpolant T hT m f t ≤
      barrierInterpolant T hT m g t := by
  -- Choose a cell containing the observation time.
  have hc : t ∈ ⋃ r, cell T (m + 1) r := by rw [cell_cover T (m + 1) (by omega)]; trivial
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hc
  have hd : 0 < T / (m + 1 : ℝ) := by positivity
  have hl : meshTime T (m + 1) r.castSucc = r.val * (T / (m + 1)) := by
    simp only [meshTime, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hu : meshTime T (m + 1) r.succ = (r.val + 1 : ℕ) * (T / (m + 1)) := by
    simp only [meshTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have hw0 : 0 ≤ (t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1)) :=
    div_nonneg (sub_nonneg.mpr hr.1) hd.le
  have hw1 : (t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1)) ≤ 1 := by
    apply (div_le_one hd).2
    change meshTime T (m + 1) r.castSucc ≤ t.val ∧ t.val ≤ meshTime T (m + 1) r.succ at hr
    rw [hl, hu] at hr
    rw [hl]
    push_cast at hr
    linarith
  -- The same rounding is monotone at both nodes; affine weights are nonnegative.
  have hleft := barrierSite_mono T hT m r.val f g (hfg _ (by
    rw [← hl]; exact meshTime_mem T hT (m + 1) (by omega) r.castSucc))
  have hright := barrierSite_mono T hT m (r.val + 1) f g (hfg _ (by
    rw [← hu]; exact meshTime_mem T hT (m + 1) (by omega) r.succ))
  have hs := Real.sqrt_nonneg (T / (m + 1))
  have hleft' : (barrierSite T m r.val f : ℝ) ≤ barrierSite T m r.val g := by exact_mod_cast hleft
  have hright' : (barrierSite T m (r.val + 1) f : ℝ) ≤ barrierSite T m (r.val + 1) g := by
    exact_mod_cast hright
  rw [barrierInterpolant_cell T hT m f r t hr, barrierInterpolant_cell T hT m g r t hr]
  simpa only [AffineMap.lineMap_apply_module, smul_eq_mul] using
    (lineMap_mono_endpoints (mul_le_mul_of_nonneg_right hleft' hs)
      (mul_le_mul_of_nonneg_right hright' hs) hw0 hw1)

/-- The rounded interpolants converge uniformly on the physical interval, by
`barrier_affine_error` and compact uniform continuity (Corwin–Hammond §6,
Lemmas 2.6–2.7). -/
theorem barrierInterpolant_uniform (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ t : Set.Icc (0 : ℝ) T,
      |barrierInterpolant T hT m f t - f t.val| < ε := by
  intro ε hε
  -- Compactness supplies one modulus for both endpoints of every cell.
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (by linarith)
  have hmesh := (tendsto_mesh T).eventually_lt_const hδ
  have hsqrt : Tendsto (fun m : ℕ => 2 * Real.sqrt (T / (m + 1))) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_mesh T)).const_mul 2
  have hsmall := hsqrt.eventually_lt_const (show 0 < ε / 2 by linarith)
  filter_upwards [hmesh, hsmall] with m hm hs t
  -- Locate t in a closed cell and bound both node distances by its mesh width.
  have hc : t ∈ ⋃ r, cell T (m + 1) r := by rw [cell_cover T (m + 1) (by omega)]; trivial
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hc
  have hd : 0 < T / (m + 1 : ℝ) := by positivity
  have hl : meshTime T (m + 1) r.castSucc = r.val * (T / (m + 1)) := by
    simp only [meshTime, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hu : meshTime T (m + 1) r.succ = (r.val + 1 : ℕ) * (T / (m + 1)) := by
    simp only [meshTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  change meshTime T (m + 1) r.castSucc ≤ t.val ∧ t.val ≤ meshTime T (m + 1) r.succ at hr
  have hnode : meshTime T (m + 1) r.succ = meshTime T (m + 1) r.castSucc + T / (m + 1) := by
    rw [hl, hu]; push_cast; ring
  have hw0 : 0 ≤ (t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1)) :=
    div_nonneg (sub_nonneg.mpr hr.1) hd.le
  have hw1 : (t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1)) ≤ 1 := by
    apply (div_le_one hd).2
    linarith [hr.2, hnode]
  have hdistl : dist (meshTime T (m + 1) r.castSucc) t.val < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1)]
    linarith [hr.2, hnode]
  have hdistr : dist (meshTime T (m + 1) r.succ) t.val < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    linarith [hr.1, hnode]
  have hleft := hmod _ (meshTime_mem T hT (m + 1) (by omega) r.castSucc) _ t.property hdistl
  have hright := hmod _ (meshTime_mem T hT (m + 1) (by omega) r.succ) _ t.property hdistr
  rw [Real.dist_eq, hl] at hleft
  rw [Real.dist_eq, hu] at hright
  -- Combine the uniform oscillation with the common rounding error.
  have hbound := barrier_affine_error T hT m r.val f t.val
    ((t.val - meshTime T (m + 1) r.castSucc) / (T / (m + 1))) (ε / 2)
    hw0 hw1 hleft.le hright.le
  have heq := barrierInterpolant_cell T hT m f r t hr
  rw [heq]
  linarith

/-- Simultaneous finite-row endpoint gaps, parity, feasibility and comparison follow
from `eventually_endpointSite_lt`, `eventually_endpoint_cone`, and
`endpoint_displacement_parity` (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem eventually_endpoint_mesh_data (T : ℝ) (hT : 0 < T) (n : ℕ)
    (x y : Fin 2 → Fin n → ℝ) (f : Fin 2 → ℝ → ℝ)
    (hx : ∀ e i j, i < j → x e j < x e i)
    (hy : ∀ e i j, i < j → y e j < y e i)
    (hfx : ∀ e i, f e 0 < x e i) (hfy : ∀ e i, f e T < y e i)
    (hxc : ∀ i, x 0 i ≤ x 1 i) (hyc : ∀ i, y 0 i ≤ y 1 i) :
    ∀ᶠ m in atTop,
      (∀ e i j, i < j → endpointSite T m 0 (x e j) < endpointSite T m 0 (x e i)) ∧
      (∀ e i j, i < j → endpointSite T m (m + 1) (y e j) <
        endpointSite T m (m + 1) (y e i)) ∧
      (∀ e i, barrierSite T m 0 (f e) < endpointSite T m 0 (x e i)) ∧
      (∀ e i, barrierSite T m (m + 1) (f e) < endpointSite T m (m + 1) (y e i)) ∧
      (∀ e i, |endpointSite T m (m + 1) (y e i) - endpointSite T m 0 (x e i)| ≤
        (m + 1 : ℤ)) ∧
      (∀ e i, Even (endpointSite T m (m + 1) (y e i) -
        endpointSite T m 0 (x e i) - (m + 1 : ℤ))) ∧
      (∀ e i k, Even (endpointSite T m k (x e i) - (k : ℤ))) ∧
      (∀ e i k, Even (endpointSite T m k (y e i) - (k : ℤ))) ∧
      (∀ e k, Even (barrierSite T m k (f e) - (k : ℤ))) ∧
      (∀ i, endpointSite T m 0 (x 0 i) ≤ endpointSite T m 0 (x 1 i)) ∧
      (∀ i, endpointSite T m (m + 1) (y 0 i) ≤ endpointSite T m (m + 1) (y 1 i)) := by
  -- Finiteness makes all strict endpoint gaps simultaneous.
  have hxl : ∀ᶠ m in atTop, ∀ e i j, i < j →
      endpointSite T m 0 (x e j) < endpointSite T m 0 (x e i) := by
    apply eventually_all.2; intro e
    apply eventually_all.2; intro i
    apply eventually_all.2; intro j
    by_cases hij : i < j
    · exact (eventually_endpointSite_lt T hT (fun _ => 0) (hx e i j hij)).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)
  have hyl : ∀ᶠ m in atTop, ∀ e i j, i < j →
      endpointSite T m (m + 1) (y e j) < endpointSite T m (m + 1) (y e i) := by
    apply eventually_all.2; intro e
    apply eventually_all.2; intro i
    apply eventually_all.2; intro j
    by_cases hij : i < j
    · exact (eventually_endpointSite_lt T hT (fun m => m + 1) (hy e i j hij)).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)
  -- The barrier gaps and the bridge cone also hold simultaneously for all rows.
  have hfl := eventually_all.2 fun e => eventually_all.2 fun i =>
    eventually_barrierSite_lt_initial T hT (f e) (x e i) (hfx e i)
  have hfr := eventually_all.2 fun e => eventually_all.2 fun i =>
    eventually_barrierSite_lt_terminal T hT (f e) (y e i) (hfy e i)
  have hc := eventually_all.2 fun e => eventually_all.2 fun i =>
    eventually_endpoint_cone T hT (x e i) (y e i)
  filter_upwards [hxl, hyl, hfl, hfr, hc] with m hxl hyl hfl hfr hc
  refine ⟨hxl, hyl, hfl, hfr, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Parity is exact, and common-cell rounding preserves weak comparison.
  · exact fun e i => endpoint_displacement_parity T m (x e i) (y e i)
  · exact fun e i k => bridgeCellSite_parity k _ _
  · exact fun e i k => bridgeCellSite_parity k _ _
  · exact fun e k => barrierSite_parity T m k (f e)
  · exact fun i => bridgeCellSite_mono 0 (by positivity) (hxc i)
  · exact fun i => bridgeCellSite_mono (m + 1) (by positivity) (hyc i)

end PathLaws.AvoidingWalk
