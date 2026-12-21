/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetOccupationSandwich
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetRescaledSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetSourceWindow
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDifferenceCoupling

import Mathlib.Tactic

/-! # Airy sheet coupled increments -/

@[expose] public section

open Filter PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- DOV L:sheet-lem, E:mono-mono to E:SS: for `j + 1` rows out of `n + 1`,
 the physical cut has rank `j + 1`, and bottom-to-top order reverses the
 top-to-bottom indices used in `airySheetDescendingRows`. -/
theorem airy_sheet_suffix_indices (n j : ℕ) (hj : j ≤ n)
    (i : Fin (j + 1)) :
    (n + 1) - (n - j) = j + 1 ∧
      n - (n - j + i.val) = j - i.val := by
  -- Subtract the bottom cut from the total number of physical rows.
  have hi := i.isLt
  constructor <;> omega

/-- The physical suffix in DOV E:Sn uses precisely the first `j + 1`
top-indexed melon rows in the descending order of `airySheetDescendingRows`. -/
theorem airy_sheet_suffix_row (n j : ℕ) (hj : j ≤ n)
    (w : Fin (n + 1) → C(ℝ, ℝ))
    (i : Fin (n - (n - j) + 1)) :
    rowSlice (fun a => w a.rev) ⟨n - j, by omega⟩ ⟨n, by omega⟩
      (by simp only [Fin.le_def]; omega) i =
        w ⟨j - i.val, by have := i.isLt; omega⟩ := by
  -- Reverse the ambient bottom-indexed row to its top-indexed melon row.
  unfold rowSlice
  dsimp only
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  have hcard : n - (n - j) = j := by omega
  have hi : i.val < j + 1 := by simpa [hcard] using i.isLt
  have h := (airy_sheet_suffix_indices n j hj ⟨i.val, hi⟩).2
  simp only at h
  omega

/-- DOV L:sheet-lem, E:mono-mono to E:Sn: cancellation on the full
physical row slice, followed by the actual affine clock and the coefficient
`2` in the centered finite suffix readout. -/
theorem airy_sheet_finite_suffix_cancellation (n j : ℕ) (hj : j ≤ n)
    (N : ℕ+) (w : Fin (n + 1) → NonnegativePath)
    (s y z x₁ x x₂ R : ℝ) (hsy : s ≤ y) (hsz : s ≤ z)
    (hleft : x₁ ≤ x) (hright : x ≤ x₂)
    (hyz : rescaledMelonTime N y < rescaledMelonTime N z)
    (h₁y : x₁ ≤ rescaledMelonTime N y) (hxy : x ≤ rescaledMelonTime N y)
    (hxz : x ≤ rescaledMelonTime N z) (h₂z : x₂ ≤ rescaledMelonTime N z)
    (ht₁ : rescaledMelonTime N s ∈ Set.Icc x₁ (rescaledMelonTime N y))
    (htx : rescaledMelonTime N s ∈ Set.Icc x (rescaledMelonTime N y))
    (ht₂ : rescaledMelonTime N s ∈ Set.Icc x₂ (rescaledMelonTime N z))
    (hty : rescaledMelonTime N s < rescaledMelonTime N y)
    (p : Path n (n + 1) ⟨(x₁, rescaledMelonTime N y), h₁y⟩)
    (q : Path n (n + 1) ⟨(x, rescaledMelonTime N y), hxy⟩)
    (v : Path n (n + 1) ⟨(x₂, rescaledMelonTime N z), h₂z⟩)
    (hp : HasJumpTimes p (greatestOptimizer (rowSlice (fun a =>
      (w a.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp)) _))
    (hq : HasJumpTimes q (greatestOptimizer (rowSlice (fun a =>
      (w a.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp)) _))
    (hv : HasJumpTimes v (greatestOptimizer (rowSlice (fun a =>
      (w a.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp)) _))
    (u : Fin (n + 1))
    (ho₁ : pathOccupies 0 (Fin.last n) ⟨(x₁, rescaledMelonTime N y), h₁y⟩ (greatestOptimizer
      (rowSlice (fun a =>
      (w a.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp)) ⟨(x₁,
        rescaledMelonTime N y), h₁y⟩) R u)
    (ho₂ : pathOccupies 0 (Fin.last n) ⟨(x₂, rescaledMelonTime N z), h₂z⟩ (greatestOptimizer
      (rowSlice (fun a =>
      (w a.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp)) ⟨(x₂,
        rescaledMelonTime N z), h₂z⟩) R u)
    (hneq : p.val ⟨rescaledMelonTime N s, ht₁⟩ ≠ q.val ⟨rescaledMelonTime N s, htx⟩)
    (hlo : p.val ⟨rescaledMelonTime N s, ht₁⟩ < (n + 1 : ℤ) - ((n - j : ℕ) : ℤ))
    (hhi : (n + 1 : ℤ) - ((n - j : ℕ) : ℤ) < v.val ⟨rescaledMelonTime N s, ht₂⟩) :
    rescaledMelonScale N *
      (lastPassage (rowSlice (fun a => (w a.rev).comp
          ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp))
          ⟨(x, rescaledMelonTime N z), hxz⟩ -
       lastPassage (rowSlice (fun a => (w a.rev).comp
          ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp))
          ⟨(x, rescaledMelonTime N y), hxy⟩) -
        2 * (z - y) * (N : ℝ) ^ (1 / 3 : ℝ) =
      lastPassage (fun i : Fin (j + 1) => rescaledBrownianMelonRow N
          (w ⟨j - i.val, by have := i.isLt; omega⟩)) ⟨(s, z), hsz⟩ -
      lastPassage (fun i : Fin (j + 1) => rescaledBrownianMelonRow N
          (w ⟨j - i.val, by have := i.isLt; omega⟩)) ⟨(s, y), hsy⟩ := by
  -- The full slice and the cut row give the physical cancellation.
  have hc := greatestOptimizer_occupation_sandwich_cancellation
    (fun a => (w a.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩)
    (l := 0) (r := Fin.last n) (k := ⟨n - j, by omega⟩) (w := u)
    (by simp) (by simp only [Fin.le_def, Fin.val_last]; omega) x₁ x x₂ (rescaledMelonTime N y)
    (rescaledMelonTime N z) (rescaledMelonTime N s) R hleft hright hyz
    h₁y hxy hxz h₂z ht₁ htx ht₂ hty p q v hp hq hv ho₁ ho₂ hneq hlo hhi
  -- Identify the reversed suffix and its affine clock with the rescaled rows.
  have hd := lastPassage_rescaled_suffix_difference N
    (fun i : Fin (j + 1) => w ⟨j - i.val, by have := i.isLt; omega⟩) hsy hsz
  have hcard : n - (n - j) = j := by
    have h := (airy_sheet_suffix_indices n j hj ⟨0, by omega⟩).1
    omega
  rw [hc]
  dsimp only at hd
  simp only [affineTimeInterval, rescaledMelonTime] at hd ⊢
  convert hd.symm using 1
  congr 4
  · apply (Fin.heq_fun_iff (by simpa only [Fin.val_last] using congrArg Nat.succ hcard)).2
    intro i
    exact airy_sheet_suffix_row n j hj (fun a => (w a).comp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩) i
  · apply Subtype.ext
    simp only [Prod.mk.injEq]
    constructor <;> ring
  · apply (Fin.heq_fun_iff (by simpa only [Fin.val_last] using congrArg Nat.succ hcard)).2
    intro i
    exact airy_sheet_suffix_row n j hj (fun a => (w a).comp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩) i
  · apply Subtype.ext
    simp only [Prod.mk.injEq]
    constructor <;> ring

/-- DOV E:Sn, left side: the sheet increment at the central start in the
physical window, with the height scale and the drift difference. -/
noncomputable def airySheetFiniteIncrement {n : ℕ} (N : ℕ+)
    (w : Fin (n + 1) → NonnegativePath) (a y z : ℝ)
    (_ha : 0 ≤ a) (hy : a ≤ rescaledMelonTime N y) (hz : a ≤ rescaledMelonTime N z) : ℝ :=
  let f := rowSlice (fun i => (w i.rev).comp
    ⟨Real.toNNReal, continuous_real_toNNReal⟩) 0 (Fin.last n) (by simp)
  rescaledMelonScale N *
    (lastPassage f ⟨(a, rescaledMelonTime N z), hz⟩ -
      lastPassage f ⟨(a, rescaledMelonTime N y), hy⟩) -
    2 * (z - y) * (N : ℝ) ^ (1 / 3 : ℝ)

/-- The number of melon rows along the coupled sequence in DOV E:Sn. -/
def coupledSize (n : ℕ → ℕ) (m : ℕ) : ℕ+ :=
  ⟨n m + 1, Nat.zero_lt_succ _⟩

/-- The rescaled source coordinate in DOV L:sheet-lem, expressed in physical time. -/
noncomputable def airySheetPhysicalStart (N : ℕ+) (x : ℝ) : ℝ :=
  2 * x * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The three terminal coordinates in DOV E:mono-mono, in left, center, right order. -/
def airySheetSourceEnd (y z : ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then z else y

/-- The inverse affine clock for the jump times in DOV E:pi-tt. -/
noncomputable def airySheetClockInverse (N : ℕ+) (u : ℝ) : ℝ :=
  (u - 1) / (2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))

section Coupling

variable (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
  (w : ∀ m, Fin (n m + 1) → NonnegativePath)
  (x : Fin 3 → ℝ) (y z : ℝ)
  (hx : ∀ i, 0 < x i) (h01 : x 0 < x 1) (h12 : x 1 < x 2) (hyz : y < z)
  (hwindow : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
    rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i))

/-- The three physical intervals used by the greatest paths in DOV E:mono-mono. -/
noncomputable def coupledWindow (i : Fin 3) (m : ℕ) : TimeInterval :=
  ⟨(airySheetPhysicalStart (coupledSize n m) (x i),
    rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i)), hwindow i m⟩

/-- The greatest jump tuples of the full finite melon in DOV E:pi-tt. -/
noncomputable def coupledJumps (i : Fin 3) (m : ℕ) :
    jumpSimplex (n m) (coupledWindow n x y z hwindow i m) :=
  greatestOptimizer
    (rowSlice (fun i => (w m i.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩)
      0 (Fin.last (n m)) (by simp)) (coupledWindow n x y z hwindow i m)

/-- The central scaled sheet increment along the coupled sequence in DOV E:Sn. -/
noncomputable def coupledIncrement (hx : ∀ i, 0 < x i) (m : ℕ) : ℝ :=
  airySheetFiniteIncrement (coupledSize n m) (w m)
    (airySheetPhysicalStart (coupledSize n m) (x 1)) y z
    (by unfold airySheetPhysicalStart; have := hx 1; positivity) (hwindow 1 m) ((hwindow 1 m).trans
      (rescaledMelonTime_strictMono _ hyz).le)

variable (J : Fin 3 → ℕ → ℕ → ℝ) (Z : Fin 3 → ℕ → ℝ)
  (hjump : ∀ i m j (hj : j < n m),
    J i m j = airySheetClockInverse (coupledSize n m)
      ((coupledJumps n w x y z hwindow i m).val (⟨j, hj⟩ : Fin (n m)).rev))
  (hjumpLim : ∀ i j, Tendsto (fun m => J i m j) atTop (𝓝 (Z i j)))
  (hasym : ∀ i, Tendsto (fun k => Z i k / Real.sqrt k) atTop
    (𝓝 (-1 / Real.sqrt (2 * x i))))
  (hmeet : ∀ᶠ m in atTop, ∃ R u,
    pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hwindow 0 m)
      (coupledJumps n w x y z hwindow 0 m) R u ∧
    pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hwindow 2 m)
      (coupledJumps n w x y z hwindow 2 m) R u)
  (F : ℕ → LineEnsemble)
  (hrows : ∀ m (i : Fin (n m + 1)),
    F m i.val = rescaledBrownianMelonRow (coupledSize n m) (w m i))

include hn h01 h12 hyz hjump hjumpLim hasym hmeet hrows

/-- DOV E:mono-mono to E:Sn: along the coupled sequence, the finite
sheet increment equals the finite suffix difference on the nested tails. -/
theorem eventually_airy_sheet_finite_increment :
    ∀ᶠ j : ℕ in atTop, ∃
      (hy : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x 1)) ≤ y)
      (hz : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x 1)) ≤ z),
      ∀ᶠ m in atTop, coupledIncrement n w x y z hyz hwindow hx m =
        airySheetLevelDifference j (x 1) y z (hx 1) hy hz (F m) := by
  classical
  -- Realize the greatest jump tuples as finite paths on the three physical windows.
  let p (i : Fin 3) (m : ℕ) :=
    Classical.choose (jump_tuple_has_path (n m + 1 : ℤ) (coupledJumps n w x y z hwindow i m))
  have hp (i : Fin 3) (m : ℕ) : HasJumpTimes (p i m) (coupledJumps n w x y z hwindow i m) :=
    Classical.choose_spec (jump_tuple_has_path (n m + 1 : ℤ) (coupledJumps n w x y z hwindow i m))
  have hsize : Tendsto (fun m => (coupledSize n m : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
    intro m
    change (n m : ℝ) ≤ ((n m + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ (n m)
  have hfinish (i : Fin 3) : y ≤ airySheetSourceEnd y z i := by
    unfold airySheetSourceEnd
    split <;> first | exact hyz.le | exact le_rfl
  -- The source windows contain the affine image of the common observation time.
  have hobs : ∀ᶠ k : ℕ in atTop, ∀ᶠ m in atTop,
      ∃ s : ∀ i, Set.Icc (coupledWindow n x y z hwindow i m).val.1
          (coupledWindow n x y z hwindow i m).val.2,
        ∀ i, airySheetClockInverse (coupledSize n m) (s i).val = -Real.sqrt ((k : ℝ) / (2 * x 1))
          := by
    filter_upwards [eventually_airy_sheet_observation_source_windows (coupledSize n) hsize (hx 1)
      x (airySheetSourceEnd y z) hfinish] with k hk
    filter_upwards [hk] with m hm
    exact ⟨fun i => ⟨_, hm i⟩, fun _ => (airy_sheet_observation_inverse (coupledSize n m)).2 _⟩
  -- Reversed finite simplex coordinates are antitone, and their limits inherit this.
  have hmono (i : Fin 3) : Antitone (Z i) := by
    intro j k hjk
    apply le_of_tendsto_of_tendsto (hjumpLim i k) (hjumpLim i j)
    filter_upwards [hn.eventually_gt_atTop k] with m hm
    have hj : j < n m := lt_of_le_of_lt hjk hm
    rw [hjump i m k hm, hjump i m j hj]
    apply (airy_sheet_observation_inverse (coupledSize n m)).1.monotone
    apply (coupledJumps n w x y z hwindow i m).property.2
    simp only [Fin.le_def, Fin.val_rev]
    omega
  have hsep := eventually_airy_sheet_finite_rank_separation n hn
    (coupledWindow n x y z hwindow) p (coupledJumps n w x y z hwindow) hp
    (fun _ m => airySheetClockInverse (coupledSize n m))
    (fun _ m => (airy_sheet_observation_inverse (coupledSize n m)).1)
    J Z x hx h01 h12 hmono hasym hobs hjump hjumpLim
  -- Shift from the one-based rank to the zero-based suffix level.
  have hshift := (tendsto_add_atTop_nat 1).eventually
    ((airy_sheet_source_time_tendsto (hx 1)).eventually_lt_atBot y)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hsep, hshift] with j hj hs
  let s := -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x 1))
  have hsy : s < y := hs
  have hsz : s ≤ z := (hsy.trans hyz).le
  refine ⟨hsy.le, hsz, ?_⟩
  filter_upwards [hj, hmeet, hn.eventually_ge_atTop j] with m hm hmeeting hjn
  obtain ⟨q, hq, hne, hlo, hhi⟩ := hm
  obtain ⟨R, u, ho₁, ho₂⟩ := hmeeting
  -- Invert the common clock and identify the cut rank in physical coordinates.
  have htime (i : Fin 3) : (q i).val = rescaledMelonTime (coupledSize n m) s :=
    (airy_sheet_observation_inverse (coupledSize n m)).1.injective
      ((hq i).trans ((airy_sheet_observation_inverse (coupledSize n m)).2 s).symm)
  have hcut : (n m + 1 : ℤ) - ((n m - j : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) := by
    have h := (airy_sheet_suffix_indices (n m) j hjn ⟨0, by omega⟩).1
    omega
  have hpoint (i : Fin 3) :
      rescaledMelonTime (coupledSize n m) s ∈ Set.Icc (coupledWindow n x y z hwindow i m).val.1
        (coupledWindow n x y z hwindow i m).val.2 :=
    htime i ▸ (q i).property
  have hqeq (i : Fin 3) : q i = ⟨_, hpoint i⟩ := Subtype.ext (htime i)
  have hstart {a b : Fin 3} (h : x a ≤ x b) :
      airySheetPhysicalStart (coupledSize n m) (x a) ≤
        airySheetPhysicalStart (coupledSize n m) (x b) := by
    unfold airySheetPhysicalStart
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (by positivity)
  -- Use the actual outer meeting at this same finite size to cancel the prefix.
  have hc := airy_sheet_finite_suffix_cancellation (n m) j hjn (coupledSize n m) (w m)
    s y z (airySheetPhysicalStart (coupledSize n m) (x 0))
    (airySheetPhysicalStart (coupledSize n m) (x 1))
    (airySheetPhysicalStart (coupledSize n m) (x 2)) R hsy.le hsz
    (hstart h01.le) (hstart h12.le) (rescaledMelonTime_strictMono _ hyz)
    (hwindow 0 m) (hwindow 1 m)
    ((hwindow 1 m).trans (rescaledMelonTime_strictMono _ hyz).le) (hwindow 2 m)
    (hpoint 0) (hpoint 1) (hpoint 2) (rescaledMelonTime_strictMono _ hsy)
    (p 0 m) (p 1 m) (p 2 m) (hp 0 m) (hp 1 m) (hp 2 m) u ho₁ ho₂
    (by rw [hqeq 0, hqeq 1] at hne; exact hne.ne)
    (by rw [hqeq 0] at hlo; rw [hcut]; exact hlo)
    (by rw [hqeq 2] at hhi; rw [hcut]; exact hhi)
  -- Rewrite the chronological suffix as the coupled descending profiles.
  have hr : (fun i : Fin (j + 1) => rescaledBrownianMelonRow (coupledSize n m)
      (w m ⟨j - i.val, by have := i.isLt; omega⟩)) = airySheetDescendingRows j (F m) := by
    funext i
    exact (hrows m ⟨j - i.val, by have := i.isLt; omega⟩).symm
  rw [hr] at hc
  exact hc

/-- DOV E:SS: for a coupled profile and sheet limit, the increment agrees
with the backward last-passage difference at every sufficiently large level. -/
theorem eventually_airy_sheet_coupled_increments
    (L : LineEnsemble) (S : C(ℝ × ℝ, ℝ))
    (hprofiles : ∀ i, Tendsto (fun m => F m i) atTop (𝓝 (L i)))
    (hsheet : Tendsto (coupledIncrement n w x y z hyz hwindow hx) atTop
      (𝓝 (S (x 1, z) - S (x 1, y)))) :
    ∀ᶠ j : ℕ in atTop, ∃
      (hy : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x 1)) ≤ y)
      (hz : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x 1)) ≤ z),
        S (x 1, z) - S (x 1, y) = airySheetLevelDifference j (x 1) y z (hx 1) hy hz L := by
  -- Fix a large rank and use the finite equality along its own size tail.
  have hfinite := eventually_airy_sheet_finite_increment n hn w x y z hx h01 h12 hyz
    hwindow J Z hjump hjumpLim hasym hmeet F hrows
  filter_upwards [hfinite] with j hj
  obtain ⟨hy, hz, heq⟩ := hj
  refine ⟨hy, hz, ?_⟩
  -- At this fixed rank, only the finitely many descending coordinates are needed.
  have hdesc : Tendsto (fun m => airySheetDescendingRows j (F m)) atTop
      (𝓝 (airySheetDescendingRows j L)) :=
    tendsto_pi_nhds.mpr fun i => hprofiles (j - i.val)
  have hsuffix := tendsto_lastPassage_suffix_difference
    (fun m => airySheetDescendingRows j (F m)) (airySheetDescendingRows j L) hdesc hy hz
  -- The scaled sheet and the suffix have the same limit by eventual equality.
  exact tendsto_nhds_unique_of_eventuallyEq hsheet hsuffix heq

end Coupling

end PathLaws.DL

end
