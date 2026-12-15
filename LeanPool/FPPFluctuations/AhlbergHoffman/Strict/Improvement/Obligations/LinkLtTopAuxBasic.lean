/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallCrossingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.LatticePeriods
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.WalkBounds

/-! # Horizontal coordinates and finite words for link nonemptiness -/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Improvement.LinkLtTopAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The shear making the nominal walls vertical. -/
def shear (s : ℝ) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 - s * x 1, x 1]
  invFun x := ![x 0 + s * x 1, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Road-frame coordinates after applying the shear with slope parameter `g.s`. -/
def coords (g : RoadGeometry f) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  g.frame.trans (shear g.s)

theorem coords_zero (g : RoadGeometry f) (x : Plane) :
    coords g x 0 = g.frame x 0 - (g.s : ℝ) * g.frame x 1 := rfl

theorem coords_one (g : RoadGeometry f) (x : Plane) : coords g x 1 = g.frame x 1 := rfl

theorem uyCoord_eq (g : RoadGeometry f) (x : Plane) : uyCoord g x = coords g x := by
  have hd := WallStripAux.one_sub_sq_ne_zero g
  ext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · change (1 - (g.s : ℝ)^2) * ((g.frame x 0 - (g.s : ℝ) * g.frame x 1) /
      (1 - (g.s : ℝ)^2)) = g.frame x 0 - (g.s : ℝ) * g.frame x 1
    exact mul_div_cancel₀ _ hd
  · change (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / (1 - (g.s : ℝ)^2) +
      (g.s : ℝ) * ((g.frame x 0 - (g.s : ℝ) * g.frame x 1) / (1 - (g.s : ℝ)^2)) = g.frame x 1
    field_simp
    ring

theorem coords_directionB (g : RoadGeometry f) : coords g (directionB g) = ![0, 1] := by
  ext i
  fin_cases i <;> simp [coords, shear, WallStripAux.frame_directionB]

theorem coords_directionA (g : RoadGeometry f) : coords g (directionA g) = ![1 - (g.s : ℝ)^2,
  (g.s : ℝ)] := by
  ext i
  fin_cases i <;> simp [coords, shear, WallStripAux.frame_directionA, pow_two]

theorem coords_frameV (g : RoadGeometry f) : coords g (frameV g) = ![1, 0] := by
  ext i
  fin_cases i <;> simp [coords, shear, frameV]

theorem coords_bound (g : RoadGeometry f) (x : Plane) (i : Fin 2) :
    |coords g x i| ≤ 2 * ‖g.frame x‖ := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  have h0 : |g.frame x 0| ≤ ‖g.frame x‖ := by simpa using norm_le_pi_norm (g.frame x) 0
  have h1 : |g.frame x 1| ≤ ‖g.frame x‖ := by simpa using norm_le_pi_norm (g.frame x) 1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [coords_zero]
    calc |g.frame x 0 - (g.s : ℝ) * g.frame x 1|
        ≤ |g.frame x 0| + |(g.s : ℝ) * g.frame x 1| := abs_sub _ _
      _ ≤ 2 * ‖g.frame x‖ := by
        rw [abs_mul, abs_of_pos hs]
        nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, norm_nonneg (g.frame x)]
  · rw [coords_one]
    linarith [norm_nonneg (g.frame x)]

/-- Integer translation of a finite word. -/
def shiftWord {a b : ℤ × ℤ} (γ : grid.Walk a b) (z : ℤ × ℤ) : grid.Walk (a + z) (b + z) :=
  γ.map (Bridge.shiftIso z).toHom

theorem mem_shiftWord {a b : ℤ × ℤ} (γ : grid.Walk a b) (z v : ℤ × ℤ) :
    v ∈ (shiftWord γ z).support ↔ ∃ w ∈ γ.support, w + z = v := by
  change v ∈ (γ.map (Bridge.shiftIso z).toHom).support ↔ _
  rw [SimpleGraph.Walk.support_map]
  exact List.mem_map

/-- A finite word with its order information retained. -/
def WordBounds (U : (ℤ × ℤ) → ℝ) (lo hi e : ℝ) {a b : ℤ × ℤ} (γ : grid.Walk a b) : Prop :=
  (∀ v ∈ γ.support, lo - e ≤ U v ∧ U v ≤ hi + e) ∧
    γ.support.Pairwise (fun v w => U v - 2 * e ≤ U w)

theorem WordBounds.append {U : (ℤ × ℤ) → ℝ} {lo mid hi e : ℝ}
    {a b c : ℤ × ℤ} {γ : grid.Walk a b} {δ : grid.Walk b c}
    (hγ : WordBounds U lo mid e γ) (hδ : WordBounds U mid hi e δ)
    (hl : lo ≤ mid) (hh : mid ≤ hi) : WordBounds U lo hi e (γ.append δ) := by
  constructor
  · intro v hv
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hv with hv | hv
    · obtain ⟨h1, h2⟩ := hγ.1 v hv
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hδ.1 v hv
      constructor <;> linarith
  · rw [SimpleGraph.Walk.support_append]
    apply List.pairwise_append.2
    refine ⟨hγ.2, hδ.2.sublist (List.tail_sublist _), ?_⟩
    intro v hv w hw
    have h1 := (hγ.1 v hv).2
    have h2 := (hδ.1 w (List.mem_of_mem_tail hw)).1
    linarith

/-- Bounds and drawdown survive passage to a subword. -/
theorem WordBounds.sublist {U : (ℤ × ℤ) → ℝ} {lo hi e : ℝ}
    {a b c d : ℤ × ℤ} {γ : grid.Walk a b} {δ : grid.Walk c d}
    (hγ : WordBounds U lo hi e γ) (hδ : δ.support.Sublist γ.support) :
    WordBounds U lo hi e δ :=
  ⟨fun v hv => hγ.1 v (hδ.subset hv), hγ.2.sublist hδ⟩

/-- Concatenating translated periods preserves a uniform transverse error and drawdown. -/
theorem repeat_word (U Y : (ℤ × ℤ) →+ ℝ) (z base : ℤ × ℤ) (δ : grid.Walk 0 z)
    (q E : ℝ) (hq : 0 ≤ q) (hE : 0 ≤ E) (hz : U z = q) (hyz : Y z = 0)
    (hδ : ∀ v ∈ δ.support, |U v| ≤ E ∧ |Y v| ≤ E) (m : ℕ) :
    ∃ γ : grid.Walk base (base + m • z),
      WordBounds U (U base) (U base + m * q) E γ ∧
        ∀ v ∈ γ.support, |Y v - Y base| ≤ E := by
  induction m with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), ?_, ?_⟩
    · constructor
      · intro v hv
        have : v = base := by simpa using hv
        subst v
        simp only [Nat.cast_zero, zero_mul, add_zero]
        constructor <;> linarith
      · simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.pairwise_singleton]
    · intro v hv
      have : v = base := by simpa using hv
      subst v
      simpa using hE
  | succ m ih =>
    obtain ⟨γ, hγ, hY⟩ := ih
    let off := base + m • z
    let δ' : grid.Walk (base + m • z) (base + (m + 1) • z) :=
      (shiftWord δ off).copy (by simp [off]) (by simp only [off, add_nsmul, one_nsmul]; abel)
    have hmem (v : ℤ × ℤ) (hv : v ∈ δ'.support) : ∃ w ∈ δ.support, w + off = v := by
      apply (mem_shiftWord δ off v).1
      simpa only [δ', SimpleGraph.Walk.support_copy] using hv
    have hUoff : U off = U base + m * q := by
      rw [show off = base + m • z from rfl, map_add, map_nsmul, hz]
      simp only [nsmul_eq_mul]
    have hYoff : Y off = Y base := by simp only [off, map_add, map_nsmul, hyz, nsmul_zero, add_zero]
    have hδ' : WordBounds U (U base + m * q) (U base + ((m + 1 : ℕ) : ℝ) * q) E δ' := by
      constructor
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := hmem v hv
        have h := abs_le.1 (hδ w hw).1
        rw [map_add, hUoff]
        push_cast
        constructor <;> nlinarith
      · apply List.pairwise_iff_getElem.2
        intro i j hi hj _
        obtain ⟨v, hv, he⟩ := hmem δ'.support[i] (List.getElem_mem hi)
        obtain ⟨w, hw, he'⟩ := hmem δ'.support[j] (List.getElem_mem hj)
        rw [← he, ← he']
        simp only [map_add]
        have hv' := abs_le.1 (hδ v hv).1
        have hw' := abs_le.1 (hδ w hw).1
        linarith
    refine ⟨γ.append δ', hγ.append hδ' ?_ ?_, ?_⟩
    · have := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hq
      linarith
    · push_cast; linarith
    · intro v hv
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hv with hv | hv
      · exact hY v hv
      · obtain ⟨w, hw, rfl⟩ := hmem v hv
        simpa only [map_add, hYoff, add_sub_cancel_right] using (hδ w hw).2

end AhlbergHoffman.Strict.Improvement.LinkLtTopAux
