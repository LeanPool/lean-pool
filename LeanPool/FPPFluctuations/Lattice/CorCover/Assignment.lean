/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorCover.Family
public import LeanPool.FPPFluctuations.Lattice.CorCover.Interpolant
public import LeanPool.FPPFluctuations.Lattice.CorCover.Dyadic
import LeanPool.FPPFluctuations.Lattice.CorCover.ChordBounds
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring

/-! Rounding a walk to a record at a scale with small mean chord error. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private noncomputable def roundGrid {m : ℕ} (f : ℝ → ℝ) (s w : ℝ) (i : Fin (m + 1)) : ℤ :=
  ⌊f ((i.val : ℝ) * s) / w⌋

private theorem roundGrid_error {m : ℕ} (f : ℝ → ℝ) {s w : ℝ} (hw : 0 < w)
    (i : Fin (m + 1)) :
    |f ((i.val : ℝ) * s) - w * roundGrid f s w i| ≤ w := by
  let z := f ((i.val : ℝ) * s)
  have hlo := (le_div_iff₀ hw).mp (Int.floor_le (z / w))
  have hhi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (z / w))
  change |z - w * (⌊z / w⌋ : ℤ)| ≤ w
  rw [abs_le]
  constructor <;> linarith only [hlo, hhi]

private theorem roundGrid_zero {m : ℕ} {f : ℝ → ℝ} {s w : ℝ} (hf : f 0 = 0) :
    roundGrid (m := m) f s w 0 = 0 := by
  simp [roundGrid, hf]

private theorem cover_next_parameter {m : ℕ} (s : ℝ) (i : Fin m) :
    (i.succ.val : ℝ) * s = (i.val : ℝ) * s + s := by
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem roundGrid_step {m : ℕ} {f : ℝ → ℝ} {L η s : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hs : 0 < s)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) (i : Fin m) :
    |(η * s) * roundGrid f s (η * s) i.succ -
      (η * s) * roundGrid f s (η * s) i.castSucc| ≤ (L + 2) * s := by
  let x := roundGrid (m := m) f s (η * s)
  have hw := mul_pos hη hs
  have ha := roundGrid_error f (s := s) hw i.castSucc
  have hb := roundGrid_error f (s := s) hw i.succ
  have hi := hf ((i.castSucc.val : ℝ) * s) ((i.succ.val : ℝ) * s)
  rw [cover_next_parameter, Fin.val_castSucc, add_sub_cancel_left, abs_of_pos hs] at hi
  have hstep := (abs_sub_le (η * s * x i.succ) (f ((i.succ.val : ℝ) * s))
    (η * s * x i.castSucc)).trans
    (add_le_add (by simpa only [abs_sub_comm] using hb)
      (abs_sub_le (f ((i.succ.val : ℝ) * s)) (f ((i.castSucc.val : ℝ) * s))
        (η * s * x i.castSucc)))
  have hsη := mul_le_of_le_one_left hs.le hη₁
  rw [cover_next_parameter, Fin.val_castSucc] at hstep
  rw [Fin.val_castSucc] at ha
  change |η * s * x i.succ - η * s * x i.castSucc| ≤ (L + 2) * s
  have ha' : |f (i.val * s) - η * s * x i.castSucc| ≤ η * s := ha
  nlinarith only [hstep, ha', hi, hsη]

private theorem roundGrid_step_mem {m : ℕ} {f : ℝ → ℝ} {L η s : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hs : 0 < s)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) (i : Fin m) :
    roundGrid f s (η * s) i.succ - roundGrid f s (η * s) i.castSucc ∈
      Finset.Icc (-(corCoverGridBound L η : ℤ)) (corCoverGridBound L η) := by
  let z := roundGrid f s (η * s) i.succ - roundGrid f s (η * s) i.castSucc
  have he := roundGrid_step hη hη₁ hs hf i
  rw [← mul_sub, ← Int.cast_sub, abs_mul, abs_of_pos (mul_pos hη hs)] at he
  change η * s * |(z : ℝ)| ≤ (L + 2) * s at he
  have hz : |(z : ℝ)| ≤ (L + 2) / η := by
    apply (le_div_iff₀ hη).mpr
    apply le_of_mul_le_mul_right _ hs
    convert he using 1
    ring
  have hceil : |(z : ℝ)| ≤ (corCoverGridBound L η : ℝ) := hz.trans (Nat.le_ceil _)
  have hzi : |z| ≤ (corCoverGridBound L η : ℤ) := by exact_mod_cast hceil
  rw [Finset.mem_Icc]
  exact abs_le.mp hzi

private theorem exists_coverInterval {m : ℕ} (hm : 0 < m) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ m * s) :
    ∃ (i : Fin m) (u : Icc (0 : ℝ) 1), t = (i.val : ℝ) * s + u.val * s := by
  let p := t / s
  have hp0 : 0 ≤ p := div_nonneg ht hs.le
  have hpm : p ≤ m := (div_le_iff₀ hs).mpr ht'
  have hex : ∃ i : Fin m, (i.val : ℝ) ≤ p ∧ p ≤ i.val + 1 := by
    rcases hpm.eq_or_lt with h | h
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      have hh : m - 1 + 1 = m := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast hh
      change ((m - 1 : ℕ) : ℝ) ≤ p ∧ p ≤ ((m - 1 : ℕ) : ℝ) + 1
      rw [h, ← hcast]
      constructor <;> linarith
    · have hfl : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le hp0
      refine ⟨⟨⌊p⌋₊, by exact_mod_cast hfl.trans_lt h⟩, hfl, (Nat.lt_floor_add_one p).le⟩
  obtain ⟨i, hi, hi'⟩ := hex
  refine ⟨i, ⟨p - i.val, sub_nonneg.mpr hi, by linarith only [hi']⟩, ?_⟩
  change t = (i.val : ℝ) * s + (t / s - i.val) * s
  rw [sub_mul, div_mul_cancel₀ _ hs.ne', add_sub_cancel]

private theorem roundGrid_chord_error {m : ℕ} {f : ℝ → ℝ} {L s w : ℝ} (hs : 0 < s)
    (hw : 0 < w) (hL : 0 ≤ L) (hf : ∀ x y, |f y - f x| ≤ L * |y - x|)
    (i : Fin m) (t : Icc (0 : ℝ) 1) :
    let a : ℝ := (i.val : ℝ) * s
    |f (a + t.val * s) - corCoverLerp (w * roundGrid f s w i.castSucc)
        (w * roundGrid f s w i.succ) t.val| ≤ corScalarError f a s * s + w := by
  dsimp only
  let a := (i.val : ℝ) * s
  let x := roundGrid (m := m) f s w
  have h0 := roundGrid_error f (s := s) hw i.castSucc
  have h1 := roundGrid_error f (s := s) hw i.succ
  rw [Fin.val_castSucc] at h0
  rw [cover_next_parameter] at h1
  have hdev := (div_le_iff₀ hs).mp (corScalarDev_le_error (a := a) hs hL hf t)
  refine (abs_sub_le _ (corScalarChord f a s t.val) _).trans (add_le_add hdev ?_)
  rw [show corScalarChord f a s t.val - corCoverLerp (w * x i.castSucc) (w * x i.succ) t.val =
      (1 - t.val) * (f a - w * x i.castSucc) + t.val * (f (a + s) - w * x i.succ) by
        unfold corScalarChord corCoverLerp
        ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_of_nonneg t.property.1]
  calc
    _ ≤ (1 - t.val) * w + t.val * w :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left h1 t.property.1)
    _ = _ := by ring

/-- The sum of the two scalar deviations bounds the chart-radius deviation used in the paper. -/
theorem corChordError_le_scalar_sum {k : ℤ} {X : ℝ → Pt 1} {a L : ℝ}
    (s : Ioi (0 : ℝ)) (hL : 0 ≤ L)
    (h : ∀ x y, corPointRadius k (X y - X x) ≤ L * |y - x|) :
    corChordError k X a s ≤ ENNReal.ofReal
      (corScalarError (fun t => corColumnCoord k (X t)) a s +
        corScalarError (fun t => corHeightCoord (X t)) a s) := by
  have hf (F : Pt 1 →ₗ[ℝ] ℝ) (hF : ∀ x, |F x| ≤ corPointRadius k x) (x y : ℝ) :
      |F (X y) - F (X x)| ≤ L * |y - x| := by
    rw [← map_sub]
    exact (hF _).trans (h x y)
  have he₁ := hf (corColumnCoord k) fun _ => le_max_left _ _
  have he₂ := hf corHeightCoord fun _ => le_max_right _ _
  rw [corChordError]
  refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  rw [corPointRadius_eq_max, ← max_div_div_right s.property.le, max_le_iff]
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  exact ⟨(corScalarDev_le_error s.property hL he₁ t).trans
      (le_add_of_nonneg_right (corScalarError_bounds (a := a) s.property hL he₂).1),
    (corScalarDev_le_error s.property hL he₂ t).trans
      (le_add_of_nonneg_left (corScalarError_bounds (a := a) s.property hL he₁).1)⟩

theorem corPathInterpolant_coord_lip {z : Vertex 1} (γ : (latticeGraph 1).Walk 0 z)
    (n : ℕ+) {k : ℤ} (hk : |k| ≤ 1) {L : ℝ} (hγ : (γ.length : ℝ) ≤ L * n.val)
    (F : Pt 1 →ₗ[ℝ] ℝ) (hF : ∀ x, |F x| ≤ corPointRadius k x) (x y : ℝ) :
    |F (corPathInterpolant γ n y) - F (corPathInterpolant γ n x)| ≤ L * |y - x| := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  rw [← map_sub]
  exact (hF _).trans ((corPathInterpolant_radius_le γ n hk x y).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr hγ) (abs_nonneg _)))

theorem exists_corCoverFamily_mem_walkIn {z : Vertex 1} (γ : (latticeGraph 1).Walk 0 z)
    (n : ℕ+) {k : ℤ} (hk : |k| ≤ 1) {L η s : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs : 0 < s) {j : ℕ} (hn : (2 : ℝ) ^ j * s = n.val)
    (havg : let X := corPathInterpolant γ n
      corDyadicAverage j (fun i => corScalarError (fun t => corColumnCoord k (X t)) (i * s) s +
        corScalarError (fun t => corHeightCoord (X t)) (i * s) s) ≤ η)
    (hγ : (γ.length : ℝ) ≤ L * n.val) :
    ∃ A ∈ corCoverFamily k L η s (2 ^ j), corWalkIn (↑A) γ := by
  let m := (2 : ℕ) ^ j
  let X := corPathInterpolant γ n
  let f (t : ℝ) := corColumnCoord k (X t)
  let g (t : ℝ) := corHeightCoord (X t)
  let w := η * s
  let x := roundGrid (m := m) f s w
  let y := roundGrid (m := m) g s w
  let e (i : ℕ) := corScalarError f (i * s) s + corScalarError g (i * s) s
  let ρ (i : Fin m) := ⌈e i.val / η⌉₊
  have hf := corPathInterpolant_coord_lip γ n hk hγ (corColumnCoord k) fun _ => le_max_left _ _
  have hg := corPathInterpolant_coord_lip γ n hk hγ corHeightCoord fun _ => le_max_right _ _
  have hw : 0 < w := mul_pos hη hs
  have hm : 0 < m := by dsimp only [m]; positivity
  have hn' : (m : ℝ) * s = n.val := by simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using hn
  have he₀ (i : ℕ) : 0 ≤ e i :=
    add_nonneg (corScalarError_bounds (a := i * s) hs hL hf).1
      (corScalarError_bounds (a := i * s) hs hL hg).1
  have he₁ (i : ℕ) : e i ≤ 2 * L := by
    have h := add_le_add (corScalarError_bounds (a := i * s) hs hL hf).2
      (corScalarError_bounds (a := i * s) hs hL hg).2
    simpa only [e, two_mul] using h
  have hρlo (i : Fin m) : e i.val ≤ (ρ i : ℝ) * η :=
    (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hρhi (i : Fin m) : (ρ i : ℝ) * η < e i.val + η := by
    have h : (ρ i : ℝ) < e i.val / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (he₀ i.val) hη.le)
    have h' := mul_lt_mul_of_pos_right h hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h'
  have hρsum : ∑ i, ρ i ≤ 2 * m := by
    have he : ∑ i : Fin m, e i.val ≤ η * m := by
      rw [Fin.sum_univ_eq_sum_range e, show (m : ℝ) = (2 : ℝ) ^ j by
        simp only [m, Nat.cast_pow, Nat.cast_ofNat]]
      exact (div_le_iff₀ (pow_pos (by norm_num) _)).mp havg
    have hsum : ∑ i : Fin m, (ρ i : ℝ) * η ≤ ∑ i : Fin m, (e i.val + η) :=
      Finset.sum_le_sum fun i _ => (hρhi i).le
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have h : (∑ i, (ρ i : ℝ)) ≤ 2 * m := by
      apply le_of_mul_le_mul_right _ hη
      linarith only [he, hsum]
    exact_mod_cast h
  refine ⟨corCoverEdges k L η s x y ρ, corCoverEdges_mem_family ?_ ?_ ?_ ?_ hρsum ?_, ?_⟩
  · exact roundGrid_zero (by simp [f, X, corPathInterpolant_zero, point_zero])
  · exact roundGrid_zero (by simp [g, X, corPathInterpolant_zero, point_zero])
  · exact roundGrid_step_mem hη hη₁ hs hf
  · exact roundGrid_step_mem hη hη₁ hs hg
  · intro i
    linarith only [hρhi i, he₁ i.val, hη₁]
  · intro d hd
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hd
    have hjlen : j' < γ.length := γ.length_darts ▸ hj'
    rw [γ.darts_getElem_eq_getVert j' hj']
    let u := γ.getVert j'
    let v := γ.getVert (j' + 1)
    let t : ℝ := (n.val : ℝ) * j' / γ.length
    have ht : 0 ≤ t := by positivity
    have hlen : 0 < (γ.length : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hjlen)
    have ht' : t ≤ m * s := by
      rw [hn', show t = (n.val : ℝ) * j' / γ.length by rfl, div_le_iff₀ hlen]
      gcongr
    have hXu : X t = point u := corPathInterpolant_getVert γ n hjlen.le
    obtain ⟨i, q, htq⟩ := exists_coverInterval hm hs ht ht'
    apply mem_corCoverEdges i
    change (⟨s(u,v), γ.adj_getVert_succ hjlen⟩ : Edge 1) ∈ corCoverTube k _ _ _ _ _ _
    apply mem_corCoverTube_of_adj (γ.adj_getVert_succ hjlen) (t := q.val)
      (mul_pos (by linarith only [hL]) hs) (mul_pos (by positivity) hw) q.property
    · refine (roundGrid_step hη hη₁ hs hf i).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hs.le
    · refine (roundGrid_step hη hη₁ hs hg i).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hs.le
    · have he₁ := roundGrid_chord_error hs hw hL hf i q
      change |f (i.val * s + q.val * s) - corCoverLerp (w * x i.castSucc)
        (w * x i.succ) q.val| ≤ corScalarError f (i.val * s) s * s + w at he₁
      rw [← htq, show f t = (corColumn k u : ℝ) by rw [show f t = corColumnCoord k (X t) by rfl,
        hXu, corColumnCoord_point]] at he₁
      have hb : corScalarError f (i.val * s) s ≤ e i.val :=
        le_add_of_nonneg_right (corScalarError_bounds (a := i.val * s) hs hL hg).1
      refine he₁.trans ?_
      have h := mul_le_mul_of_nonneg_right (hb.trans (hρlo i)) hs.le
      dsimp only [w] at h ⊢
      nlinarith only [h, mul_nonneg hη.le hs.le]
    · have he₂ := roundGrid_chord_error hs hw hL hg i q
      change |g (i.val * s + q.val * s) - corCoverLerp (w * y i.castSucc)
        (w * y i.succ) q.val| ≤ corScalarError g (i.val * s) s * s + w at he₂
      rw [← htq, show g t = (u.2 0 : ℝ) by rw [show g t = corHeightCoord (X t) by rfl,
        hXu, corHeightCoord_point]] at he₂
      have hb : corScalarError g (i.val * s) s ≤ e i.val :=
        le_add_of_nonneg_left (corScalarError_bounds (a := i.val * s) hs hL hf).1
      refine he₂.trans ?_
      have h := mul_le_mul_of_nonneg_right (hb.trans (hρlo i)) hs.le
      dsimp only [w] at h ⊢
      nlinarith only [h, mul_nonneg hη.le hs.le]

end FPPLattice
