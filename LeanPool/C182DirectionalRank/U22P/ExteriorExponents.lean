/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.UncroppedMass

/-! Explicit uncropped growth and deep-exterior decay relative to the same
positive window. These are exact log-R limits of the proved bounds, with
all floor factors and the square-root volume prefactor retained. -/

@[expose] public section
noncomputable section
namespace U22P
open Real Filter
open scoped Topology
/-- Limiting logarithmic rate of the relative full-line energy bound. -/
def fullExp (b η r δ ρ : ℝ) :=
  2*δ*Real.log 2+2*ρ*Real.log r⁻¹+6*b*η+b^2+(η+16*δ/b)^2+2*stripCost b r 0
/-- Limiting logarithmic rate of the relative deep-tail bound at depth `S`. -/
def deepExp (b η r S δ ρ : ℝ) := fullExp b η r δ ρ-(S-b)^2/2

private def bump (b r : ℝ) := 2*stripCost b r 0-2*stripCost b r 1+2
private theorem full_fact (n N : ℕ) (R b η r : ℝ) :
    fullRelative n N R b η r = cropRelative n N R b η r 1 *
      (Real.sqrt (2*Real.pi)/2) * Real.sqrt R * Real.exp (R*bump b r) := by
  unfold fullRelative cropRelative cropGrowth bump
  have e : Real.exp (R*(2*stripCost b r 0+b^2+2*b*η+(η+window n/(2*b*R))^2)) =
    Real.exp (R*(2*stripCost b r 1-2*1^2+b^2+2*b*η+(η+window n/(2*b*R))^2)) *
      Real.exp (R*(2*stripCost b r 0-2*stripCost b r 1+2)) := by rw [←Real.exp_add]; congr 1; ring
  rw [e]; ring

private theorem deep_fact (n N : ℕ) (R b η r S : ℝ) (_hS : b < S) :
    deepRelative n N R b η r S = cropRelative n N R b η r 1 *
      (1/(2*(S-b))) * Real.exp (R*(bump b r-(S-b)^2/2)) := by
  unfold deepRelative cropRelative cropGrowth bump
  have e : Real.exp (R*(2*stripCost b r 0-(S-b)^2/2+b^2+2*b*η+(η+window n/(2*b*R))^2)) =
    Real.exp (R*(2*stripCost b r 1-2*1^2+b^2+2*b*η+(η+window n/(2*b*R))^2)) *
      Real.exp (R*(2*stripCost b r 0-2*stripCost b r 1+2-(S-b)^2/2)) := by
        rw [←Real.exp_add]; congr 1; ring
  rw [e]; field_simp; ring

theorem fullRateLimit {b η r δ ρ : ℝ} (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1)
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => Real.log (fullRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r)/R)
      atTop (𝓝 (fullExp b η r δ ρ)) := by
  have h := cropRateLimit hb hη hr h1 (H:=1) one_pos hδ hρ
  have c : Tendsto (fun R : ℝ => Real.log (Real.sqrt (2*Real.pi)/2)/R) atTop (𝓝
      0) := tendsto_const_nhds.div_atTop tendsto_id
  have hr0 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.div_const (2:ℝ)
  have t := ((h.add c).add hr0).add_const (bump b r)
  have e : cropExp b η r 1 δ ρ + 0+0/2+bump b r = fullExp b η r δ ρ := by
    unfold cropExp fullExp bump; ring
  rw [e] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hp : 0<cropRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r 1 := by unfold cropRelative coeffUpper; positivity
  dsimp only [id_eq]
  rw [full_fact]; repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_exp,Real.log_sqrt hR.le]
  field_simp

theorem deepRateLimit {b η r S δ ρ : ℝ} (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1)
    (hS : b < S) (hδ : 0 < δ) (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => Real.log (deepRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r S)/R)
      atTop (𝓝 (deepExp b η r S δ ρ)) := by
  have h := cropRateLimit hb hη hr h1 (H:=1) one_pos hδ hρ
  have c : Tendsto (fun R : ℝ => Real.log (1/(2*(S-b)))/R) atTop (𝓝
      0) := tendsto_const_nhds.div_atTop tendsto_id
  have t := (h.add c).add_const (bump b r-(S-b)^2/2)
  have e : cropExp b η r 1 δ ρ+0+(bump b r-(S-b)^2/2) = deepExp b η r S δ ρ := by
    unfold cropExp deepExp fullExp bump; ring
  rw [e] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hp : 0<cropRelative ⌊δ*R⌋₊ ⌊ρ*R⌋₊ R b η r 1 := by unfold cropRelative coeffUpper; positivity
  rw [deep_fact _ _ _ _ _ _ _ hS]; repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_exp]
  field_simp

end U22P
