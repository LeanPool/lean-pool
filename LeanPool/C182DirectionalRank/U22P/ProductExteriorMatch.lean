/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.NormalRowCertificates

/-! Full cap exterior, not just the positive normal half-line. Starting
with the actual one-dimensional clipped packets and a finite orthonormal
transverse family whose span has exponential leakage, obtain a uniform
exponential relative bound for every (possibly entangled) coefficient
matrix on the full exterior in product coordinates. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set Complex Filter U22V.Laguerre
open scoped Topology FourierTransform
variable {Y ι : Type*} [MeasurableSpace Y] [Fintype ι] {μ : Measure Y} [SFinite μ]

/-- The transverse and normal product sum on positive normal coordinates. -/
def productTarget (u : ι → Lp ℂ 2 μ) {n : ℕ} (C : ι → Fin (n + 1) → ℂ) (R b η : ℝ) :=
  ((univ : Set Y) ×ˢ Ioi (0:ℝ)).indicator (rowField u (fun i => normalTarget (C i) R b η))

theorem product_exterior_match {K b η r H S δ ρ σ τ : ℝ} (hK : 1 + |σ| ≤ K) (hb : 0 < b) (hη : 0 ≤
    η)
    (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) (hS : b < S) (hδ : 0 < δ) (hρ : 0 < ρ)
    (gnorm : normalExponent K b δ ρ η < 0) (gcrop : cropExp b η r H δ ρ < 0)
    (gdeep : deepExp b η r S δ ρ < 0) (gfull : fullExp b η r δ ρ < τ) :
    ∃ κ : ℝ, 0<κ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (ι : Type*) [Fintype ι] (u : ι → Lp ℂ 2 μ) (_ : Orthonormal ℂ u) (L : Set Y) (_ :
          MeasurableSet L)
      (B : Set (Y × ℝ)) (_ : MeasurableSet B),
      (univ ×ˢ Ioi η ⊆ B) → (∀ x ∈ B, x.2 ≤ 0 → x.2 ≤ -S ∨ x.1 ∈ L) →
      (∀ q : ι → ℂ, massOn μ L (rowMix u q) ≤ Real.exp (-τ*R)*∑ j, ‖q j‖^2) →
      ∀ C : ι → Fin (⌊δ*R⌋₊+1) → ℂ,
      let k := 2*b*R
      let T := productTarget u C R b η
      ∃ v : ι → NormalL2,
        (∀ i, ⇑(𝓕 (v i) : NormalL2) =ᵐ[volume] (cycleBand (k*σ) (R*H)).indicator
          (𝓕 (normalField (selected (C i) σ (k*η) ⌊ρ*R⌋₊) R b (k*σ)))) ∧
        massOn (μ.prod volume) B (fun p => rowField u (fun i => ⇑(v i)) p - T p) ≤
          8*Real.exp (-κ*R)*massOn (μ.prod volume) B T := by
  obtain ⟨κ,hκ,costs⟩ := four_normal_rates hK hb hη hr h1 hH hS hδ hρ gnorm gcrop gdeep gfull
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),costs] with R hR cs
  intro ι _ u ho L hL B hB upper region leak C
  let n := ⌊δ*R⌋₊
  let N := ⌊ρ*R⌋₊
  let k := 2*b*R
  let e := Real.exp (-κ*R)
  let F := fullRelative n N R b η r
  let g (i : ι) := normalField (selected (C i) σ (k*η) N) R b (k*σ)
  let h (i : ι) := normalTarget (C i) R b η
  have hw : ∀ i : ι, ∃ v : NormalL2, _ := fun i =>
    normal_row_cert (C i) N σ hR hb hη hr h1 hH hS cs.1 cs.2.1 (cs.2.2.2 (C i))
  choose v vband gmem tmem vc vp vd vf using hw
  refine ⟨v,vband,?_⟩
  have hwin : targetWindow n R b η ⊆ Ioi (0:ℝ) := fun s hs => lt_of_le_of_lt hη hs.1
  have hF : 0 ≤ F := by dsimp [F,fullRelative,coeffUpper]; positivity
  have h := tensor_exterior_budget u ho L (Iic (-S)) (Ioi 0) (targetWindow n R b η) B hL
    measurableSet_Iic measurableSet_Ioi measurableSet_Ioc hB
    (fun x hx => upper ⟨hx.1,hx.2.1⟩) hwin
    (fun x hx hz => region x hx (le_of_not_gt hz))
    (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le hF
    leak (fun i => ⇑(v i)) g h (fun i => Lp.memLp _) gmem tmem vc vp vd vf
  let T := productTarget u C R b η
  change _ ≤ 2*(e+e+e+Real.exp (-τ*R)*F)*massOn (μ.prod volume) B T at h
  apply h.trans; apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  change 2*(e+e+e+Real.exp (-τ*R)*F)≤8*e
  linarith only [cs.2.2.1]

end U22P
