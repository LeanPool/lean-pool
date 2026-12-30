/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.PowPatch.Terminal
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import Mathlib.Algebra.Order.Round
/-! Macroscopic support control for terminal slopes in a bounded interval (pl:1378). -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

/-- A rounded exit at slope `t` bounds the tangent-reduced cost of a near-minimizing suffix.
The allowance accounts for rounding, the uniform local test error and the perturbed penalty. -/
private theorem orient_exit_reduced_cost_le (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (A a d B T : ℝ) (hT : 0 ≤ T) (hA : 0 < A) (ha : 0 < a) (hd : 0 < d) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {n K : ℕ} {z : Vertex 1} {l S t η : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {i y : ℤ} {q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)} {r : ℕ},
      2 ≤ n → InStrip 0 n z → PowRegularFrom μ n z K A a l ω → M ≤ S → l ≤ S →
      (n : ℝ) - z.1 ≤ 10 * S → ‖point (q.getVert r) - point z‖ ≤ 5 * S →
      |t| ≤ T → 0 ≤ η → 10 * (21 + 15 * T) * d * S ≤ n →
      |(y : ℝ) - (q.getVert r).2 0| ≤ B * S →
      (∀ a b : ℤ, |f a - f b + deriv (slopeCost μ) t * ((a : ℝ) - b)| ≤ 2 * η * |(a : ℝ) - b|) →
      PowNearTerminal n ω f i y q 3 →
      (walkCost ω (q.drop r) : ℝ) -
        fderiv ℝ (fun w => μ.val w) (pt2 1 t) (point (vtx n y) - point (q.getVert r)) ≤
        μ.val (pt2 0 1) + (21 + 15 * T) * A * d * S + (2 * η) * ((B + (15 * T + 1)) * S) + 3 := by
  obtain ⟨M, hM, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  refine ⟨M, hM, ?_⟩
  intro n K z l S t η ω f i y q r hn hz hreg hMS hl hface hnear ht hη hnwidth hy hpen hroute
  let x := q.getVert r
  let W := (n : ℝ) - x.1
  let b := round (W * t + (x.2 0 : ℝ))
  let e := (b : ℝ) - (x.2 0 : ℝ) - W * t
  let D := fderiv ℝ (fun w => μ.val w) (pt2 1 t)
  have hS : 1 ≤ S := hM.trans hMS
  have hx : InStrip 0 n x := contact_support_inStrip q hroute.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hb : InStrip 0 n (vtx n b) := ⟨Int.natCast_nonneg n, le_rfl⟩
  have hW₀ : 0 ≤ W := sub_nonneg.mpr (by exact_mod_cast hx.2)
  have hW : W ≤ 15 * S := by
    have h := (stripCompare_abs_fst_le_norm (point x - point z)).trans hnear
    change |(x.1 : ℝ) - z.1| ≤ _ at h
    dsimp [W]
    linarith only [hface, (abs_le.mp h).1]
  have he : |e| ≤ 1 / 2 := by
    have heq : e = (b : ℝ) - (W * t + (x.2 0 : ℝ)) := by dsimp [e]; ring
    rw [heq, abs_sub_comm]
    exact abs_sub_round _
  have hvert : |(b : ℝ) - x.2 0| ≤ (15 * T + 1) * S := by
    have heq : (b : ℝ) - x.2 0 = W * t + e := by dsimp [e]; ring
    rw [heq]
    have hab := abs_add_le (W * t) e
    rw [abs_mul, abs_of_nonneg hW₀] at hab
    have hprod := mul_le_mul hW ht (abs_nonneg _) (by linarith only [hS] : 0 ≤ 15 * S)
    linarith only [hab, hprod, he, hS]
  have hdistB := powPatch_vtx_sub_point x (n : ℤ) b
  have hdistY := powPatch_vtx_sub_point x (n : ℤ) y
  rw [Int.cast_natCast] at hdistB hdistY
  change point (vtx n b) - point x = pt2 W ((b : ℝ) - x.2 0) at hdistB
  change point (vtx n y) - point x = pt2 W ((y : ℝ) - x.2 0) at hdistY
  have hBx : ‖point (vtx n b) - point x‖ ≤ (16 + 15 * T) * S := by
    rw [hdistB]
    have hc := pow_norm_pt2_le W ((b : ℝ) - x.2 0)
    rw [abs_of_nonneg hW₀] at hc
    linarith only [hc, hW, hvert]
  have hBz : ‖point (vtx n b) - point z‖ ≤ (21 + 15 * T) * S := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (point (vtx n b)) (point x) (point z)
    linarith only [htri, hBx, hnear, hS]
  have hscale := mul_nonneg hT (show 0 ≤ S by linarith only [hS])
  have hS₄₅ : S ≤ (21 + 15 * T) * S := by nlinarith only [hS, hscale]
  have hnx : ‖point x - point z‖ ≤ (21 + 15 * T) * S := hnear.trans (by nlinarith only [hS, hscale])
  have hcond : 10 * d * ((21 + 15 * T) * S) ≤ (n : ℝ) := by convert hnwidth using 1; ring
  have hupper := (abs_le.mp ((hlocal hz hreg (hMS.trans hS₄₅) (hl.trans hS₄₅) hnx hBz).2.1
    hx hb hcond)).2
  have hcmp := powPatch_suffix_cost_le_stripTime hroute r (contact_stripTime_lt_top
    (by exact_mod_cast hn) ω hx hb).ne
  have hdiff : D (point (vtx n y) - point x) - D (point (vtx n b) - point x) =
      deriv (slopeCost μ) t * ((y : ℝ) - b) := by
    rw [hdistY, hdistB]
    have h := powPatch_support_vert_displacement μ hC1 t W ((y : ℝ) - x.2 0) ((b : ℝ) - x.2 0)
    change D _ - D _ = _ at h
    rw [sub_sub_sub_cancel_right] at h
    exact h
  have hround : μ.val (point (vtx n b) - point x) - D (point (vtx n b) - point x) ≤
      μ.val (pt2 0 1) :=
  by
    have h := powPatch_support_gap_of_rounding μ hC1 t W e hW₀
    have he' : W * t + e = (b : ℝ) - x.2 0 := by dsimp [e]; ring
    rw [he', ← hdistB] at h
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * μ.val (pt2 0 1))
    change μ.val _ - D _ ≤ _ at h
    linarith only [h, hm]
  have hyb : |(y : ℝ) - b| ≤ (B + (15 * T + 1)) * S := by
    rw [show (y : ℝ) - b = ((y : ℝ) - x.2 0) - ((b : ℝ) - x.2 0) by ring]
    exact (abs_sub _ _).trans (by linarith only [hy, hvert])
  have hpert := (le_abs_self _).trans ((hpen b y).trans
    (mul_le_mul_of_nonneg_left ((abs_sub_comm (b : ℝ) y).symm ▸ hyb) (by positivity)))
  change (walkCost ω (q.drop r) : ℝ) - D (point (vtx n y) - point x) ≤ _
  change (walkCost ω (q.drop r) : ℝ) + f y ≤ (stripTime 0 n ω x (vtx n b)).toReal + f b + 3 at hcmp
  linarith only [hcmp, hupper, hround, hdiff, hpert]

/-- Uniform macroscopic support control once the route lies in a fixed multiple of its width
about the regular center. -/
theorem orient_exists_macroscopic_gap (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (A a B δ T : ℝ) (hT : 0 ≤ T) (hA : 0 < A) (ha : 0 < a) (hB : 1 ≤ B) (hδ : 0 < δ) :
    let η := δ / (8 * (18 + 15 * T) * B)
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {n K : ℕ} {l t : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)} {j : ℕ},
      2 ≤ n → M ≤ (n : ℝ) → l ≤ n →
      PowRegularFrom μ n (γ.getVert j) K A a l ω → |t| ≤ T →
      (∀ a b : ℤ, |f a - f b + deriv (slopeCost μ) t * ((a : ℝ) - b)| ≤ 2 * η * |(a : ℝ) - b|) →
      PowNearTerminal n ω f k y γ 3 →
      (∀ i : ℕ, ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ B * n) →
      ∀ i : ℕ,
        let v := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
        μ.val v - fderiv ℝ (fun w => μ.val w) (pt2 1 t) v ≤ δ * n := by
  let Q := 21 + 15 * T
  let V := 18 + 15 * T
  let d := min (1 / (10 * Q * B)) (δ / (4 * (Q + 3) * A * B))
  let η := δ / (8 * V * B)
  let C := μ.val (pt2 0 1) + 3
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M₁, hM₁, hcost⟩ := orient_exit_reduced_cost_le μ hC1 A a d 2 T hT hA ha hd
  obtain ⟨M₂, _, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  let M := max M₁ (max M₂ (2 * C / δ))
  refine ⟨M, hM₁.trans (le_max_left _ _), ?_⟩
  intro n K l t ω f k y γ j hn hMn hl hreg ht hpen hnear hbox i
  let x := γ.getVert j
  let S := B * (n : ℝ)
  let L := fderiv ℝ (fun w => μ.val w) (pt2 1 t)
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hNS : (n : ℝ) ≤ S := le_mul_of_one_le_left hN hB
  have hs : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hx : InStrip 0 n x :=
    contact_support_inStrip γ hnear.1 hs (Walk.getVert_mem_support γ j)
  have hS₀ : 0 ≤ S := hN.trans hNS
  have hface : (n : ℝ) - x.1 ≤ 10 * S := by
    have hh : 0 ≤ (x.1 : ℝ) := by exact_mod_cast hx.1
    linarith only [hh, hNS, hS₀]
  have hstart : ‖point (vtx 0 k) - point x‖ ≤ S := by simpa only [Walk.getVert_zero] using hbox 0
  have hend : ‖point (vtx n y) - point x‖ ≤ S := by
    simpa only [Walk.getVert_length] using hbox γ.length
  have hy : |(y : ℝ) - (γ.getVert 0).2 0| ≤ 2 * S := by
    have hh := (stripCompare_abs_snd_le_norm (point (vtx n y) - point (vtx 0 k))).trans
      (norm_sub_le_norm_sub_add_norm_sub (point (vtx n y)) (point x) (point (vtx 0 k)))
    rw [norm_sub_rev (point x)] at hh
    change |(y : ℝ) - k| ≤ _ at hh
    rw [Walk.getVert_zero]
    exact hh.trans (by linarith only [hstart, hend])
  have hdwidth : 10 * Q * d * B ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 10 * Q * B)).mp
      (show d ≤ 1 / (10 * Q * B) from min_le_left _ _)
    linarith only [hh]
  have hwidth : 10 * Q * d * S ≤ (n : ℝ) := by
    simpa only [S, mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hdwidth hN
  have hM₁S := (le_max_left M₁ (max M₂ (2 * C / δ))).trans (hMn.trans hNS)
  have hM₂S : M₂ ≤ S := (le_max_left _ _).trans ((le_max_right M₁ _).trans (hMn.trans hNS))
  have hlS := hl.trans hNS
  have hcost' := hcost (r := 0) hn hx hreg hM₁S hlS hface
    (show ‖point (γ.getVert 0) - point x‖ ≤ 5 * S by linarith only [hbox 0, hS₀])
    ht hη.le hwidth hy hpen hnear
  have htotal : (walkCost ω γ : ℝ) - L (point (vtx n y) - point (vtx 0 k)) ≤
      C + Q * A * d * S + (2 * η) * ((3 + 15 * T) * S) := by
    simp only [Walk.drop_zero, walkCost, Walk.darts_copy, Walk.getVert_zero] at hcost' ⊢
    change _ - L _ ≤ _ at hcost'
    dsimp [C]
    linarith only [hcost']
  have ht₀ : pt2 1 t ≠ 0 := by
    intro ht'
    have h := congrArg (fun w : Pt 1 => w.fst) ht'
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have hL : ∀ w, L w ≤ μ.val w := fderiv_apply_le_norm μ ht₀ (hC1.1 _ ht₀)
  have hf {u v : Vertex 1} (hu : ‖point u - point x‖ ≤ S) (hv : ‖point v - point x‖ ≤ S) :
      |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ A * d * S :=
    (hlocal hx hreg hM₂S hlS hu hv).1
  let q := min i j
  let r := max i j
  have hprep := (abs_le.mp (hf hstart (hbox q))).1
  have hprepass : (passageTime ω (vtx 0 k) (γ.getVert q) : ℝ) ≤ walkCost ω (γ.take q) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.take q))
  have hsplit : (walkCost ω γ : ℝ) = (walkCost ω (γ.take q) : ℝ) + walkCost ω (γ.drop q) := by
    rw [← NNReal.coe_add, ← walkCost_append, γ.append_take_drop_eq]
  have hlin : L (point (vtx n y) - point (vtx 0 k)) =
      L (point (γ.getVert q) - point (vtx 0 k)) + L (point (vtx n y) - point (γ.getVert q)) := by
    rw [← map_add]
    congr 1
    abel
  have hsuff : (walkCost ω (γ.drop q) : ℝ) - L (point (vtx n y) - point (γ.getVert q)) ≤
      C + Q * A * d * S + (2 * η) * ((3 + 15 * T) * S) + A * d * S := by
    linarith only [htotal, hprep, hprepass, hsplit, hlin, hL (point (γ.getVert q) - point (vtx 0
    k))]
  have hgap := powPatch_support_gap_of_suffix @hf γ
    (show q ≤ r from le_trans (min_le_left _ _) (le_max_left _ _))
    (hbox q) (hbox r) hend L hL hsuff
  have hsmall : (Q + 3) * A * d * B ≤ δ / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (Q + 3) * A * B)).mp
      (show d ≤ δ / (4 * (Q + 3) * A * B) from min_le_right _ _)
    linarith only [hh]
  have heta : (2 * η) * (V * B) = δ / 4 := by dsimp only [η]; field_simp; ring
  have hC : C ≤ δ / 2 * (n : ℝ) := by
    have hh := (div_le_iff₀ hδ).mp
      ((le_max_right M₂ (2 * C / δ)).trans ((le_max_right M₁ _).trans hMn))
    linarith only [hh]
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hN
  have heta' := congrArg (fun x : ℝ => x * (n : ℝ)) heta
  dsimp only [S] at hgap
  dsimp only [q, r] at hgap
  have hpert := mul_le_mul_of_nonneg_right
    (show 3 + 15 * T ≤ V by dsimp [V]; linarith) (show 0 ≤ (2 * η) * (B * n) by positivity)
  nlinarith only [hgap, hsmall', heta', hC, hpert]

/-- The gap to the vertical slope bounds the Lipschitz constant of the terminal price. -/
theorem orient_terminal_lipschitz (μ : PtNorm 1) {κ η p : ℝ} (hη : η ≤ κ)
    (hp : |p| ≤ μ.val (pt2 0 1) - 2 * κ) (ψ : ℤ → ℝ)
    (hψ : ∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) :
    ∀ a b : ℤ, |(-p * a + ψ a) - (-p * b + ψ b)| ≤
      (μ.val (pt2 0 1) - κ) * |(a : ℝ) - b| := by
  intro a b
  rw [show -p * (a : ℝ) + ψ a - (-p * b + ψ b) =
    -p * ((a : ℝ) - b) + (ψ a - ψ b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg]
  calc
    _ ≤ |p| * |(a : ℝ) - b| + η * |(a : ℝ) - b| := add_le_add_right (hψ a b) _
    _ = (|p| + η) * |(a : ℝ) - b| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp, hη]) (abs_nonneg _)

/-- Support closeness for the normalized displacement gives the linear forward bound. -/
theorem orient_mul_norm_le_fst (μ : PtNorm 1) {β t : ℝ} {v : Pt 1}
    (hv : 0 < ‖v‖)
    (hforward : ∀ e : Pt 1, ‖e‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) (pt2 1 t)‖ ≤ β →
      β ≤ e.fst)
    (hclose : ‖fderiv ℝ (fun z => μ.val z) v - fderiv ℝ (fun z => μ.val z) (pt2 1 t)‖ ≤ β) :
    β * ‖v‖ ≤ v.fst := by
  have h := hforward (‖v‖⁻¹ • v)
    (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hv))
    (by rwa [fderiv_smul_eq μ (inv_pos.mpr hv)])
  change β ≤ ‖v‖⁻¹ * v.fst at h
  rw [← div_eq_inv_mul] at h
  exact (le_div_iff₀ hv).mp h

end FPPCurvature
