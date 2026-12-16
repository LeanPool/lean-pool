/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.Order.Field

/-! Movement schedules, pinned costs, derivative windows and switches for the planar lower bound. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `s:firstm` (pl:1355–1357): `m = ⌈log n / (log log n)^4⌉`. -/
@[expose] noncomputable def firstMove (n : ℕ) : ℕ :=
  ⌈Real.log n / Real.log (Real.log n) ^ 4⌉₊

/-- The two choices of `m` of `s:m` (pl:1352–1359): `none` is the growing choice `firstMove n`,
`some m` the constant choice `m`. -/
@[expose] noncomputable def planarMovement (movementParameter : Option ℕ) (n : ℕ) : ℕ :=
  Option.getD movementParameter (firstMove n)

/-- `s:orientlem` conclusion at the vertex of index `j` (pl:1362–1366): every displacement between
`γ_j` and another vertex of `γ` of length at least `m/4`, oriented in route order, has first
component at least `β` times its length. -/
@[expose] def ForwardAt {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (j : ℕ) (m β : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ γ.length →
    let d := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
    m / 4 ≤ ‖d‖ → β * ‖d‖ ≤ d.fst

/-- The pinned cost `F_i(a)` of `p:pin` (pl:1544–1546), `λ = (log n)^{-3}`. -/
@[expose] noncomputable def pinCost (n : ℕ) (p b₀ : ℝ) (i a : ℤ) (ω : Config 1) : EReal :=
  termCost n ω (fun y : ℤ => -(p * ((y : ℝ) - i)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a|)
      (vtx 0 i) - (b₀ : EReal)

/-- The clip `clip_H(s) = max(-H, min(s, H))` (pl:1599). -/
@[expose] noncomputable def clipH (H s : ℝ) : ℝ := max (-H) (min s H)

/-- `K(f,g) = ∫_{-H}^{H} clip_H(min(f, g + c)) dc` (pl:1599–1602). -/
@[expose] noncomputable def clipK (H f g : ℝ) : ℝ :=
  ∫ c in (-H)..H, clipH H (min f (g + c))

/-- The derivative window `{s : |g'(s) − q| ≤ e^{-l}}` of `f:West` (pl:1683–1689), on all of `ℝ`. -/
@[expose] def derivWindow (μ : PtNorm 1) (q l : ℝ) : Set ℝ :=
  {s | |deriv (slopeCost μ) s - q| ≤ Real.exp (-l)}

/-- `U_q(l) = t₊(l) − t₋(l)` (pl:1686). -/
@[expose] noncomputable def windowWidth (μ : PtNorm 1) (q l : ℝ) : ℝ :=
  sSup (derivWindow μ q l) - sInf (derivWindow μ q l)

/-- `V_q(l) = sup_{l₀ ≤ j ≤ l} e^{-(l-j)} U_q(j)` (pl:1687). -/
@[expose] noncomputable def windowEnvelope (μ : PtNorm 1) (q l₀ l : ℝ) : ℝ :=
  sSup ((fun j : ℝ => Real.exp (-(l - j)) * windowWidth μ q j) '' Icc l₀ l)

/-- The counterclockwise unit normal `ν_q` to `q ≠ 0` (pl:1470). -/
@[expose] noncomputable def ccwNormal (q : Pt 1) : Pt 1 := ‖q‖⁻¹ • pt2 (-(q.snd 0)) q.fst

/-- The band `X = −s v + d ν_q`, `3/4 ≤ s ≤ 9/4`, `δ/2 ≤ d ≤ 2δ` of `s:band` (pl:1476–1478), in
physical coordinates `x = z + S X`. -/
@[expose] def detourBand (z : Vertex 1) (q v : Pt 1) (S δ : ℝ) : Set (Vertex 1) :=
  {x | ∃ s d : ℝ, 3 / 4 ≤ s ∧ s ≤ 9 / 4 ∧ δ / 2 ≤ d ∧ d ≤ 2 * δ ∧
    point x - point z = S • (-(s • v) + d • ccwNormal q)}

/-- The switch configuration of pl:1423–1432: `Q = π₂` (family 2, geodesic from its start, every
prefix realizing the family-2 arrival, cost at most `U+3`) with last strict type-2 vertex at index
`r`, `γ` a geodesic prefix of family 1 to `z' = Q_{r+1}`, and `γ'` the common suffix; `π₁ = γ ++ γ'`
has cost at most `U+3`. -/
@[expose] def IsSwitchConfig (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (lag : ℝ) (ω : Config 1)
    (i j y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
    (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
    (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)) : Prop :=
  r < Q.length ∧
  OfferNoTies 0 n ω (I₁.image (vtx 0)) (fun x => g₁ (x.2 0))
    (I₂.image (vtx 0)) (fun x => g₂ (x.2 0) + lag) ∧
  i ∈ I₁ ∧ j ∈ I₂ ∧
  Q.IsPath ∧ IsStripWalk 0 n Q ∧ walkCost ω Q = stripTime 0 n ω (vtx 0 j) (vtx n y) ∧
  ((g₂ j + lag + (walkCost ω Q : ℝ) + f y : ℝ) : EReal) ≤
    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 ∧
  (∀ x ∈ Q.support, famArrival n ω I₂ g₂ x =
    (stripTime 0 n ω (vtx 0 j) x : EReal) + ↑(g₂ j)) ∧
  (∀ k : ℕ, k ≤ r → PowStrictSecond n I₁ I₂ g₁ g₂ lag ω (Q.getVert k)) ∧
  (∀ k : ℕ, r < k → k ≤ Q.length → PowStrictFirst n I₁ I₂ g₁ g₂ lag ω (Q.getVert k)) ∧
  γ.IsPath ∧ IsStripWalk 0 n γ ∧
  walkCost ω γ = stripTime 0 n ω (vtx 0 i) (Q.getVert (r + 1)) ∧
  famArrival n ω I₁ g₁ (Q.getVert (r + 1)) =
    (stripTime 0 n ω (vtx 0 i) (Q.getVert (r + 1)) : EReal) + ↑(g₁ i) ∧
  (∀ x ∈ γ.support, PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x) ∧
  (∀ k : ℕ, k ≤ γ'.length → γ'.getVert k = Q.getVert (r + 1 + k)) ∧
  γ'.length = Q.length - (r + 1) ∧
  ((g₁ i + (walkCost ω (γ.append γ') : ℝ) + f y : ℝ) : EReal) ≤
    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3


theorem firstMove_asymptotics :
    Tendsto (fun n : ℕ => (firstMove n : ℝ)) atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, (firstMove n : ℝ) ≤ 2 * Real.log n / Real.log (Real.log n) ^ 4 ∧
      Real.log n / Real.log (Real.log n) ^ 4 ≤ firstMove n := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ 4 / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) _) (zero_lt_one.trans hx)
  have hsmall' : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝[>] 0) := by
    exact tendsto_inf.2 ⟨hsmall, tendsto_principal.mpr hpos⟩
  have hgrow : Tendsto (fun n : ℕ => Real.log n / Real.log (Real.log n) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, inv_div] using
      (tendsto_inv_nhdsGT_zero.comp hsmall').comp hlog
  have hlower (n : ℕ) : Real.log n / Real.log (Real.log n) ^ 4 ≤ (firstMove n : ℝ) :=
    Nat.le_ceil _
  refine ⟨tendsto_atTop_mono hlower hgrow, ?_⟩
  filter_upwards [hgrow.eventually_ge_atTop 1] with n hn
  refine ⟨?_, hlower n⟩
  rw [firstMove, mul_div_assoc]
  exact Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans hn)

private theorem pin_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr
  exact iInf_le _ i

theorem pinCost_eq_powPinCost (μ : PtNorm 1) (n : ℕ) (t p : ℝ) (k a : ℤ) (ω : Config 1) :
    powPinCost μ n t p (Real.log n ^ 3)⁻¹ k a ω =
      pinCost n p (n * (slopeCost μ t - p * t)) k a ω := by
  let b₀ : ℝ := n * (slopeCost μ t - p * t)
  have hprice (y : ℤ) :
      -(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| =
        (-(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a|) + -b₀ := by
    dsimp only [b₀]
    ring
  unfold powPinCost pinCost termCost
  simp_rw [hprice, EReal.coe_add, ← add_assoc]
  rw [pin_iInf_add_coe, EReal.coe_neg, sub_eq_add_neg]

/-! The chart-zero identification below follows `FPPLattice`'s proof in
`Lattice/PowContact/Axis.lean`. -/

private theorem cor_contact_zero_vtx (l j : ℤ) : corVtx 0 l j = vtx l j := by
  simp only [corVtx, zero_mul, sub_zero]

private theorem cor_contact_zero_inStrip (N : ℤ) (x : Vertex 1) :
    corInStrip 0 0 N x ↔ InStrip 0 N x := by
  simp only [corInStrip, corColumn, zero_mul, add_zero, InStrip]

private theorem cor_contact_zero_arrival (N : ℤ) (I : Finset ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) :
    corArrival 0 N (↑I) G c ω x = famArrival N ω I (fun i => G i + c) x := by
  simp only [corArrival, famArrival,  corTime_zero_chart,
    cor_contact_zero_vtx]
  exact le_antisymm (le_iInf₂ fun i hi => iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ)))
    (le_iInf fun i => iInf₂_le (i : ℤ) i.property)

private theorem cor_contact_zero_exit (N : ℤ) (f : ℤ → ℝ) (ω : Config 1) (x : Vertex 1) :
    corExit 0 N f ω x = termCost N ω f x := by
  simp only [corExit, termCost, corTime_zero_chart, cor_contact_zero_vtx]

private theorem cor_contact_zero_familyBest (N : ℤ) (I : Finset ℤ) (G f : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) :
    corFamilyBest 0 N (↑I) G f c ω = famMin N ω I (fun i => G i + c) f := by
  simp only [corFamilyBest, famMin,  corTime_zero_chart,
    cor_contact_zero_vtx]
  exact le_antisymm (le_iInf₂ fun i hi => iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ)))
    (le_iInf fun i => iInf₂_le (i : ℤ) i.property)

/-- The axis identification is pointwise even for measures with no coercivity assumption.
If a terminal cost is bottom, the contact cost comparison at that point holds automatically. -/
private theorem powContact_zero_iff (K : StripCompetition) (hN : 2 ≤ K.N)
    (ω : Config 1) (h c : ℝ) (hh : 0 ≤ h) (p : Vertex 1) :
    K.IsContact ω c h p ↔ corContact 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F h c ω p := by
  have hdist (x : Vertex 1) :
      ((stripTime 0 K.N ω p x : EReal) ≤ (h : EReal)) ↔
        stripTime 0 K.N ω p x ≤ ENNReal.ofReal h := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hh]
  have hin (x : Vertex 1) (hx : stripTime 0 K.N ω p x ≤ ENNReal.ofReal h) (hne : p ≠ x) :
      InStrip 0 K.N p ∧ InStrip 0 K.N x := by
    by_contra hn
    rw [stripTime_eq_top_of_not_inStrip _ _ _ hne hn] at hx
    exact ENNReal.ofReal_lt_top.not_ge hx
  have hcost (hp : InStrip 0 K.N p) :
      (K.D ω c p + K.V ω p ≤ K.U ω c + (h : EReal)) ↔
      (K.D ω c p + K.V ω p ≤ corBest 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F c ω + (h : EReal)) := by
    by_cases hbot : K.V ω p = ⊥
    · simp only [hbot, EReal.add_bot, bot_le]
    · have he (x : Vertex 1) (hx : corInStrip 0 0 K.N x) : corExit 0 K.N K.F ω x ≠ ⊥ := by
        intro hxb
        have hpx := corTime_lt_top (k := 0) (a := 0) (b := K.N) (by norm_num)
          (by simpa only [zero_add] using hN) ω ((cor_contact_zero_inStrip _ _).mpr hp) hx
        have hpbot := corExit_le_add 0 K.N ω K.F hpx
        rw [hxb, EReal.add_bot, cor_contact_zero_exit] at hpbot
        exact hbot (le_bot_iff.mp hpbot)
      rw [corBest_eq_min_familyBest 0 K.N (by omega) K.I₁ K.I₂ K.G₁ K.G₂ K.F c ω he,
        cor_contact_zero_familyBest, cor_contact_zero_familyBest]
      simp only [StripCompetition.U, add_zero]
  simp only [corContact, cor_contact_zero_inStrip, corArrivalMin, cor_contact_zero_arrival,
    add_zero, cor_contact_zero_exit, corTime_zero_chart, hdist, StripCompetition.IsContact]
  change (_ ∧ _) ↔ (_ ∧ (K.D ω c p + K.V ω p ≤ _) ∧ _)
  constructor
  · rintro ⟨hc, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact hxA.not_gt hyA
    have hp : InStrip 0 K.N p := by
      by_cases hpx : p = x
      · exact (hin y hy (hpx.trans_ne hxy)).1
      · exact (hin x hx hpx).1
    have hstrip (z : Vertex 1) (hz : stripTime 0 K.N ω p z ≤ ENNReal.ofReal h) :
        InStrip 0 K.N z := by
      by_cases hpz : p = z
      · exact hpz ▸ hp
      · exact (hin z hz hpz).2
    exact ⟨hp, (hcost hp).1 hc, x, y, hstrip x hx, hstrip y hy, hx, hy, hxA, hyA⟩
  · rintro ⟨hp, hc, x, y, _, _, hx, hy, hxA, hyA⟩
    exact ⟨(hcost hp).2 hc, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩

private theorem pow_contactMass_zero_chart_eq (P : Measure (Config 1)) (K : StripCompetition)
    (hN : 2 ≤ K.N) (h : ℝ) (hh : 0 ≤ h) :
    K.contactMass P h = corContactMass P 0 K.N K.I₁ K.I₂ K.G₁ K.G₂ K.F h := by
  refine lintegral_congr fun c => tsum_congr fun p => ?_
  congr 1
  exact Set.ext fun ω => powContact_zero_iff K hN ω h c hh p

/-- Chart-`0` instance of `ContactBound` in the landed `powCompetition` form (the `hcontact`
hypothesis shape of the old POW theorems). -/
theorem powCompetition_contactMass_le_of_contactBound (P : Measure (Config 1)) (μ : PtNorm 1)
    (a : ℝ) (hcb : ContactBound P μ a) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ a)) := by
  obtain ⟨C, hC, hbound⟩ := hcb κ hκ
  refine ⟨C, hC, fun n hn I₁ I₂ g₁ g₂ f hord h hh => ?_⟩
  have hN : 2 ≤ (n : ℤ) := by exact_mod_cast hn
  rw [pow_contactMass_zero_chart_eq P _ hN h (zero_le_one.trans hh)]
  have ho : corOrderedOffers I₁ I₂ g₁ g₂ (corVertical μ 0 - κ) := by
    rw [cor_contact_zero_vertical]
    rcases hord.2 with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj, hm, hG, hH⟩
    · exact Or.inr ⟨i, j, hij, hi, hj⟩
    · exact Or.inl ⟨i, j, hij, hi, hj, hG, hH, hm⟩
  exact hbound 0 n (by norm_num) hN I₁ I₂ g₁ g₂ f ho
    (by simpa only [cor_contact_zero_vertical] using hord.1) h hh

theorem abs_clipK_le (H f g : ℝ) (hH : 0 ≤ H) : |clipK H f g| ≤ 2 * H ^ 2 := by
  have hneg : -H ≤ H := (neg_nonpos.mpr hH).trans hH
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -H) (b := H) (C := H) (f := fun c => clipH H (min f (g + c))) (fun c _ => by
      rw [Real.norm_eq_abs, abs_le, clipH]
      exact ⟨le_max_left _ _, max_le (hneg) (min_le_right _ _)⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hneg)] at hb
  calc
    |clipK H f g| ≤ H * (H - -H) := hb
    _ = 2 * H ^ 2 := by ring

end FPPCurvature
