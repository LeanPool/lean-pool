/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2ArithSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2TwinEq
public import LeanPool.Kepler.Nli.Engines.OxCompact.Partial2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FinCases

/-!
# Flat Core V2Sound

Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound — Zero-`Taylor*` Jet & DAG Soundness for `FlatCoreV2`.

Imports ONLY `FlatCoreV2ArithSound`, `FlatCoreV2TwinEq`, `OxCompact.Partial2`, and
`Mathlib.Tactic.FinCases`
(ZERO direct or transitive imports of `TaylorSecond*` / `TaylorCert*` / `CoreSound*` / `FlatCore`!).

Proves:
1. `SBoxOk` for `mkSBox56 b`.
2. `SActiveEncl` active-coordinate-skipping invariant (with `hess_rows`) + `sPB56_mem`,
   `sVB56_mem`, `sSlackOk56_pos`.
3. Step soundness for all `SJet56` operations (`const`, `coord`, `add`, `sub`, `mulK`, `sqr`,
   `mulS`, `unary`, `inv`, `sqrt`, `atan`).
4. Generic `sFuseNodes56_sound`, `sFuseNodes56_append`, `sEvalRoot56_sound`,
   `sEvalRoot56_ne_nil`, and `sEvalRoot56_prefix_sqrt_pos`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

/-- Read the fixed-point center interval of an edge coordinate. -/
def SBoxC.get (c : SBoxC) : Fin 6 → SI
  | ⟨0, _⟩ => c.c0 | ⟨1, _⟩ => c.c1 | ⟨2, _⟩ => c.c2
  | ⟨3, _⟩ => c.c3 | ⟨4, _⟩ => c.c4 | ⟨5, _⟩ => c.c5

/-- Read the fixed-point radius of an edge coordinate. -/
def SBoxW.get (w : SBoxW) : Fin 6 → Nat
  | ⟨0, _⟩ => w.w0 | ⟨1, _⟩ => w.w1 | ⟨2, _⟩ => w.w2
  | ⟨3, _⟩ => w.w3 | ⟨4, _⟩ => w.w4 | ⟨5, _⟩ => w.w5

/-- Test whether an edge coordinate is active. -/
def SBoxA.get (a : SBoxA) : Fin 6 → Bool
  | ⟨0, _⟩ => a.a0 | ⟨1, _⟩ => a.a1 | ⟨2, _⟩ => a.a2
  | ⟨3, _⟩ => a.a3 | ⟨4, _⟩ => a.a4 | ⟨5, _⟩ => a.a5

/-- Read a component of the stored six-coordinate vector. -/
def SVec6.get (g : SVec6) : Fin 6 → SI
  | ⟨0, _⟩ => g.p0 | ⟨1, _⟩ => g.p1 | ⟨2, _⟩ => g.p2
  | ⟨3, _⟩ => g.p3 | ⟨4, _⟩ => g.p4 | ⟨5, _⟩ => g.p5

/-- Read a symmetric Hessian enclosure given its two coordinate indices. -/
def SHess6.get (e : SHess6) (i j : Fin 6) : SI :=
  match i.val, j.val with
  | 0, 0 => e.r012.e00
  | 1, 0 | 0, 1 => e.r012.e10 | 1, 1 => e.r012.e11
  | 2, 0 | 0, 2 => e.r012.e20 | 2, 1 | 1, 2 => e.r012.e21 | 2, 2 => e.r012.e22
  | 3, 0 | 0, 3 => (e.r3.getD sRow3Zero).e30 | 3, 1 | 1, 3 => (e.r3.getD sRow3Zero).e31
  | 3, 2 | 2, 3 => (e.r3.getD sRow3Zero).e32 | 3, 3 => (e.r3.getD sRow3Zero).e33
  | 4, 0 | 0, 4 => (e.r4.getD sRow4Zero).e40 | 4, 1 | 1, 4 => (e.r4.getD sRow4Zero).e41
  | 4, 2 | 2, 4 => (e.r4.getD sRow4Zero).e42 | 4, 3 | 3, 4 => (e.r4.getD sRow4Zero).e43
  | 4, 4 => (e.r4.getD sRow4Zero).e44
  | 5, 0 | 0, 5 => (e.r5.getD sRow5Zero).e50 | 5, 1 | 1, 5 => (e.r5.getD sRow5Zero).e51
  | 5, 2 | 2, 5 => (e.r5.getD sRow5Zero).e52 | 5, 3 | 3, 5 => (e.r5.getD sRow5Zero).e53
  | 5, 4 | 4, 5 => (e.r5.getD sRow5Zero).e54 | 5, 5 => (e.r5.getD sRow5Zero).e55
  | _, _ => .zero

/-- Read a gradient enclosure from the interval jet. -/
def SJet56.getG : SJet56 → Fin 6 → SI
  | .const _, _    => .zero
  | .lin _ g, i    => g.get i
  | .full _ g _, i => g.get i

/-- Read a second-derivative enclosure from the interval jet. -/
def SJet56.getE : SJet56 → Fin 6 → Fin 6 → SI
  | .const _, _, _    => .zero
  | .lin _ _, _, _    => .zero
  | .full _ _ e, i, j => e.get i j

end Kepler.Nli.Engines.LpCompact

namespace Kepler.Nli.Engines.LpCompact.V2Sound

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology BigOperators


/-! ## 1. Accessors & `SBoxOk` -/

/-- The fixed-point box data encloses the given rational certificate domain. -/
structure SBoxOk (box : SBox56) (b : CBox6) : Prop where
  valid : boxValidB b.lo b.hi = true
  c_mem : ∀ i : Fin 6, siMem (box.c.get i) (boxMidV2 b i)
  w_ge  : ∀ i : Fin 6, (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) ≤ (box.w.get i : ℝ) / (pSNat56 : ℝ)
  a_eq  : ∀ i : Fin 6, box.a.get i = decide (0 < box.w.get i)

theorem mkSBox56_ok {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    SBoxOk (mkSBox56 b) b := by
  rw [mkSBox56_eq]
  exact {
    valid := hv
    c_mem := fun i => by fin_cases i <;> exact siMem_packQR56 _
    w_ge  := fun i => by fin_cases i <;> exact packQRUpNat56_ge _
    a_eq  := fun i => by fin_cases i <;> rfl
  }

theorem sBoxOk_mid_mem {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    boxMemV2 b (boxMidV2 b) := by
  intro i
  have hle := qrToQ_le_R (List.all_eq_true.mp hb.valid i (List.mem_finRange i))
  have hmid : boxMidV2 b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    unfold boxMidV2; rw [qrMid_toQ_v2]; push_cast; ring
  rw [hmid]; exact ⟨by linarith, by linarith⟩

theorem sBoxOk_convex {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boxMemV2 b (fun i => boxMidV2 b i + t * (x i - boxMidV2 b i)) := by
  intro i
  have hcm := sBoxOk_mid_mem hb i; have hxm := hx i; have ht0 := ht.1; have ht1 := ht.2
  exact ⟨by nlinarith, by nlinarith⟩

theorem sBoxOk_delta_bound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) (i : Fin 6) :
    |x i - boxMidV2 b i| ≤ (box.w.get i : ℝ) / (pSNat56 : ℝ) := by
  have hmid : boxMidV2 b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    unfold boxMidV2; rw [qrMid_toQ_v2]; push_cast; ring
  have hrad : (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) = ((qrToQ (b.hi i) : ℝ) - (qrToQ (b.lo i) : ℝ))
    / 2 := by
    rw [qrRad_toQ_v2]; push_cast; ring
  have hxi := hx i
  have habs : |x i - boxMidV2 b i| ≤ (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) := by
    rw [hmid, hrad, abs_le]; exact ⟨by linarith, by linarith⟩
  exact le_trans habs (hb.w_ge i)

theorem sBoxOk_inactive_delta_zero {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) {i : Fin 6} (hi : box.a.get i = false) :
    x i - boxMidV2 b i = 0 := by
  rw [hb.a_eq, decide_eq_false_iff_not, not_lt, Nat.le_zero] at hi
  have hbd := sBoxOk_delta_bound hb hx i
  rw [hi, Nat.cast_zero, zero_div] at hbd
  exact abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))

/-! ## 2. `SActiveEncl` Invariant & Box-Inflation Bounds -/

/-- The interval jet encloses the real function and its derivatives on the active coordinates. -/
structure SActiveEncl (box : SBox56) (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (X : SJet56) : Prop where
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  v_mem : siMem X.val (f (boxMidV2 b))
  g_mem : ∀ i : Fin 6, box.a.get i = true → siMem (X.getG i) (partial1 i f (boxMidV2 b))
  e_mem : ∀ i j : Fin 6, box.a.get i = true → box.a.get j = true →
    ∀ ξ, boxMemV2 b ξ → siMem (X.getE i j) (partial2 j i f ξ)
  const_ok : ∀ v, X = .const v → ∀ x, boxMemV2 b x → f x = f (boxMidV2 b)
  lin_ok : ∀ v g, X = .lin v g → ∀ i : Fin 6, box.a.get i = true →
    ∀ x, boxMemV2 b x → partial1 i f x = partial1 i f (boxMidV2 b)
  hess_rows : ∀ v g e, X = .full v g e →
    (box.a.a3 = true → e.r3.isSome = true) ∧
    (box.a.a4 = true → e.r4.isSome = true) ∧
    (box.a.a5 = true → e.r5.isSome = true)

private theorem sHess6_get_comm (e : SHess6) (i j : Fin 6) : e.get j i = e.get i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem sActiveEncl_const_p1 {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {v : SI}
    (h : SActiveEncl box b f (.const v)) {i : Fin 6} (hi : box.a.get i = true) :
    partial1 i f (boxMidV2 b) = 0 := by
  simpa [SJet56.getG, siMem] using h.g_mem i hi

private theorem sActiveEncl_const_p2 {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {v : SI}
    (h : SActiveEncl box b f (.const v)) {i j : Fin 6} (hi : box.a.get i = true) (hj : box.a.get j =
      true)
    {ξ : Fin 6 → ℝ} (hξ : boxMemV2 b ξ) :
    partial2 j i f ξ = 0 := by
  simpa [SJet56.getE, siMem] using h.e_mem i j hi hj ξ hξ

private theorem sActiveEncl_lin_p2 {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {v : SI} {g :
  SVec6}
    (h : SActiveEncl box b f (.lin v g)) {i j : Fin 6} (hi : box.a.get i = true) (hj : box.a.get j =
      true)
    {ξ : Fin 6 → ℝ} (hξ : boxMemV2 b ξ) :
    partial2 j i f ξ = 0 := by
  simpa [SJet56.getE, siMem] using h.e_mem i j hi hj ξ hξ

private theorem sPB56_diff_mvt {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    (i : Fin 6) {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    ∃ ξ, boxMemV2 b ξ ∧ partial1 i f x - partial1 i f (boxMidV2 b) =
      ∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ := by
  set c := boxMidV2 b
  set δ : Fin 6 → ℝ := fun k => x k - c k
  set γ : ℝ → (Fin 6 → ℝ) := fun t k => c k + t * δ k
  set G : ℝ → ℝ := fun t => partial1 i f (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, boxMemV2 b (γ t) := fun t ht => sBoxOk_convex hb hx t ht
  have hγ_deriv : ∀ t, HasDerivAt γ δ t := fun t => by
    have hγγ : γ = fun s => c + s • δ := by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]
    rw [hγγ]; exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (∑ k : Fin 6, δ k * partial2 k i f (γ t)) t
    := by
    intro t ht
    have hd := differentiableAt_partial1 (h.diff2 (γ t) (hγ_mem t ht)) i
    have h1 := hd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rwa [clm_apply_eq_sum_coordN] at h1
  obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope G (by norm_num : (0 : ℝ) < 1)
    (fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hG_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  refine ⟨γ τ, hγ_mem τ (Set.Ioo_subset_Icc_self hτ), ?_⟩
  have hG0 : G 0 = partial1 i f c := by simp [G, γ]
  have hG1 : G 1 = partial1 i f x := by
    have : γ 1 = x := by funext k; simp [γ, δ]
    simp [G, this]
  rw [← hG1, ← hG0, ← (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring

private theorem sActiveEncl_const_p1_all {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {v : SI} (h : SActiveEncl box b f (.const v))
    {i : Fin 6} (hi : box.a.get i = true) {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    partial1 i f x = 0 := by
  obtain ⟨ξ, hξ, hdiff⟩ := sPB56_diff_mvt hb h i hx
  have hsum0 : ∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ = 0 := by
    apply Finset.sum_eq_zero; intro k _
    cases hk : box.a.get k
    · simp [sBoxOk_inactive_delta_zero hb hx hk]
    · simp [sActiveEncl_const_p2 h hi hk hξ]
  have hp0 := sActiveEncl_const_p1 h hi
  linarith

private theorem rowSum_bound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {v : SI} {g : SVec6} {e : SHess6}
    (h : SActiveEncl box b f (.full v g e))
    {i : Fin 6} (hi : box.a.get i = true) {x ξ : Fin 6 → ℝ}
    (hx : boxMemV2 b x) (hξ : boxMemV2 b ξ) :
    |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ| ≤
      ((natCeilShift56 (∑ k : Fin 6, wAbs (box.w.get k) (e.get i k)) : Nat) : ℝ) / (pSNat56 : ℝ) :=
        by
  have hpS := pSNat56_pos_R
  have h1 : |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ| ≤
      (∑ k : Fin 6, (wAbs (box.w.get k) (e.get i k) : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    cases hk : box.a.get k
    · rw [sBoxOk_inactive_delta_zero hb hx hk, zero_mul, abs_zero]
      positivity
    · rw [abs_mul]
      have hd := sBoxOk_delta_bound hb hx k
      have he := siMem_wAbs (box.w.get k) (h.e_mem i k hi hk ξ hξ)
      dsimp only [SJet56.getE] at he
      have hwa2 : (box.w.get k : ℝ) / (pSNat56 : ℝ) * |partial2 k i f ξ| ≤
          (wAbs (box.w.get k) (e.get i k) : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
        have := div_le_div_of_nonneg_right he (le_of_lt hpS)
        have hL : (box.w.get k : ℝ) / (pSNat56 : ℝ) * |partial2 k i f ξ| = (box.w.get k : ℝ) *
          |partial2 k i f ξ| / (pSNat56 : ℝ) := by ring
        have hR : (wAbs (box.w.get k) (e.get i k) : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = (wAbs
          (box.w.get k) (e.get i k) : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by ring
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) hwa2
  have hce := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (∑ k : Fin 6, wAbs (box.w.get k)
    (e.get i k))) (le_of_lt hpS)
  rw [Nat.cast_sum] at hce
  have hrw : (∑ k : Fin 6, (wAbs (box.w.get k) (e.get i k) : ℝ)) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      (∑ k : Fin 6, (wAbs (box.w.get k) (e.get i k) : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
        ring
  linarith

private theorem row_nat_eq (w : SBoxW) (e : SHess6) :
    row0Sum w e = natCeilShift56 (∑ k : Fin 6, wAbs (w.get k) (e.get 0 k)) ∧
    row1Sum w e = natCeilShift56 (∑ k : Fin 6, wAbs (w.get k) (e.get 1 k)) ∧
    row2Sum w e = natCeilShift56 (∑ k : Fin 6, wAbs (w.get k) (e.get 2 k)) ∧
    (∀ r3, e.r3 = some r3 → row3Sum w e r3 = natCeilShift56 (∑ k : Fin 6, wAbs (w.get k) (e.get 3
      k))) ∧
    (∀ r4, e.r4 = some r4 → row4Sum w e r4 = natCeilShift56 (∑ k : Fin 6, wAbs (w.get k) (e.get 4
      k))) ∧
    (∀ r5, e.r5 = some r5 → row5Sum w r5 = natCeilShift56 (∑ k : Fin 6, wAbs (w.get k) (e.get 5 k)))
      := by
  have h3 : ∀ (k : Nat) (f : SRow3 → SI), f sRow3Zero = .zero →
      (match e.r3 with | none => 0 | some r => wAbs k (f r)) = wAbs k (f (e.r3.getD sRow3Zero)) :=
        by
    intro k f hf; cases e.r3 with | none => simp only [Option.getD_none, hf, wAbs] | some _ => rfl
  have h4 : ∀ (k : Nat) (f : SRow4 → SI), f sRow4Zero = .zero →
      (match e.r4 with | none => 0 | some r => wAbs k (f r)) = wAbs k (f (e.r4.getD sRow4Zero)) :=
        by
    intro k f hf; cases e.r4 with | none => simp only [Option.getD_none, hf, wAbs] | some _ => rfl
  have h5 : ∀ (k : Nat) (f : SRow5 → SI), f sRow5Zero = .zero →
      (match e.r5 with | none => 0 | some r => wAbs k (f r)) = wAbs k (f (e.r5.getD sRow5Zero)) :=
        by
    intro k f hf; cases e.r5 with | none => simp only [Option.getD_none, hf, wAbs] | some _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold row0Sum; rw [Fin.sum_univ_six]
    exact congrArg natCeilShift56 (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (h3 w.w3 SRow3.e30 rfl)) (h4 w.w4 SRow4.e40 rfl)) (h5 w.w5 SRow5.e50 rfl))
  · unfold row1Sum; rw [Fin.sum_univ_six]
    exact congrArg natCeilShift56 (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (h3 w.w3 SRow3.e31 rfl)) (h4 w.w4 SRow4.e41 rfl)) (h5 w.w5 SRow5.e51 rfl))
  · unfold row2Sum; rw [Fin.sum_univ_six]
    exact congrArg natCeilShift56 (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (h3 w.w3 SRow3.e32 rfl)) (h4 w.w4 SRow4.e42 rfl)) (h5 w.w5 SRow5.e52 rfl))
  · intro r3 hr3; unfold row3Sum; rw [Fin.sum_univ_six]
    refine congrArg natCeilShift56 (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_
      (h4 w.w4 SRow4.e43 rfl)) (h5 w.w5 SRow5.e53 rfl))
    simp only [SBoxW.get, SHess6.get, hr3, Option.getD_some]; rfl
  · intro r4 hr4; unfold row4Sum; rw [Fin.sum_univ_six]
    refine congrArg natCeilShift56 (congrArg₂ (· + ·) ?_ (h5 w.w5 SRow5.e54 rfl))
    simp only [SBoxW.get, SHess6.get, hr4, Option.getD_some]; rfl
  · intro r5 hr5; unfold row5Sum; rw [Fin.sum_univ_six]
    simp only [SBoxW.get, SHess6.get, hr5, Option.getD_some]; rfl

theorem sPB56_mem {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) (i : Fin 6) (hi : box.a.get i = true) :
    siMem ((sPB56 box X).get i) (partial1 i f x) := by
  rw [sPB56_eq]
  cases X with
  | const v =>
      rw [sActiveEncl_const_p1_all hb h hi hx]
      fin_cases i <;> exact siMem_zero
  | lin v g =>
      rw [h.lin_ok v g rfl i hi x hx]
      exact h.g_mem i hi
  | full v g e =>
      obtain ⟨ξ, hξ, hdiff⟩ := sPB56_diff_mvt hb h i hx
      have hrb := rowSum_bound hb h hi hx hξ
      rw [← hdiff] at hrb
      obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := row_nat_eq box.w e
      obtain ⟨ha3, ha4, ha5⟩ := h.hess_rows v g e rfl
      have hgi := h.g_mem i hi
      fin_cases i
      · simp only [sPB56Spec, SVec6.get, SBoxA.get] at hi ⊢; simp only [hi, ↓reduceIte, hr0]; exact
        siMem_inflate hgi hrb
      · simp only [sPB56Spec, SVec6.get, SBoxA.get] at hi ⊢; simp only [hi, ↓reduceIte, hr1]; exact
        siMem_inflate hgi hrb
      · simp only [sPB56Spec, SVec6.get, SBoxA.get] at hi ⊢; simp only [hi, ↓reduceIte, hr2]; exact
        siMem_inflate hgi hrb
      · simp only [sPB56Spec, SVec6.get, SBoxA.get] at hi ⊢
        obtain ⟨r3, h3⟩ := Option.isSome_iff_exists.mp (ha3 hi)
        rw [h3]; dsimp only; rw [hr3 r3 h3]; exact siMem_inflate hgi hrb
      · simp only [sPB56Spec, SVec6.get, SBoxA.get] at hi ⊢
        obtain ⟨r4, h4⟩ := Option.isSome_iff_exists.mp (ha4 hi)
        rw [h4]; dsimp only; rw [hr4 r4 h4]; exact siMem_inflate hgi hrb
      · simp only [sPB56Spec, SVec6.get, SBoxA.get] at hi ⊢
        obtain ⟨r5, h5⟩ := Option.isSome_iff_exists.mp (ha5 hi)
        rw [h5]; dsimp only; rw [hr5 r5 h5]; exact siMem_inflate hgi hrb

private theorem sPB56Spec_mem {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) (i : Fin 6) (hi : box.a.get i = true) :
    siMem ((sPB56Spec box X).get i) (partial1 i f x) := by
  rw [← sPB56_eq]; exact sPB56_mem hb h hx i hi

private theorem gradSum56_bound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    {g : SVec6} (hg : ∀ i : Fin 6, X.getG i = g.get i)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    |∑ i : Fin 6, (x i - boxMidV2 b i) * partial1 i f (boxMidV2 b)| ≤
      (gradSum56 box.w g : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have h1 : |∑ i : Fin 6, (x i - boxMidV2 b i) * partial1 i f (boxMidV2 b)| ≤
      (∑ i : Fin 6, (wAbs (box.w.get i) (g.get i) : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    cases hi : box.a.get i
    · rw [sBoxOk_inactive_delta_zero hb hx hi, zero_mul, abs_zero]
      positivity
    · rw [abs_mul]
      have hd := sBoxOk_delta_bound hb hx i
      have hgi : siMem (g.get i) (partial1 i f (boxMidV2 b)) := by rw [← hg i]; exact h.g_mem i hi
      have he := siMem_wAbs (box.w.get i) hgi
      have hwa2 : (box.w.get i : ℝ) / (pSNat56 : ℝ) * |partial1 i f (boxMidV2 b)| ≤
          (wAbs (box.w.get i) (g.get i) : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
        have := div_le_div_of_nonneg_right he (le_of_lt hpS)
        have hL : (box.w.get i : ℝ) / (pSNat56 : ℝ) * |partial1 i f (boxMidV2 b)| = (box.w.get i :
          ℝ) * |partial1 i f (boxMidV2 b)| / (pSNat56 : ℝ) := by ring
        have hR : (wAbs (box.w.get i) (g.get i) : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = (wAbs
          (box.w.get i) (g.get i) : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by ring
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) hwa2
  have hsum_eq : wAbs box.w.w0 g.p0 + wAbs box.w.w1 g.p1 + wAbs box.w.w2 g.p2 +
      wAbs box.w.w3 g.p3 + wAbs box.w.w4 g.p4 + wAbs box.w.w5 g.p5 =
      ∑ i : Fin 6, wAbs (box.w.get i) (g.get i) := by
    rw [Fin.sum_univ_six]; simp only [SBoxW.get, SVec6.get]
  unfold gradSum56; rw [hsum_eq]
  have hce := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (∑ i : Fin 6, wAbs (box.w.get i)
    (g.get i))) (le_of_lt hpS)
  rw [Nat.cast_sum] at hce
  have hrw : (∑ i : Fin 6, (wAbs (box.w.get i) (g.get i) : ℝ)) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      (∑ i : Fin 6, (wAbs (box.w.get i) (g.get i) : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by ring
  linarith

private theorem hessErr56_bound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {v : SI} {g : SVec6} {e : SHess6}
    (h : SActiveEncl box b f (.full v g e))
    {x ξ : Fin 6 → ℝ} (hx : boxMemV2 b x) (hξ : boxMemV2 b ξ) :
    |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2
      j i f ξ| ≤
      (hessErr56 box e : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := row_nat_eq box.w e
  obtain ⟨ha3, ha4, ha5⟩ := h.hess_rows v g e rfl
  set rowNat : Fin 6 → Nat := fun i =>
    match i with
    | ⟨0, _⟩ => if box.a.a0 then box.w.w0 * row0Sum box.w e else 0
    | ⟨1, _⟩ => if box.a.a1 then box.w.w1 * row1Sum box.w e else 0
    | ⟨2, _⟩ => if box.a.a2 then box.w.w2 * row2Sum box.w e else 0
    | ⟨3, _⟩ => match e.r3 with | none => 0 | some r3 => box.w.w3 * row3Sum box.w e r3
    | ⟨4, _⟩ => match e.r4 with | none => 0 | some r4 => box.w.w4 * row4Sum box.w e r4
    | ⟨5, _⟩ => match e.r5 with | none => 0 | some r5 => box.w.w5 * row5Sum box.w r5
  have hrow_bd : ∀ i : Fin 6,
      |∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        (rowNat i : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
    intro i
    have hfac : ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ =
        (x i - boxMidV2 b i) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i f ξ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, abs_mul]
    cases hi : box.a.get i
    · rw [sBoxOk_inactive_delta_zero hb hx hi, abs_zero, zero_mul]; positivity
    · have hd := sBoxOk_delta_bound hb hx i
      have hrb := rowSum_bound hb h hi hx hξ
      have hmul := mul_le_mul hd hrb (abs_nonneg _) (by positivity)
      have hreq : (box.w.get i : ℝ) * ((natCeilShift56 (∑ k : Fin 6, wAbs (box.w.get k) (e.get i k))
        : Nat) : ℝ) = (rowNat i : ℝ) := by
        fin_cases i
        · simp only [SBoxA.get] at hi; simp [rowNat, SBoxW.get, hi, hr0]
        · simp only [SBoxA.get] at hi; simp [rowNat, SBoxW.get, hi, hr1]
        · simp only [SBoxA.get] at hi; simp [rowNat, SBoxW.get, hi, hr2]
        · simp only [SBoxA.get] at hi
          obtain ⟨r3, h3⟩ := Option.isSome_iff_exists.mp (ha3 hi)
          simp [rowNat, SBoxW.get, h3, hr3 r3 h3]
        · simp only [SBoxA.get] at hi
          obtain ⟨r4, h4⟩ := Option.isSome_iff_exists.mp (ha4 hi)
          simp [rowNat, SBoxW.get, h4, hr4 r4 h4]
        · simp only [SBoxA.get] at hi
          obtain ⟨r5, h5⟩ := Option.isSome_iff_exists.mp (ha5 hi)
          simp [rowNat, SBoxW.get, h5, hr5 r5 h5]
      rw [div_mul_div_comm, hreq] at hmul; exact hmul
  have hsum : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
    partial2 j i f ξ| ≤
      (∑ i : Fin 6, (rowNat i : ℝ)) / (2 * (pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := le_trans
      (Finset.abs_sum_le_sum_abs (fun i : Fin 6 => ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j -
        boxMidV2 b j) * partial2 j i f ξ) Finset.univ)
      (Finset.sum_le_sum fun i _ => hrow_bd i)
    rw [← Finset.sum_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrw : (1 / 2 : ℝ) * ((∑ i : Fin 6, (rowNat i : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 : ℝ))) =
        (∑ i : Fin 6, (rowNat i : ℝ)) / (2 * (pSNat56 : ℝ) * (pSNat56 : ℝ)) := by ring
    linarith
  have htot_eq : hessErr56 box e = natCeilShift57 (∑ i : Fin 6, rowNat i) := by
    unfold hessErr56
    rw [Fin.sum_univ_six]; rfl
  rw [htot_eq]
  have hce := div_le_div_of_nonneg_right (nat_div_le_ceilShift57 (∑ i : Fin 6, rowNat i)) (le_of_lt
    hpS)
  rw [Nat.cast_sum] at hce
  have hrw : (∑ i : Fin 6, (rowNat i : ℝ)) / (2 * (pSNat56 : ℝ)) / (pSNat56 : ℝ) =
      (∑ i : Fin 6, (rowNat i : ℝ)) / (2 * (pSNat56 : ℝ) * (pSNat56 : ℝ)) := by ring
  linarith

theorem sInfl56_bound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    |f x - f (boxMidV2 b)| ≤ (sInfl56 box X : ℝ) / (pSNat56 : ℝ) := by
  cases X with
  | const v =>
      rw [h.const_ok v rfl x hx, sub_self, abs_zero]; simp [sInfl56]
  | lin v g =>
      obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y})
        (sBoxOk_mid_mem hb) (fun y hy t ht => sBoxOk_convex hb hy t ht) h.diff2 hx
      have h2zero : ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2
        j i f ξ = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        cases hi : box.a.get i
        · simp [sBoxOk_inactive_delta_zero hb hx hi]
        · cases hj : box.a.get j
          · simp [sBoxOk_inactive_delta_zero hb hx hj]
          · simp [sActiveEncl_lin_p2 h hi hj hξ]
      have hdiff : f x - f (boxMidV2 b) = ∑ i : Fin 6, (x i - boxMidV2 b i) * partial1 i f (boxMidV2
        b) := by
        rw [h2zero, mul_zero, add_zero] at hT; linarith
      rw [hdiff]
      exact gradSum56_bound hb h (fun _ => rfl) hx
  | full v g e =>
      obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y})
        (sBoxOk_mid_mem hb) (fun y hy t ht => sBoxOk_convex hb hy t ht) h.diff2 hx
      have hdiff : f x - f (boxMidV2 b) =
          (∑ i : Fin 6, (x i - boxMidV2 b i) * partial1 i f (boxMidV2 b)) +
          (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
            partial2 j i f ξ := by
        linarith
      rw [hdiff]
      have hg := gradSum56_bound hb h (fun _ => rfl) hx
      have hh := hessErr56_bound hb h hx hξ
      have htri := abs_add_le
        (∑ i : Fin 6, (x i - boxMidV2 b i) * partial1 i f (boxMidV2 b))
        ((1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
          partial2 j i f ξ)
      unfold sInfl56; rw [Nat.cast_add, add_div]; linarith

theorem sVB56_mem {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (sVB56 box X) (f x) := by
  rw [sVB56_eq]
  have hbd := sInfl56_bound hb h hx
  cases X with
  | const v => rw [h.const_ok v rfl x hx]; exact h.v_mem
  | lin v g => exact siMem_inflate h.v_mem hbd
  | full v g e => exact siMem_inflate h.v_mem hbd

private theorem sVB56Spec_mem {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (sVB56Spec box X) (f x) := by
  rw [← sVB56_eq]; exact sVB56_mem hb h hx

theorem sSlackOk56_pos {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {f : (Fin 6 → ℝ) → ℝ} {X : SJet56} (h : SActiveEncl box b f X)
    (hok : sSlackOk56 box X = true) :
    ∀ x, boxMemV2 b x → 0 < f x := by
  intro x hx
  have hpS := pSNat56_pos_R
  have hbd := sInfl56_bound hb h hx
  have hv := h.v_mem
  rw [sSlackOk56_eq] at hok
  unfold sSlackOk56Spec at hok
  cases hval : X.val with
  | pos lo hi =>
      rw [hval] at hok hv
      simp only [decide_eq_true_eq] at hok
      have hlt : (sInfl56 box X : ℝ) / (pSNat56 : ℝ) < (lo : ℝ) / (pSNat56 : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hok) hpS
      obtain ⟨h1, _⟩ := abs_le.mp hbd
      dsimp only [siMem] at hv
      linarith
  | zero | neg _ _ | mix _ _ => rw [hval] at hok; cases hok

private theorem siNonPos_sound {I : SI} {v : ℝ} (h : siNonPos I = true) (hv : siMem I v) :
    v ≤ 0 := by
  have hpS := pSNat56_pos_R
  cases I with
  | zero => simp only [siMem] at hv; exact le_of_eq hv
  | pos a b =>
      simp only [siNonPos, beq_iff_eq] at h; subst h
      simp only [siMem, Nat.cast_zero, zero_div] at hv; exact hv.2
  | neg a b =>
      simp only [siMem] at hv
      have h0 : -(b : ℝ) / (pSNat56 : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg b)) hpS.le
      exact le_trans hv.2 h0
  | mix a b =>
      simp only [siNonPos, beq_iff_eq] at h; subst h
      simp only [siMem, Nat.cast_zero, zero_div] at hv; exact hv.2

private theorem v2_hasDerivAt_coord (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ) :
    HasDerivAt (fun s => Function.update x k s) (coord k) t := by
  have hupd : (fun s => Function.update x k s) =
      (fun s => Function.update x k t + (s - t) • coord k) := by
    funext s i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
    by_cases h : i = k <;> simp [Function.update, Pi.single, h]
  rw [hupd]
  exact (((hasDerivAt_id t).sub_const t).smul_const (coord k) |>.const_add (Function.update x k
    t)).congr_deriv (by simp)

private theorem v2_hasDerivAt_update {f : (Fin 6 → ℝ) → ℝ} {b : CBox6}
    (hC2 : ∀ y, boxMemV2 b y → ContDiffAt ℝ 2 f y) (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ)
    (ht : boxMemV2 b (Function.update x k t)) :
    HasDerivAt (fun s => f (Function.update x k s)) (partial1 k f (Function.update x k t)) t :=
  ((hC2 _ ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (v2_hasDerivAt_coord x k
    t)

private theorem v2_hasDerivAt_partial1_update {f : (Fin 6 → ℝ) → ℝ} {b : CBox6}
    (hC2 : ∀ y, boxMemV2 b y → ContDiffAt ℝ 2 f y) (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ)
    (ht : boxMemV2 b (Function.update x k t)) :
    HasDerivAt (fun s => partial1 k f (Function.update x k s))
      (partial2 k k f (Function.update x k t)) t :=
  (differentiableAt_partial1 (hC2 _ ht) k).hasFDerivAt.comp_hasDerivAt t (v2_hasDerivAt_coord x k t)

private theorem v2_update_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : boxMemV2 b x)
    (k : Fin 6) {t : ℝ} (ht : t ∈ Set.Icc (qrToQ (b.lo k) : ℝ) (qrToQ (b.hi k) : ℝ)) :
    boxMemV2 b (Function.update x k t) := by
  intro i
  by_cases h : i = k
  · subst h; simp only [Function.update_self]; exact ht
  · simp only [Function.update_of_ne h]; exact hx i

private theorem v2_min_endpoints_of_antitone_deriv {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hanti : AntitoneOn g' (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  by_contra hlt
  have hlt' : g t < min (g a) (g b) := not_le.mp hlt
  have hlt_a : g t < g a := lt_of_lt_of_le hlt' (min_le_left _ _)
  have hlt_b : g t < g b := lt_of_lt_of_le hlt' (min_le_right _ _)
  have hne_a : a < t := lt_of_le_of_ne ht.1 (fun heq => by subst heq; linarith)
  have hne_b : t < b := lt_of_le_of_ne ht.2 (fun heq => by subst heq; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) :=
    fun s hs => (hg s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_deriv_eq_slope g hne_a
    (hcont.mono (Set.Icc_subset_Icc le_rfl ht.2))
    (hdiff.mono (Set.Ioo_subset_Ioo le_rfl ht.2))
  obtain ⟨c2, hc2, hslope2⟩ := exists_deriv_eq_slope g hne_b
    (hcont.mono (Set.Icc_subset_Icc ht.1 le_rfl))
    (hdiff.mono (Set.Ioo_subset_Ioo ht.1 le_rfl))
  have hc1_mem : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2_mem : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  have hg'1 : g' c1 < 0 := by
    rw [← (hg c1 hc1_mem).deriv, hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg'2 : 0 < g' c2 := by
    rw [← (hg c2 hc2_mem).deriv, hslope2]; exact div_pos (by linarith) (by linarith)
  have hle := hanti hc1_mem hc2_mem (le_trans (le_of_lt hc1.2) (le_of_lt hc2.1))
  linarith

theorem sCheckConcave56_sound {box : SBox56} {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (h : SActiveEncl box b ff root) (dim : Fin 6)
    (hok : sCheckConcave56 box root dim = true) :
    ∀ x, boxMemV2 b x →
      min (ff (Function.update x dim (qrToQ (b.lo dim) : ℝ)))
          (ff (Function.update x dim (qrToQ (b.hi dim) : ℝ))) ≤ ff x := by
  rw [sCheckConcave56_eq] at hok
  unfold sCheckConcave56Spec at hok
  dsimp only at hok
  have hact : box.a.get dim = true := by
    revert hok
    fin_cases dim <;>
    · intro hok; simp only at hok
      split at hok
      · cases hok
      · rename_i ha; simpa [SBoxA.get] using ha
  have hdiag : siNonPos (root.getE dim dim) = true := by
    revert hok
    fin_cases dim <;>
    · intro hok; simp only at hok
      split at hok
      · cases hok
      · cases root with
        | const _ => rfl
        | lin _ _ => rfl
        | full _ _ e =>
          dsimp only [SJet56.getE, SHess6.get] at hok ⊢
          first
          | exact hok
          | (cases h3 : e.r3 <;> simp only [h3, Option.getD_none, Option.getD_some] at hok ⊢ <;>
            exact hok)
          | (cases h4 : e.r4 <;> simp only [h4, Option.getD_none, Option.getD_some] at hok ⊢ <;>
            exact hok)
          | (cases h5 : e.r5 <;> simp only [h5, Option.getD_none, Option.getD_some] at hok ⊢ <;>
            exact hok)
  intro x hx
  set a : ℝ := (qrToQ (b.lo dim) : ℝ)
  set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
  set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
  set g' : ℝ → ℝ := fun t => partial1 dim ff (Function.update x dim t)
  have hg_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g (g' t) t :=
    fun t ht => v2_hasDerivAt_update h.diff2 x dim t (v2_update_mem hx dim ht)
  have hg'_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g' (partial2 dim dim ff (Function.update x dim
    t)) t :=
    fun t ht => v2_hasDerivAt_partial1_update h.diff2 x dim t (v2_update_mem hx dim ht)
  have hg'_cont : ContinuousOn g' (Set.Icc a c_hi) :=
    fun t ht => (hg'_diff t ht).continuousAt.continuousWithinAt
  have hg'_diffIoo : DifferentiableOn ℝ g' (Set.Ioo a c_hi) :=
    fun t ht => (hg'_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hderiv2_np : ∀ t ∈ Set.Ioo a c_hi, deriv g' t ≤ 0 := fun t ht => by
    rw [(hg'_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
    exact siNonPos_sound hdiag (h.e_mem dim dim hact hact (Function.update x dim t)
      (v2_update_mem hx dim (Set.Ioo_subset_Icc_self ht)))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a c_hi) hg'_cont
    (by simpa only [interior_Icc] using hg'_diffIoo)
    (by simpa only [interior_Icc] using hderiv2_np)
  have hx_upd : Function.update x dim (x dim) = x := Function.update_eq_self dim x
  simpa only [g, hx_upd] using v2_min_endpoints_of_antitone_deriv hg_diff hanti (hx dim)

/-! ## 3. Step Soundness for All `SJet56` Operations -/

theorem sActiveEncl_const {box : SBox56} {b : CBox6} (k : ℝ) {v : SI} (hv : siMem v k) :
    SActiveEncl box b (fun _ => k) (.const v) where
  diff2 := fun _ _ => contDiffAt_const
  v_mem := hv
  g_mem := fun i _ => by simp [SJet56.getG, partial1, siMem]
  e_mem := fun i j _ _ _ _ => by simp [SJet56.getE, partial2, partial1, siMem]
  const_ok := fun _ _ _ _ => rfl
  lin_ok := (fun _ _ h => by cases h)
  hess_rows := (fun _ _ _ h => by cases h)

theorem sActiveEncl_coord {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (k : Fin 6) {R : SJet56} (hR : mkCoordS56 box k.val = some R) :
    SActiveEncl box b (fun x => x k) R := by
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ), partial1 i (fun y => y k) x = if i = k then 1 else 0 :=
    by
    intro i x
    have hfd : HasFDerivAt (fun y : Fin 6 → ℝ => y k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _
      : Fin 6 => ℝ) k) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt
    unfold partial1; rw [hfd.fderiv]
    simp [coord, Pi.single_apply, eq_comm]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), partial2 j i (fun y => y k) x = 0 := by
    intro j i x; unfold partial2
    have heq : (fun y : Fin 6 → ℝ => partial1 i (fun z => z k) y) = fun _ => if i = k then 1 else 0
      :=
      funext (hp1 i)
    rw [heq]; simp
  have hmk : R = if box.a.get k then
      .lin (box.c.get k) ⟨if k = 0 then siOne56 else .zero, if k = 1 then siOne56 else .zero,
        if k = 2 then siOne56 else .zero, if k = 3 then siOne56 else .zero,
        if k = 4 then siOne56 else .zero, if k = 5 then siOne56 else .zero⟩
      else .const (box.c.get k) := by
    fin_cases k <;> (simp only [mkCoordS56, Option.some.injEq] at hR; subst hR; rfl)
  rw [hmk]
  cases ha : box.a.get k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
      k).contDiff.contDiffAt, hb.c_mem k, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hp1 i]; have hik : i ≠ k := fun h => by rw [h, ha] at hi; cases hi
      simp only [hik, ↓reduceIte]; exact siMem_zero
    · intro i j _ _ ξ _; rw [hp2 j i]; exact siMem_zero
    · intro _ _ x hx; have := sBoxOk_inactive_delta_zero hb hx ha; linarith
    · intro _ _ h; cases h
    · intro _ _ _ h; cases h
  · simp only [↓reduceIte]
    refine ⟨fun _ _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
      k).contDiff.contDiffAt, hb.c_mem k, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _
      rw [hp1 i]; dsimp only [SJet56.getG]
      fin_cases i <;> fin_cases k <;> simp [SVec6.get, siMem_one, siMem_zero]
    · intro i j _ _ ξ _; rw [hp2 j i]; exact siMem_zero
    · intro _ h; cases h
    · intro _ _ _ i _ x _; rw [hp1 i, hp1 i]
    · intro _ _ _ h; cases h

private theorem siAdd_zero_right (s : SI) : siAdd s .zero = s := by cases s <;> rfl
private theorem siAdd_zero_left (s : SI) : siAdd .zero s = s := by rfl
private theorem siSub_zero_right (s : SI) : siSub s .zero = s := by rfl
private theorem siSub_zero_left (s : SI) : siSub .zero s = siNeg s := by cases s <;> rfl
private theorem siMul56_zero_left (s : SI) : siMul56 .zero s = .zero := by rfl

private theorem addR3_getD (a b : Option SRow3) :
    (addR3 a b).getD sRow3Zero =
      ⟨siAdd (a.getD sRow3Zero).e30 (b.getD sRow3Zero).e30,
       siAdd (a.getD sRow3Zero).e31 (b.getD sRow3Zero).e31,
       siAdd (a.getD sRow3Zero).e32 (b.getD sRow3Zero).e32,
       siAdd (a.getD sRow3Zero).e33 (b.getD sRow3Zero).e33⟩ := by
  cases a <;> cases b <;> simp [addR3, sRow3Zero, siAdd_zero_right, siAdd_zero_left]

private theorem addR4_getD (a b : Option SRow4) :
    (addR4 a b).getD sRow4Zero =
      ⟨siAdd (a.getD sRow4Zero).e40 (b.getD sRow4Zero).e40,
       siAdd (a.getD sRow4Zero).e41 (b.getD sRow4Zero).e41,
       siAdd (a.getD sRow4Zero).e42 (b.getD sRow4Zero).e42,
       siAdd (a.getD sRow4Zero).e43 (b.getD sRow4Zero).e43,
       siAdd (a.getD sRow4Zero).e44 (b.getD sRow4Zero).e44⟩ := by
  cases a <;> cases b <;> simp [addR4, sRow4Zero, siAdd_zero_right, siAdd_zero_left]

private theorem addR5_getD (a b : Option SRow5) :
    (addR5 a b).getD sRow5Zero =
      ⟨siAdd (a.getD sRow5Zero).e50 (b.getD sRow5Zero).e50,
       siAdd (a.getD sRow5Zero).e51 (b.getD sRow5Zero).e51,
       siAdd (a.getD sRow5Zero).e52 (b.getD sRow5Zero).e52,
       siAdd (a.getD sRow5Zero).e53 (b.getD sRow5Zero).e53,
       siAdd (a.getD sRow5Zero).e54 (b.getD sRow5Zero).e54,
       siAdd (a.getD sRow5Zero).e55 (b.getD sRow5Zero).e55⟩ := by
  cases a <;> cases b <;> simp [addR5, sRow5Zero, siAdd_zero_right, siAdd_zero_left]

private theorem addH_get (a b : SHess6) (i j : Fin 6) :
    (addH a b).get i j = siAdd (a.get i j) (b.get i j) := by
  fin_cases i <;> fin_cases j <;> simp [addH, SHess6.get, addR012, addR3_getD, addR4_getD,
    addR5_getD]

private theorem negR3_getD (b : Option SRow3) :
    (negR3 b).getD sRow3Zero =
      ⟨siNeg (b.getD sRow3Zero).e30, siNeg (b.getD sRow3Zero).e31,
       siNeg (b.getD sRow3Zero).e32, siNeg (b.getD sRow3Zero).e33⟩ := by
  cases b <;> simp [negR3, sRow3Zero, siNeg]

private theorem negR4_getD (b : Option SRow4) :
    (negR4 b).getD sRow4Zero =
      ⟨siNeg (b.getD sRow4Zero).e40, siNeg (b.getD sRow4Zero).e41,
       siNeg (b.getD sRow4Zero).e42, siNeg (b.getD sRow4Zero).e43, siNeg (b.getD sRow4Zero).e44⟩ :=
         by
  cases b <;> simp [negR4, sRow4Zero, siNeg]

private theorem negR5_getD (b : Option SRow5) :
    (negR5 b).getD sRow5Zero =
      ⟨siNeg (b.getD sRow5Zero).e50, siNeg (b.getD sRow5Zero).e51,
       siNeg (b.getD sRow5Zero).e52, siNeg (b.getD sRow5Zero).e53,
       siNeg (b.getD sRow5Zero).e54, siNeg (b.getD sRow5Zero).e55⟩ := by
  cases b <;> simp [negR5, sRow5Zero, siNeg]

private theorem negH_get (b : SHess6) (i j : Fin 6) :
    (negH b).get i j = siNeg (b.get i j) := by
  fin_cases i <;> fin_cases j <;> simp [negH, SHess6.get, negR012, negR3_getD, negR4_getD,
    negR5_getD]

private theorem subR3_getD (a b : Option SRow3) :
    (subR3 a b).getD sRow3Zero =
      ⟨siSub (a.getD sRow3Zero).e30 (b.getD sRow3Zero).e30,
       siSub (a.getD sRow3Zero).e31 (b.getD sRow3Zero).e31,
       siSub (a.getD sRow3Zero).e32 (b.getD sRow3Zero).e32,
       siSub (a.getD sRow3Zero).e33 (b.getD sRow3Zero).e33⟩ := by
  cases a <;> cases b <;> simp [subR3, negR3, sRow3Zero, siSub_zero_right, siSub_zero_left, siNeg]

private theorem subR4_getD (a b : Option SRow4) :
    (subR4 a b).getD sRow4Zero =
      ⟨siSub (a.getD sRow4Zero).e40 (b.getD sRow4Zero).e40,
       siSub (a.getD sRow4Zero).e41 (b.getD sRow4Zero).e41,
       siSub (a.getD sRow4Zero).e42 (b.getD sRow4Zero).e42,
       siSub (a.getD sRow4Zero).e43 (b.getD sRow4Zero).e43,
       siSub (a.getD sRow4Zero).e44 (b.getD sRow4Zero).e44⟩ := by
  cases a <;> cases b <;> simp [subR4, negR4, sRow4Zero, siSub_zero_right, siSub_zero_left, siNeg]

private theorem subR5_getD (a b : Option SRow5) :
    (subR5 a b).getD sRow5Zero =
      ⟨siSub (a.getD sRow5Zero).e50 (b.getD sRow5Zero).e50,
       siSub (a.getD sRow5Zero).e51 (b.getD sRow5Zero).e51,
       siSub (a.getD sRow5Zero).e52 (b.getD sRow5Zero).e52,
       siSub (a.getD sRow5Zero).e53 (b.getD sRow5Zero).e53,
       siSub (a.getD sRow5Zero).e54 (b.getD sRow5Zero).e54,
       siSub (a.getD sRow5Zero).e55 (b.getD sRow5Zero).e55⟩ := by
  cases a <;> cases b <;> simp [subR5, negR5, sRow5Zero, siSub_zero_right, siSub_zero_left, siNeg]

private theorem subH_get (a b : SHess6) (i j : Fin 6) :
    (subH a b).get i j = siSub (a.get i j) (b.get i j) := by
  fin_cases i <;> fin_cases j <;> simp [subH, SHess6.get, subR012, subR3_getD, subR4_getD,
    subR5_getD]

private theorem mulKH_r3_getD (e : SHess6) (c : SI) :
    ((mulKH e c).r3.getD sRow3Zero) =
      ⟨siMul56 (e.r3.getD sRow3Zero).e30 c, siMul56 (e.r3.getD sRow3Zero).e31 c,
       siMul56 (e.r3.getD sRow3Zero).e32 c, siMul56 (e.r3.getD sRow3Zero).e33 c⟩ := by
  unfold mulKH; dsimp only; cases e.r3 <;> simp [sRow3Zero, siMul56_zero_left]

private theorem mulKH_r4_getD (e : SHess6) (c : SI) :
    ((mulKH e c).r4.getD sRow4Zero) =
      ⟨siMul56 (e.r4.getD sRow4Zero).e40 c, siMul56 (e.r4.getD sRow4Zero).e41 c,
       siMul56 (e.r4.getD sRow4Zero).e42 c, siMul56 (e.r4.getD sRow4Zero).e43 c, siMul56 (e.r4.getD
         sRow4Zero).e44 c⟩ := by
  unfold mulKH; dsimp only; cases e.r4 <;> simp [sRow4Zero, siMul56_zero_left]

private theorem mulKH_r5_getD (e : SHess6) (c : SI) :
    ((mulKH e c).r5.getD sRow5Zero) =
      ⟨siMul56 (e.r5.getD sRow5Zero).e50 c, siMul56 (e.r5.getD sRow5Zero).e51 c,
       siMul56 (e.r5.getD sRow5Zero).e52 c, siMul56 (e.r5.getD sRow5Zero).e53 c,
       siMul56 (e.r5.getD sRow5Zero).e54 c, siMul56 (e.r5.getD sRow5Zero).e55 c⟩ := by
  unfold mulKH; dsimp only; cases e.r5 <;> simp [sRow5Zero, siMul56_zero_left]

private theorem mulKH_get (e : SHess6) (c : SI) (i j : Fin 6) :
    (mulKH e c).get i j = siMul56 (e.get i j) c := by
  fin_cases i <;> fin_cases j <;> simp only [SHess6.get, mulKH_r3_getD, mulKH_r4_getD,
    mulKH_r5_getD] <;> simp [mulKH]

private theorem addG_get (a b : SVec6) (i : Fin 6) : (addG a b).get i = siAdd (a.get i) (b.get i) :=
  by
  fin_cases i <;> rfl
private theorem subG_get (a b : SVec6) (i : Fin 6) : (subG a b).get i = siSub (a.get i) (b.get i) :=
  by
  fin_cases i <;> rfl
private theorem negG_get (b : SVec6) (i : Fin 6) : (negG b).get i = siNeg (b.get i) := by
  fin_cases i <;> rfl
private theorem mulKG_get (a : SVec6) (c : SI) (i : Fin 6) : (mulKG a c).get i = siMul56 (a.get i) c
  := by
  fin_cases i <;> rfl

theorem sActiveEncl_add {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : SJet56}
    (hA : SActiveEncl box b fa A) (hB : SActiveEncl box b fb B) :
    SActiveEncl box b (fun x => fa x + fb x) (sAddJet56 A B) := by
  have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => fa y + fb y) x :=
    fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ x, boxMemV2 b x → ∀ i, partial1 i (fun y => fa y + fb y) x = partial1 i fa x +
    partial1 i fb x :=
    fun x hx i => partial1_add ((hA.diff2 x hx).of_le (by norm_num)) ((hB.diff2 x hx).of_le (by
      norm_num)) i
  have hp2 : ∀ x, boxMemV2 b x → ∀ i j, partial2 j i (fun y => fa y + fb y) x = partial2 j i fa x +
    partial2 j i fb x :=
    fun x hx i j => partial2_add (hA.diff2 x hx) (hB.diff2 x hx) j i
  cases A with
  | const av =>
    cases B with
    | const bv =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, ?_, (fun _ _ h => by cases h), (fun _ _ _ h
        => by cases h)⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hA hi, sActiveEncl_const_p1 hB hi, add_zero];
        exact siMem_zero
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hA hi hj hξ, sActiveEncl_const_p2
        hB hi hj hξ, add_zero]; exact siMem_zero
      · intro _ _ x hx; rw [hA.const_ok av rfl x hx, hB.const_ok bv rfl x hx]
    | lin bv bg =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h =>
        by cases h)⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hA hi, zero_add]; exact hB.g_mem i hi
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hA hi hj hξ, sActiveEncl_lin_p2 hB
        hi hj hξ, add_zero]; exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx, hp1 _ hm, sActiveEncl_const_p1_all hb hA hi hx,
        sActiveEncl_const_p1 hA hi, hB.lin_ok bv bg rfl i hi x hx]
    | full bv bg be =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hA hi, zero_add]; exact hB.g_mem i hi
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hA hi hj hξ, zero_add]; exact
        hB.e_mem i j hi hj ξ hξ
      · intro _ _ _ h; cases h; exact hB.hess_rows bv bg be rfl
  | lin av ag =>
    cases B with
    | const bv =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h =>
        by cases h)⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hB hi, add_zero]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hA hi hj hξ, sActiveEncl_const_p2 hB
        hi hj hξ, add_zero]; exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx, hp1 _ hm, sActiveEncl_const_p1_all hb hB hi hx,
        sActiveEncl_const_p1 hB hi, hA.lin_ok av ag rfl i hi x hx]
    | lin bv bg =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h =>
        by cases h)⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sAddJet56, SJet56.getG]; rw [addG_get]; exact
        siMem_add (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hA hi hj hξ, sActiveEncl_lin_p2 hB hi
        hj hξ, add_zero]; exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx, hp1 _ hm, hA.lin_ok av ag rfl i hi x hx, hB.lin_ok bv
        bg rfl i hi x hx]
    | full bv bg be =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sAddJet56, SJet56.getG]; rw [addG_get]; exact
        siMem_add (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hA hi hj hξ, zero_add]; exact
        hB.e_mem i j hi hj ξ hξ
      · intro _ _ _ h; cases h; exact hB.hess_rows bv bg be rfl
  | full av ag ae =>
    cases B with
    | const bv =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hB hi, add_zero]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hB hi hj hξ, add_zero]; exact
        hA.e_mem i j hi hj ξ hξ
      · intro _ _ _ h; cases h; exact hA.hess_rows av ag ae rfl
    | lin bv bg =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sAddJet56, SJet56.getG]; rw [addG_get]; exact
        siMem_add (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hB hi hj hξ, add_zero]; exact
        hA.e_mem i j hi hj ξ hξ
      · intro _ _ _ h; cases h; exact hA.hess_rows av ag ae rfl
    | full bv bg be =>
      refine ⟨hd2, siMem_add hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sAddJet56, SJet56.getG]; rw [addG_get]; exact
        siMem_add (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ]; dsimp only [sAddJet56, SJet56.getE]; rw [addH_get];
        exact siMem_add (hA.e_mem i j hi hj ξ hξ) (hB.e_mem i j hi hj ξ hξ)
      · intro _ _ _ h; cases h
        obtain ⟨a3, a4, a5⟩ := hA.hess_rows av ag ae rfl
        obtain ⟨b3, b4, b5⟩ := hB.hess_rows bv bg be rfl
        refine ⟨fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
        · obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp (a3 h3); obtain ⟨r2, hr2⟩ :=
          Option.isSome_iff_exists.mp (b3 h3)
          simp [addH, addR3, hr1, hr2]
        · obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp (a4 h4); obtain ⟨r2, hr2⟩ :=
          Option.isSome_iff_exists.mp (b4 h4)
          simp [addH, addR4, hr1, hr2]
        · obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp (a5 h5); obtain ⟨r2, hr2⟩ :=
          Option.isSome_iff_exists.mp (b5 h5)
          simp [addH, addR5, hr1, hr2]

theorem sActiveEncl_sub {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : SJet56}
    (hA : SActiveEncl box b fa A) (hB : SActiveEncl box b fb B) :
    SActiveEncl box b (fun x => fa x - fb x) (sSubJet56 A B) := by
  have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => fa y - fb y) x :=
    fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ x, boxMemV2 b x → ∀ i, partial1 i (fun y => fa y - fb y) x = partial1 i fa x -
    partial1 i fb x :=
    fun x hx i => partial1_sub ((hA.diff2 x hx).of_le (by norm_num)) ((hB.diff2 x hx).of_le (by
      norm_num)) i
  have hp2 : ∀ x, boxMemV2 b x → ∀ i j, partial2 j i (fun y => fa y - fb y) x = partial2 j i fa x -
    partial2 j i fb x :=
    fun x hx i j => partial2_sub (hA.diff2 x hx) (hB.diff2 x hx) j i
  have hneg_rows : ∀ (be : SHess6),
      ((box.a.a3 = true → be.r3.isSome = true) ∧ (box.a.a4 = true → be.r4.isSome = true) ∧ (box.a.a5
        = true → be.r5.isSome = true)) →
      ((box.a.a3 = true → (negH be).r3.isSome = true) ∧ (box.a.a4 = true → (negH be).r4.isSome =
        true) ∧ (box.a.a5 = true → (negH be).r5.isSome = true)) := by
    intro be ⟨b3, b4, b5⟩
    refine ⟨fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (b3 h3); simp [negH, negR3, hr]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (b4 h4); simp [negH, negR4, hr]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (b5 h5); simp [negH, negR5, hr]
  cases A with
  | const av =>
    cases B with
    | const bv =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, ?_, (fun _ _ h => by cases h), (fun _ _ _ h
        => by cases h)⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hA hi, sActiveEncl_const_p1 hB hi, sub_zero];
        exact siMem_zero
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hA hi hj hξ, sActiveEncl_const_p2
        hB hi hj hξ, sub_zero]; exact siMem_zero
      · intro _ _ x hx; rw [hA.const_ok av rfl x hx, hB.const_ok bv rfl x hx]
    | lin bv bg =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h =>
        by cases h)⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hA hi, zero_sub]; dsimp only [sSubJet56,
        SJet56.getG]; rw [negG_get]; exact siMem_neg (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hA hi hj hξ, sActiveEncl_lin_p2 hB
        hi hj hξ, sub_zero]; exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx, hp1 _ hm, sActiveEncl_const_p1_all hb hA hi hx,
        sActiveEncl_const_p1 hA hi, hB.lin_ok bv bg rfl i hi x hx]
    | full bv bg be =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hA hi, zero_sub]; dsimp only [sSubJet56,
        SJet56.getG]; rw [negG_get]; exact siMem_neg (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hA hi hj hξ, zero_sub]; dsimp only
        [sSubJet56, SJet56.getE]; rw [negH_get]; exact siMem_neg (hB.e_mem i j hi hj ξ hξ)
      · intro _ _ _ h; cases h; exact hneg_rows be (hB.hess_rows bv bg be rfl)
  | lin av ag =>
    cases B with
    | const bv =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h =>
        by cases h)⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hB hi, sub_zero]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hA hi hj hξ, sActiveEncl_const_p2 hB
        hi hj hξ, sub_zero]; exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx, hp1 _ hm, sActiveEncl_const_p1_all hb hB hi hx,
        sActiveEncl_const_p1 hB hi, hA.lin_ok av ag rfl i hi x hx]
    | lin bv bg =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h =>
        by cases h)⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sSubJet56, SJet56.getG]; rw [subG_get]; exact
        siMem_sub (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hA hi hj hξ, sActiveEncl_lin_p2 hB hi
        hj hξ, sub_zero]; exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx, hp1 _ hm, hA.lin_ok av ag rfl i hi x hx, hB.lin_ok bv
        bg rfl i hi x hx]
    | full bv bg be =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sSubJet56, SJet56.getG]; rw [subG_get]; exact
        siMem_sub (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hA hi hj hξ, zero_sub]; dsimp only
        [sSubJet56, SJet56.getE]; rw [negH_get]; exact siMem_neg (hB.e_mem i j hi hj ξ hξ)
      · intro _ _ _ h; cases h; exact hneg_rows be (hB.hess_rows bv bg be rfl)
  | full av ag ae =>
    cases B with
    | const bv =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm, sActiveEncl_const_p1 hB hi, sub_zero]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_const_p2 hB hi hj hξ, sub_zero]; exact
        hA.e_mem i j hi hj ξ hξ
      · intro _ _ _ h; cases h; exact hA.hess_rows av ag ae rfl
    | lin bv bg =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sSubJet56, SJet56.getG]; rw [subG_get]; exact
        siMem_sub (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ, sActiveEncl_lin_p2 hB hi hj hξ, sub_zero]; exact
        hA.e_mem i j hi hj ξ hξ
      · intro _ _ _ h; cases h; exact hA.hess_rows av ag ae rfl
    | full bv bg be =>
      refine ⟨hd2, siMem_sub hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm]; dsimp only [sSubJet56, SJet56.getG]; rw [subG_get]; exact
        siMem_sub (hA.g_mem i hi) (hB.g_mem i hi)
      · intro i j hi hj ξ hξ; rw [hp2 _ hξ]; dsimp only [sSubJet56, SJet56.getE]; rw [subH_get];
        exact siMem_sub (hA.e_mem i j hi hj ξ hξ) (hB.e_mem i j hi hj ξ hξ)
      · intro _ _ _ h; cases h
        obtain ⟨a3, a4, a5⟩ := hA.hess_rows av ag ae rfl
        obtain ⟨b3, b4, b5⟩ := hB.hess_rows bv bg be rfl
        refine ⟨fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
        · obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp (a3 h3); obtain ⟨r2, hr2⟩ :=
          Option.isSome_iff_exists.mp (b3 h3)
          simp [subH, subR3, hr1, hr2]
        · obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp (a4 h4); obtain ⟨r2, hr2⟩ :=
          Option.isSome_iff_exists.mp (b4 h4)
          simp [subH, subR4, hr1, hr2]
        · obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp (a5 h5); obtain ⟨r2, hr2⟩ :=
          Option.isSome_iff_exists.mp (b5 h5)
          simp [subH, subR5, hr1, hr2]

theorem sActiveEncl_mulK {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A : SJet56} {c : SI}
    (hA : SActiveEncl box b fa A) (hB : SActiveEncl box b fb (.const c)) :
    SActiveEncl box b (fun x => fa x * fb x) (sMulJetK56 A c) := by
  have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => fa y * fb y) x :=
    fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ x, boxMemV2 b x → ∀ i, box.a.get i = true →
      partial1 i (fun y => fa y * fb y) x = partial1 i fa x * fb (boxMidV2 b) := by
    intro x hx i hi
    rw [partial1_mul ((hA.diff2 x hx).of_le (by norm_num)) ((hB.diff2 x hx).of_le (by norm_num)) i,
        sActiveEncl_const_p1_all hb hB hi hx, hB.const_ok c rfl x hx]; ring
  have hp2 : ∀ x, boxMemV2 b x → ∀ i j, box.a.get i = true → box.a.get j = true →
      partial2 j i (fun y => fa y * fb y) x = partial2 j i fa x * fb (boxMidV2 b) := by
    intro x hx i j hi hj
    rw [partial2_mul (hA.diff2 x hx) (hB.diff2 x hx) j i,
        sActiveEncl_const_p2 hB hi hj hx, sActiveEncl_const_p1_all hb hB hi hx,
        sActiveEncl_const_p1_all hb hB hj hx, hB.const_ok c rfl x hx]; ring
  cases c with
  | zero =>
    have hfb0 : fb (boxMidV2 b) = 0 := hB.v_mem
    refine ⟨hd2, (by dsimp [sMulJetK56, SJet56.val, siMem]; rw [hfb0, mul_zero]), ?_, ?_, ?_, (fun _
      _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · intro i hi; rw [hp1 _ hm i hi, hfb0, mul_zero]; exact siMem_zero
    · intro i j hi hj ξ hξ; rw [hp2 ξ hξ i j hi hj, hfb0, mul_zero]; exact siMem_zero
    · intro _ _ x hx; rw [hB.const_ok .zero rfl x hx, hfb0, mul_zero, mul_zero]
  | pos _ _ | neg _ _ | mix _ _ =>
    cases A with
    | const av =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, ?_, ?_, ?_, (fun _ _ h => by cases h), (fun _ _ _
        h => by cases h)⟩
      · intro i hi; rw [hp1 _ hm i hi, sActiveEncl_const_p1 hA hi, zero_mul]; exact siMem_zero
      · intro i j hi hj ξ hξ; rw [hp2 ξ hξ i j hi hj, sActiveEncl_const_p2 hA hi hj hξ, zero_mul];
        exact siMem_zero
      · intro _ _ x hx; rw [hA.const_ok av rfl x hx, hB.const_ok _ rfl x hx]
    | lin av ag =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), ?_, (fun _ _ _ h
        => by cases h)⟩
      · intro i hi; rw [hp1 _ hm i hi]; dsimp only [sMulJetK56, SJet56.getG]; rw [mulKG_get]; exact
        siMem_mul56 (hA.g_mem i hi) hB.v_mem
      · intro i j hi hj ξ hξ; rw [hp2 ξ hξ i j hi hj, sActiveEncl_lin_p2 hA hi hj hξ, zero_mul];
        exact siMem_zero
      · intro _ _ _ i hi x hx; rw [hp1 x hx i hi, hp1 _ hm i hi, hA.lin_ok av ag rfl i hi x hx]
    | full av ag ae =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
        cases h), ?_⟩
      · intro i hi; rw [hp1 _ hm i hi]; dsimp only [sMulJetK56, SJet56.getG]; rw [mulKG_get]; exact
        siMem_mul56 (hA.g_mem i hi) hB.v_mem
      · intro i j hi hj ξ hξ; rw [hp2 ξ hξ i j hi hj]; dsimp only [sMulJetK56, SJet56.getE]; rw
        [mulKH_get]; exact siMem_mul56 (hA.e_mem i j hi hj ξ hξ) hB.v_mem
      · intro _ _ _ h; cases h
        obtain ⟨a3, a4, a5⟩ := hA.hess_rows av ag ae rfl
        refine ⟨fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (a3 h3); simp [mulKH, hr]
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (a4 h4); simp [mulKH, hr]
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (a5 h5); simp [mulKH, hr]

private theorem sSqrLinH_get (a : SBoxA) (g : SVec6) {i j : Fin 6}
    (hi : a.get i = true) (hj : a.get j = true) :
    (sSqrLinH a g).get i j =
      if j.val ≤ i.val then siDbl (siMul56 (g.get i) (g.get j))
      else siDbl (siMul56 (g.get j) (g.get i)) := by
  fin_cases i <;> fin_cases j <;> simp_all [sSqrLinH, SHess6.get, SBoxA.get, SVec6.get]

private theorem sSqE56_zero (VA pai paj : SI) :
    sSqE56 VA .zero pai paj = siDbl (siMul56 pai paj) := rfl

private theorem sSqrFullH_r3 (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6) (h3 : a.a3 = true) :
    ((sSqrFullH a VA PA e).r3.getD sRow3Zero) =
      ⟨sSqE56 VA (e.r3.getD sRow3Zero).e30 PA.p3 PA.p0, sSqE56 VA (e.r3.getD sRow3Zero).e31 PA.p3
          PA.p1,
       sSqE56 VA (e.r3.getD sRow3Zero).e32 PA.p3 PA.p2, sSqE56 VA (e.r3.getD sRow3Zero).e33 PA.p3
         PA.p3⟩ := by
  unfold sSqrFullH; dsimp only; simp only [h3, ↓reduceIte]; cases e.r3 <;> simp [sRow3Zero,
    sSqE56_zero]

private theorem sSqrFullH_r4 (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6) (h4 : a.a4 = true) :
    ((sSqrFullH a VA PA e).r4.getD sRow4Zero) =
      ⟨sSqE56 VA (e.r4.getD sRow4Zero).e40 PA.p4 PA.p0, sSqE56 VA (e.r4.getD sRow4Zero).e41 PA.p4
          PA.p1,
       sSqE56 VA (e.r4.getD sRow4Zero).e42 PA.p4 PA.p2, sSqE56 VA (e.r4.getD sRow4Zero).e43 PA.p4
         PA.p3,
       sSqE56 VA (e.r4.getD sRow4Zero).e44 PA.p4 PA.p4⟩ := by
  unfold sSqrFullH; dsimp only; simp only [h4, ↓reduceIte]; cases e.r4 <;> simp [sRow4Zero,
    sSqE56_zero]

private theorem sSqrFullH_r5 (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6) (h5 : a.a5 = true) :
    ((sSqrFullH a VA PA e).r5.getD sRow5Zero) =
      ⟨sSqE56 VA (e.r5.getD sRow5Zero).e50 PA.p5 PA.p0, sSqE56 VA (e.r5.getD sRow5Zero).e51 PA.p5
          PA.p1,
       sSqE56 VA (e.r5.getD sRow5Zero).e52 PA.p5 PA.p2, sSqE56 VA (e.r5.getD sRow5Zero).e53 PA.p5
         PA.p3,
       sSqE56 VA (e.r5.getD sRow5Zero).e54 PA.p5 PA.p4, sSqE56 VA (e.r5.getD sRow5Zero).e55 PA.p5
         PA.p5⟩ := by
  unfold sSqrFullH; dsimp only; simp only [h5, ↓reduceIte]; cases e.r5 <;> simp [sRow5Zero,
    sSqE56_zero]

private theorem sSqrFullH_get (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6)
    (_hr : (a.a3 = true → e.r3.isSome = true) ∧ (a.a4 = true → e.r4.isSome = true) ∧ (a.a5 = true →
      e.r5.isSome = true))
    {i j : Fin 6} (hi : a.get i = true) (hj : a.get j = true) :
    (sSqrFullH a VA PA e).get i j =
      if j.val ≤ i.val then sSqE56 VA (e.get i j) (PA.get i) (PA.get j)
      else sSqE56 VA (e.get j i) (PA.get j) (PA.get i) := by
  fin_cases i <;> fin_cases j <;> simp only [SBoxA.get] at hi hj <;>
    simp only [SHess6.get, SVec6.get, sSqrFullH_r3, sSqrFullH_r4, sSqrFullH_r5, hi, hj] <;>
    simp [sSqrFullH]

theorem sActiveEncl_sqr {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa : (Fin 6 → ℝ) → ℝ} {A : SJet56} (hA : SActiveEncl box b fa A) :
    SActiveEncl box b (fun x => fa x * fa x) (sSqrJet56 box A) := by
  have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => fa y * fa y) x :=
    fun x hx => (hA.diff2 x hx).mul (hA.diff2 x hx)
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ i, partial1 i (fun y => fa y * fa y) (boxMidV2 b) =
      partial1 i fa (boxMidV2 b) * fa (boxMidV2 b) + partial1 i fa (boxMidV2 b) * fa (boxMidV2 b) :=
        by
    intro i; rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by
      norm_num)) i]; ring
  have hp2 : ∀ ξ, boxMemV2 b ξ → ∀ i j,
      partial2 j i (fun y => fa y * fa y) ξ =
        (partial2 j i fa ξ * fa ξ + partial1 i fa ξ * partial1 j fa ξ) +
        (partial2 j i fa ξ * fa ξ + partial1 i fa ξ * partial1 j fa ξ) := by
    intro ξ hξ i j; rw [partial2_mul (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]; ring
  cases A with
  | const v =>
    refine ⟨hd2, siMem_mul56 hA.v_mem hA.v_mem, ?_, ?_, ?_, (fun _ _ h => by cases h), (fun _ _ _ h
      => by cases h)⟩
    · intro i hi; rw [hp1 i, sActiveEncl_const_p1 hA hi]; simp [sSqrJet56, SJet56.getG, siMem]
    · intro i j hi hj ξ hξ
      rw [hp2 ξ hξ i j, sActiveEncl_const_p2 hA hi hj hξ, sActiveEncl_const_p1_all hb hA hi hξ,
          sActiveEncl_const_p1_all hb hA hj hξ]; simp [sSqrJet56, SJet56.getE, siMem]
    · intro _ _ x hx; rw [hA.const_ok v rfl x hx]
  | lin v g =>
    refine ⟨hd2, siMem_mul56 hA.v_mem hA.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
      cases h), ?_⟩
    · intro i hi; rw [hp1 i]
      have hgi := siMem_dbl (siMem_mul56 (hA.g_mem i hi) hA.v_mem)
      fin_cases i <;> exact hgi
    · intro i j hi hj ξ hξ
      dsimp only [sSqrJet56, SJet56.getE]
      rw [sSqrLinH_get box.a g hi hj, hp2 ξ hξ i j, sActiveEncl_lin_p2 hA hi hj hξ, zero_mul,
        zero_add]
      rw [hA.lin_ok v g rfl i hi ξ hξ, hA.lin_ok v g rfl j hj ξ hξ]
      split
      · exact siMem_dbl (siMem_mul56 (hA.g_mem i hi) (hA.g_mem j hj))
      · rw [mul_comm (partial1 i fa (boxMidV2 b))]; exact siMem_dbl (siMem_mul56 (hA.g_mem j hj)
        (hA.g_mem i hi))
    · intro _ _ _ h; cases h; simp [sSqrLinH]
  | full v g e =>
    refine ⟨hd2, siMem_mul56 hA.v_mem hA.v_mem, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by
      cases h), ?_⟩
    · intro i hi; rw [hp1 i]
      have hgi := siMem_dbl (siMem_mul56 (hA.g_mem i hi) hA.v_mem)
      fin_cases i <;> exact hgi
    · intro i j hi hj ξ hξ
      dsimp only [sSqrJet56, SJet56.getE]
      rw [sSqrFullH_get box.a _ _ e (hA.hess_rows v g e rfl) hi hj, hp2 ξ hξ i j]
      have hVB := sVB56Spec_mem hb hA hξ
      have hPi := sPB56Spec_mem hb hA hξ i hi
      have hPj := sPB56Spec_mem hb hA hξ j hj
      split
      · exact siMem_dbl (siMem_add (siMem_mul56 (hA.e_mem i j hi hj ξ hξ) hVB) (siMem_mul56 hPi
        hPj))
      · rw [partial2_comm (hA.diff2 ξ hξ) j i, mul_comm (partial1 i fa ξ)]
        exact siMem_dbl (siMem_add (siMem_mul56 (hA.e_mem j i hj hi ξ hξ) hVB) (siMem_mul56 hPj
          hPi))
    · intro _ _ _ h; cases h
      refine ⟨fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
      · cases hr3 : e.r3 <;> simp [sSqrFullH, h3, hr3]
      · cases hr4 : e.r4 <;> simp [sSqrFullH, h4, hr4]
      · cases hr5 : e.r5 <;> simp [sSqrFullH, h5, hr5]

private theorem sMulLinH_get (a : SBoxA) (PA PB : SVec6) {i j : Fin 6}
    (hi : a.get i = true) (hj : a.get j = true) :
    (sMulLinH a PA PB).get i j =
      if j.val ≤ i.val then sMulELin56 (PA.get i) (PA.get j) (PB.get i) (PB.get j)
      else sMulELin56 (PA.get j) (PA.get i) (PB.get j) (PB.get i) := by
  fin_cases i <;> fin_cases j <;> simp_all [sMulLinH, SHess6.get, SBoxA.get, SVec6.get]

theorem sMulFullH_get (a : SBoxA) (VA VB : SI) (PA PB : SVec6) (ae be : SHess6)
    {i j : Fin 6} (hi : a.get i = true) (hj : a.get j = true) :
    (sMulFullH a VA VB PA PB ae be).get i j =
      if j.val ≤ i.val then sMulE56 VA VB (ae.get i j) (be.get i j) (PA.get i) (PA.get j) (PB.get i)
        (PB.get j)
      else sMulE56 VA VB (ae.get j i) (be.get j i) (PA.get j) (PA.get i) (PB.get j) (PB.get i) := by
  fin_cases i <;> fin_cases j <;> simp_all [sMulFullH, SHess6.get, SBoxA.get, SVec6.get]

private theorem sHessZero_get (i j : Fin 6) : sHessZero.get i j = .zero := by
  fin_cases i <;> fin_cases j <;> rfl

theorem sActiveEncl_mulS {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : SJet56}
    (hA : SActiveEncl box b fa A) (hB : SActiveEncl box b fb B) :
    SActiveEncl box b (fun x => fa x * fb x) (sMulJetS56 box A B) := by
  have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => fa y * fb y) x :=
    fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ i, partial1 i (fun y => fa y * fb y) (boxMidV2 b) =
      partial1 i fb (boxMidV2 b) * fa (boxMidV2 b) + partial1 i fa (boxMidV2 b) * fb (boxMidV2 b) :=
        by
    intro i; rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) ((hB.diff2 _ hm).of_le (by
      norm_num)) i]; ring
  have hp2 : ∀ ξ, boxMemV2 b ξ → ∀ i j,
      partial2 j i (fun y => fa y * fb y) ξ =
        (partial2 j i fb ξ * fa ξ + partial1 i fb ξ * partial1 j fa ξ) +
        (partial2 j i fa ξ * fb ξ + partial1 i fa ξ * partial1 j fb ξ) := by
    intro ξ hξ i j; rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]; ring
  have hmulG : ∀ (av bv : SI) (ag bg : SVec6),
      A.val = av → B.val = bv → (∀ i, A.getG i = ag.get i) → (∀ i, B.getG i = bg.get i) →
      ∀ i, box.a.get i = true → siMem ((sMulG56 av bv ag bg).get i) (partial1 i (fun y => fa y * fb
        y) (boxMidV2 b)) := by
    intro av bv ag bg hav hbv hag hbg i hi
    rw [hp1 i]
    have hBg : siMem (bg.get i) (partial1 i fb (boxMidV2 b)) := by rw [← hbg i]; exact hB.g_mem i hi
    have hAv : siMem av (fa (boxMidV2 b)) := by rw [← hav]; exact hA.v_mem
    have hAg : siMem (ag.get i) (partial1 i fa (boxMidV2 b)) := by rw [← hag i]; exact hA.g_mem i hi
    have hBv : siMem bv (fb (boxMidV2 b)) := by rw [← hbv]; exact hB.v_mem
    have h1 := siMem_mul56 hBg hAv
    have h2 := siMem_mul56 hAg hBv
    fin_cases i <;> exact siMem_add h1 h2
  cases A with
  | const av =>
    have hcomm : (fun x => fa x * fb x) = fun x => fb x * fa x := funext fun x => mul_comm _ _
    rw [hcomm]; exact sActiveEncl_mulK hb hB hA
  | lin av ag =>
    cases B with
    | const bv => exact sActiveEncl_mulK hb hA hB
    | lin bv bg =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, hmulG av bv ag bg rfl rfl (fun _ => rfl) (fun _ =>
        rfl), ?_,
              (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h; simp
                [sMulLinH])⟩
      intro i j hi hj ξ hξ
      dsimp only [sMulJetS56, SJet56.getE]
      rw [sMulLinH_get box.a ag bg hi hj, hp2 ξ hξ i j, sActiveEncl_lin_p2 hA hi hj hξ,
          sActiveEncl_lin_p2 hB hi hj hξ, zero_mul, zero_mul, zero_add, zero_add]
      rw [hA.lin_ok av ag rfl i hi ξ hξ, hA.lin_ok av ag rfl j hj ξ hξ,
          hB.lin_ok bv bg rfl i hi ξ hξ, hB.lin_ok bv bg rfl j hj ξ hξ]
      split
      · exact siMem_add (siMem_mul56 (hB.g_mem i hi) (hA.g_mem j hj)) (siMem_mul56 (hA.g_mem i hi)
        (hB.g_mem j hj))
      · have hsym :
            partial1 i fb (boxMidV2 b) * partial1 j fa (boxMidV2 b) +
                  partial1 i fa (boxMidV2 b) * partial1 j fb (boxMidV2 b) =
                partial1 j fb (boxMidV2 b) * partial1 i fa (boxMidV2 b) +
                  partial1 j fa (boxMidV2 b) * partial1 i fb (boxMidV2 b) := by ring
        rw [hsym]
        exact siMem_add (siMem_mul56 (hB.g_mem j hj) (hA.g_mem i hi)) (siMem_mul56 (hA.g_mem j hj)
          (hB.g_mem i hi))
    | full bv bg be =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, hmulG av bv ag bg rfl rfl (fun _ => rfl) (fun _ =>
        rfl), ?_,
              (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h; simp
                [sMulFullH])⟩
      intro i j hi hj ξ hξ
      dsimp only [sMulJetS56, SJet56.getE]
      rw [sMulFullH_get box.a _ _ _ _ sHessZero be hi hj, hp2 ξ hξ i j, sActiveEncl_lin_p2 hA hi hj
        hξ]
      have hVA := sVB56Spec_mem hb hA hξ
      have hAi : siMem (ag.get i) (partial1 i fa ξ) := by
        rw [hA.lin_ok av ag rfl i hi ξ hξ]
        exact hA.g_mem i hi
      have hAj : siMem (ag.get j) (partial1 j fa ξ) := by
        rw [hA.lin_ok av ag rfl j hj ξ hξ]
        exact hA.g_mem j hj
      have hBi := sPB56Spec_mem hb hB hξ i hi
      have hBj := sPB56Spec_mem hb hB hξ j hj
      split
      · rw [sHessZero_get, show (0 : ℝ) * fb ξ = 0 * 0 by ring]
        exact siMem_add (siMem_add (siMem_mul56 (hB.e_mem i j hi hj ξ hξ) hVA) (siMem_mul56 hBi
          hAj))
                        (siMem_add (siMem_mul56 siMem_zero siMem_zero) (siMem_mul56 hAi hBj))
      · rw [sHessZero_get, partial2_comm (hB.diff2 ξ hξ) j i, show (0 : ℝ) * fb ξ = 0 * 0 by ring]
        have hsym : (partial2 i j fb ξ * fa ξ + partial1 i fb ξ * partial1 j fa ξ) +
            (0 * 0 + partial1 i fa ξ * partial1 j fb ξ) =
            (partial2 i j fb ξ * fa ξ + partial1 j fb ξ * partial1 i fa ξ) +
            (0 * 0 + partial1 j fa ξ * partial1 i fb ξ) := by ring
        rw [hsym]
        exact siMem_add (siMem_add (siMem_mul56 (hB.e_mem j i hj hi ξ hξ) hVA) (siMem_mul56 hBj
          hAi))
                        (siMem_add (siMem_mul56 siMem_zero siMem_zero) (siMem_mul56 hAj hBi))
  | full av ag ae =>
    cases B with
    | const bv => exact sActiveEncl_mulK hb hA hB
    | lin bv bg =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, hmulG av bv ag bg rfl rfl (fun _ => rfl) (fun _ =>
        rfl), ?_,
              (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h; simp
                [sMulFullH])⟩
      intro i j hi hj ξ hξ
      dsimp only [sMulJetS56, SJet56.getE]
      rw [sMulFullH_get box.a _ _ _ _ ae sHessZero hi hj, hp2 ξ hξ i j, sActiveEncl_lin_p2 hB hi hj
        hξ]
      have hVB := sVB56Spec_mem hb hB hξ
      have hAi := sPB56Spec_mem hb hA hξ i hi
      have hAj := sPB56Spec_mem hb hA hξ j hj
      have hBi : siMem (bg.get i) (partial1 i fb ξ) := by
        rw [hB.lin_ok bv bg rfl i hi ξ hξ]
        exact hB.g_mem i hi
      have hBj : siMem (bg.get j) (partial1 j fb ξ) := by
        rw [hB.lin_ok bv bg rfl j hj ξ hξ]
        exact hB.g_mem j hj
      split
      · rw [sHessZero_get, show (0 : ℝ) * fa ξ = 0 * 0 by ring]
        exact siMem_add (siMem_add (siMem_mul56 siMem_zero siMem_zero) (siMem_mul56 hBi hAj))
                        (siMem_add (siMem_mul56 (hA.e_mem i j hi hj ξ hξ) hVB) (siMem_mul56 hAi
                          hBj))
      · rw [sHessZero_get, partial2_comm (hA.diff2 ξ hξ) j i, show (0 : ℝ) * fa ξ = 0 * 0 by ring]
        have hsym : (0 * 0 + partial1 i fb ξ * partial1 j fa ξ) +
            (partial2 i j fa ξ * fb ξ + partial1 i fa ξ * partial1 j fb ξ) =
            (0 * 0 + partial1 j fb ξ * partial1 i fa ξ) +
            (partial2 i j fa ξ * fb ξ + partial1 j fa ξ * partial1 i fb ξ) := by ring
        rw [hsym]
        exact siMem_add (siMem_add (siMem_mul56 siMem_zero siMem_zero) (siMem_mul56 hBj hAi))
                        (siMem_add (siMem_mul56 (hA.e_mem j i hj hi ξ hξ) hVB) (siMem_mul56 hAj
                          hBi))
    | full bv bg be =>
      refine ⟨hd2, siMem_mul56 hA.v_mem hB.v_mem, hmulG av bv ag bg rfl rfl (fun _ => rfl) (fun _ =>
        rfl), ?_,
              (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h; simp
                [sMulFullH])⟩
      intro i j hi hj ξ hξ
      dsimp only [sMulJetS56, SJet56.getE]
      rw [sMulFullH_get box.a _ _ _ _ ae be hi hj, hp2 ξ hξ i j]
      have hVA := sVB56Spec_mem hb hA hξ; have hVB := sVB56Spec_mem hb hB hξ
      have hAi := sPB56Spec_mem hb hA hξ i hi; have hAj := sPB56Spec_mem hb hA hξ j hj
      have hBi := sPB56Spec_mem hb hB hξ i hi; have hBj := sPB56Spec_mem hb hB hξ j hj
      split
      · exact siMem_add (siMem_add (siMem_mul56 (hB.e_mem i j hi hj ξ hξ) hVA) (siMem_mul56 hBi
        hAj))
                        (siMem_add (siMem_mul56 (hA.e_mem i j hi hj ξ hξ) hVB) (siMem_mul56 hAi
                          hBj))
      · rw [partial2_comm (hA.diff2 ξ hξ) j i, partial2_comm (hB.diff2 ξ hξ) j i]
        have hsym : (partial2 i j fb ξ * fa ξ + partial1 i fb ξ * partial1 j fa ξ) +
            (partial2 i j fa ξ * fb ξ + partial1 i fa ξ * partial1 j fb ξ) =
            (partial2 i j fb ξ * fa ξ + partial1 j fb ξ * partial1 i fa ξ) +
            (partial2 i j fa ξ * fb ξ + partial1 j fa ξ * partial1 i fb ξ) := by ring
        rw [hsym]
        exact siMem_add (siMem_add (siMem_mul56 (hB.e_mem j i hj hi ξ hξ) hVA) (siMem_mul56 hBj
          hAi))
                        (siMem_add (siMem_mul56 (hA.e_mem j i hj hi ξ hξ) hVB) (siMem_mul56 hAj
                          hBi))

private theorem sUnaryLinH_get (a : SBoxA) (S g : SVec6) {i j : Fin 6}
    (hi : a.get i = true) (hj : a.get j = true) :
    (sUnaryLinH a S g).get i j =
      if j.val ≤ i.val then siMul56 (S.get j) (g.get i)
      else siMul56 (S.get i) (g.get j) := by
  fin_cases i <;> fin_cases j <;> simp_all [sUnaryLinH, SHess6.get, SBoxA.get, SVec6.get]

theorem sUnaryFullH_get (a : SBoxA) (uFb : SI) (S PA : SVec6) (e : SHess6)
    {i j : Fin 6} (hi : a.get i = true) (hj : a.get j = true) :
    (sUnaryFullH a uFb S PA e).get i j =
      if j.val ≤ i.val then sUEH56 uFb (e.get i j) (PA.get i) (S.get j)
      else sUEH56 uFb (e.get j i) (PA.get j) (S.get i) := by
  fin_cases i <;> fin_cases j <;> simp_all [sUnaryFullH, SHess6.get, SBoxA.get, SVec6.get]

theorem sActiveEncl_unary {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (u : ℝ → ℝ) {fa : (Fin 6 → ℝ) → ℝ} {A : SJet56} (hA : SActiveEncl box b fa A)
    (uV uFv uFb uSb : SI)
    (huC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (fa x))
    (huV : siMem uV (u (fa (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (fa (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (fa x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (fa x))) :
    SActiveEncl box b (fun x => u (fa x)) (sUnaryJet56 box A uV uFv uFb uSb) := by
  have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => u (fa y)) x :=
    fun x hx => (huC2 x hx).comp x (hA.diff2 x hx)
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ i, partial1 i (fun y => u (fa y)) (boxMidV2 b) =
      partial1 i fa (boxMidV2 b) * deriv u (fa (boxMidV2 b)) := by
    intro i; change partial1 i (u ∘ fa) (boxMidV2 b) = _
    rw [partial1_comp ((huC2 _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by norm_num)) i];
      ring
  have hp2 : ∀ ξ, boxMemV2 b ξ → ∀ i j,
      partial2 j i (fun y => u (fa y)) ξ =
        (partial1 j fa ξ * deriv (deriv u) (fa ξ)) * partial1 i fa ξ +
        partial2 j i fa ξ * deriv u (fa ξ) := by
    intro ξ hξ i j; change partial2 j i (u ∘ fa) ξ = _
    rw [partial2_comp (huC2 ξ hξ) (hA.diff2 ξ hξ) j i]; ring
  cases A with
  | const v =>
    refine ⟨hd2, huV, ?_, ?_, ?_, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · intro i hi; rw [hp1 i, sActiveEncl_const_p1 hA hi, zero_mul]; exact siMem_zero
    · intro i j hi hj ξ hξ
      rw [hp2 ξ hξ i j, sActiveEncl_const_p1_all hb hA hi hξ, sActiveEncl_const_p2 hA hi hj hξ]
      simp [sUnaryJet56, SJet56.getE, siMem]
    · intro _ _ x hx; rw [hA.const_ok v rfl x hx]
  | lin v g =>
    refine ⟨hd2, huV, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by
      cases h; simp [sUnaryLinH])⟩
    · intro i hi; rw [hp1 i]; dsimp only [sUnaryJet56, SJet56.getG]; rw [mulKG_get]
      exact siMem_mul56 (hA.g_mem i hi) huFv
    · intro i j hi hj ξ hξ
      dsimp only [sUnaryJet56, SJet56.getE]
      rw [sUnaryLinH_get box.a _ g hi hj, hp2 ξ hξ i j, sActiveEncl_lin_p2 hA hi hj hξ, zero_mul,
        add_zero]
      rw [hA.lin_ok v g rfl i hi ξ hξ, hA.lin_ok v g rfl j hj ξ hξ]
      split
      · rw [mulKG_get]; exact siMem_mul56 (siMem_mul56 (hA.g_mem j hj) (huSb ξ hξ)) (hA.g_mem i hi)
      · rw [mulKG_get, show (partial1 j fa (boxMidV2 b) * deriv (deriv u) (fa ξ)) * partial1 i fa
        (boxMidV2 b) =
            (partial1 i fa (boxMidV2 b) * deriv (deriv u) (fa ξ)) * partial1 j fa (boxMidV2 b) by
              ring]
        exact siMem_mul56 (siMem_mul56 (hA.g_mem i hi) (huSb ξ hξ)) (hA.g_mem j hj)
  | full v g e =>
    refine ⟨hd2, huV, ?_, ?_, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by
      cases h; simp [sUnaryFullH])⟩
    · intro i hi; rw [hp1 i]; dsimp only [sUnaryJet56, SJet56.getG]; rw [mulKG_get]
      exact siMem_mul56 (hA.g_mem i hi) huFv
    · intro i j hi hj ξ hξ
      dsimp only [sUnaryJet56, SJet56.getE]
      rw [sUnaryFullH_get box.a _ _ _ e hi hj, hp2 ξ hξ i j]
      have hPi := sPB56Spec_mem hb hA hξ i hi; have hPj := sPB56Spec_mem hb hA hξ j hj
      split
      · unfold sUEH56; rw [mulKG_get]
        exact siMem_add (siMem_mul56 (siMem_mul56 hPj (huSb ξ hξ)) hPi)
                        (siMem_mul56 (hA.e_mem i j hi hj ξ hξ) (huFb ξ hξ))
      · unfold sUEH56; rw [mulKG_get, partial2_comm (hA.diff2 ξ hξ) j i]
        have hsym : (partial1 j fa ξ * deriv (deriv u) (fa ξ)) * partial1 i fa ξ +
            partial2 i j fa ξ * deriv u (fa ξ) =
            (partial1 i fa ξ * deriv (deriv u) (fa ξ)) * partial1 j fa ξ +
            partial2 i j fa ξ * deriv u (fa ξ) := by ring
        rw [hsym]
        exact siMem_add (siMem_mul56 (siMem_mul56 hPi (huSb ξ hξ)) hPj)
                        (siMem_mul56 (hA.e_mem j i hj hi ξ hξ) (huFb ξ hξ))

private theorem deriv_inv_v2 {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ => s⁻¹) t = -(t⁻¹ * t⁻¹) := by
  rw [(hasDerivAt_inv ht).deriv]; field_simp [ht]

private theorem deriv2_inv_v2 {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ => s⁻¹)) t = (t⁻¹ * t⁻¹ * t⁻¹) + (t⁻¹ * t⁻¹ * t⁻¹) := by
  have hev : deriv (fun s : ℝ => s⁻¹) =ᶠ[𝓝 t] fun s : ℝ => -(s ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs; exact (hasDerivAt_inv hs).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (-(-(2 * t) / (t ^ 2) ^ 2)) t := (h1.inv
    (pow_ne_zero 2 ht)).neg
  rw [h2.deriv]; field_simp [ht]; ring

private theorem deriv_sqrt_v2 {t : ℝ} (ht : 0 < t) :
    deriv Real.sqrt t = (2 * Real.sqrt t)⁻¹ := by
  simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv

private theorem deriv2_sqrt_v2 {t : ℝ} (ht : 0 < t) :
    deriv (deriv Real.sqrt) t = -((2 * Real.sqrt t)⁻¹ * (2 * t)⁻¹) := by
  have hev : deriv Real.sqrt =ᶠ[𝓝 t] fun s : ℝ => (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact deriv_sqrt_v2 hs
  rw [hev.deriv_eq]
  have hsq : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt (ne_of_gt ht)).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ => (2 * Real.sqrt s)⁻¹) (-(2 * (1 / (2 * Real.sqrt t))) / (2 *
    Real.sqrt t) ^ 2) t :=
    h1.inv (mul_ne_zero two_ne_zero hsq)
  rw [h2.deriv]
  have hsq3 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  field_simp [ne_of_gt ht, hsq]; nlinarith

private theorem deriv2_arctan_v2 (t : ℝ) :
    deriv (deriv Real.arctan) t = (-2 * t) / (1 + t ^ 2) ^ 2 := by
  have hev : deriv Real.arctan =ᶠ[𝓝 t] fun s : ℝ => (1 + s ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun s => by simp [one_div, (Real.hasDerivAt_arctan s).deriv]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s ^ 2) (0 + 2 * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
  have h2 : HasDerivAt (fun s : ℝ => ((1 : ℝ) + s ^ 2)⁻¹) (-(0 + 2 * t ^ (2 - 1)) / (1 + t ^ 2) ^ 2)
    t :=
    h1.inv (by positivity : (1 + t ^ 2) ≠ 0)
  rw [h2.deriv]; ring

theorem sActiveEncl_inv {invPosOnly : Bool} {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet56} (hA : SActiveEncl box b fa A)
    (hR : sInvJet56 invPosOnly box A = some R) :
    (invPosOnly = true → ∀ x, boxMemV2 b x → 0 < fa x) ∧
    SActiveEncl box b (fun x => (fa x)⁻¹) R := by
  have hinv_mem : ∀ {I U : SI} {v : ℝ},
      (if invPosOnly then siInvPos56 else siInv56) I = some U → siMem I v → v ≠ 0 ∧ siMem U v⁻¹ :=
        by
    intro I U v hok hv
    cases invPosOnly
    · exact siMem_inv56 hok hv
    · obtain ⟨hp, hm⟩ := siMem_invPos56 hok hv; exact ⟨ne_of_gt hp, hm⟩
  have hinv_pos : ∀ {I U : SI} {v : ℝ}, invPosOnly = true →
      (if invPosOnly then siInvPos56 else siInv56) I = some U → siMem I v → 0 < v := by
    intro I U v hp hok hv; subst hp; exact (siMem_invPos56 hok hv).1
  unfold sInvJet56 at hR
  cases A with
  | const v =>
    dsimp only at hR
    cases hok : (if invPosOnly then siInvPos56 else siInv56) v with
    | none => simp [hok] at hR
    | some r =>
      simp only [hok, Option.some.injEq] at hR; subst hR
      obtain ⟨hne, hrm⟩ := hinv_mem hok hA.v_mem
      have hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => (fa y)⁻¹) x := fun x hx =>
        (contDiffAt_inv ℝ (by rw [hA.const_ok v rfl x hx]; exact hne)).comp x (hA.diff2 x hx)
      refine ⟨fun hp x hx => by rw [hA.const_ok v rfl x hx]; exact hinv_pos hp hok hA.v_mem,
              ⟨hd2, hrm, ?_, ?_, ?_, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩
      · intro i hi
        have heq : partial1 i ((fun s : ℝ => s⁻¹) ∘ fa) (boxMidV2 b) =
            deriv (fun s : ℝ => s⁻¹) (fa (boxMidV2 b)) * partial1 i fa (boxMidV2 b) :=
          partial1_comp (contDiffAt_inv ℝ hne)
            ((hA.diff2 _ (sBoxOk_mid_mem hb)).of_le (by norm_num)) i
        dsimp only [Function.comp_def] at heq
        rw [heq, sActiveEncl_const_p1 hA hi, mul_zero]; exact siMem_zero
      · intro i j hi hj ξ hξ
        have hneξ : fa ξ ≠ 0 := by rw [hA.const_ok v rfl ξ hξ]; exact hne
        have heq : partial2 j i ((fun s : ℝ => s⁻¹) ∘ fa) ξ =
            (deriv (deriv (fun s : ℝ => s⁻¹)) (fa ξ) * partial1 j fa ξ) * partial1 i fa ξ +
            deriv (fun s : ℝ => s⁻¹) (fa ξ) * partial2 j i fa ξ :=
          partial2_comp (contDiffAt_inv ℝ hneξ) (hA.diff2 ξ hξ) j i
        dsimp only [Function.comp_def] at heq
        rw [heq, sActiveEncl_const_p1_all hb hA hi hξ, sActiveEncl_const_p2 hA hi hj hξ, mul_zero,
          mul_zero, add_zero]
        exact siMem_zero
      · intro _ _ x hx; rw [hA.const_ok v rfl x hx]
  | lin v g =>
    dsimp only [SJet56.val] at hR
    cases hV : (if invPosOnly then siInvPos56 else siInv56) v with
    | none => simp [hV] at hR
    | some invV =>
      cases hB : (if invPosOnly then siInvPos56 else siInv56) (sVB56Spec box (.lin v g)) with
      | none => simp [hV, hB] at hR
      | some invB =>
        simp only [hV, hB, Option.some.injEq] at hR; subst hR
        obtain ⟨hneM, hinvV⟩ := hinv_mem hV hA.v_mem
        refine ⟨fun hp x hx => hinv_pos hp hB (sVB56Spec_mem hb hA hx),
                sActiveEncl_unary hb (fun s => s⁻¹) hA _ _ _ _ ?_ hinvV ?_ ?_ ?_⟩
        · intro x hx; exact contDiffAt_inv ℝ (hinv_mem hB (sVB56Spec_mem hb hA hx)).1
        · rw [deriv_inv_v2 hneM]; exact siMem_neg (siMem_mul56 hinvV hinvV)
        · intro x hx
          obtain ⟨hne, hmem⟩ := hinv_mem hB (sVB56Spec_mem hb hA hx)
          rw [deriv_inv_v2 hne]; exact siMem_neg (siMem_mul56 hmem hmem)
        · intro x hx
          obtain ⟨hne, hmem⟩ := hinv_mem hB (sVB56Spec_mem hb hA hx)
          rw [deriv2_inv_v2 hne]; exact siMem_dbl (siMem_mul56 (siMem_mul56 hmem hmem) hmem)
  | full v g e =>
    dsimp only [SJet56.val] at hR
    cases hV : (if invPosOnly then siInvPos56 else siInv56) v with
    | none => simp [hV] at hR
    | some invV =>
      cases hB : (if invPosOnly then siInvPos56 else siInv56) (sVB56Spec box (.full v g e)) with
      | none => simp [hV, hB] at hR
      | some invB =>
        simp only [hV, hB, Option.some.injEq] at hR; subst hR
        obtain ⟨hneM, hinvV⟩ := hinv_mem hV hA.v_mem
        refine ⟨fun hp x hx => hinv_pos hp hB (sVB56Spec_mem hb hA hx),
                sActiveEncl_unary hb (fun s => s⁻¹) hA _ _ _ _ ?_ hinvV ?_ ?_ ?_⟩
        · intro x hx; exact contDiffAt_inv ℝ (hinv_mem hB (sVB56Spec_mem hb hA hx)).1
        · rw [deriv_inv_v2 hneM]; exact siMem_neg (siMem_mul56 hinvV hinvV)
        · intro x hx
          obtain ⟨hne, hmem⟩ := hinv_mem hB (sVB56Spec_mem hb hA hx)
          rw [deriv_inv_v2 hne]; exact siMem_neg (siMem_mul56 hmem hmem)
        · intro x hx
          obtain ⟨hne, hmem⟩ := hinv_mem hB (sVB56Spec_mem hb hA hx)
          rw [deriv2_inv_v2 hne]; exact siMem_dbl (siMem_mul56 (siMem_mul56 hmem hmem) hmem)

theorem sActiveEncl_sqrt {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet56} {p0 p1 p2 p3 : QR}
    (hA : SActiveEncl box b fa A) (hR : sSqrtJet56 box p0 p1 p2 p3 A = some R) :
    (∀ x, boxMemV2 b x → 0 < fa x) ∧ SActiveEncl box b (fun x => Real.sqrt (fa x)) R := by
  unfold sSqrtJet56 at hR; dsimp only at hR
  cases hV : siSqrtBr56 A.val p0 p1 with
  | none => simp [hV] at hR
  | some uV =>
    cases hB : siSqrtBr56 (sVB56Spec box A) p2 p3 with
    | none => simp [hV, hB] at hR
    | some uB =>
      cases hFv : siInvPos56 (siDbl uV) with
      | none => simp [hV, hB, hFv] at hR
      | some uFv =>
        cases hFb : siInvPos56 (siDbl uB) with
        | none => simp [hV, hB, hFv, hFb] at hR
        | some uFb =>
          cases hI2 : siInvPos56 (siDbl (sVB56Spec box A)) with
          | none => simp [hV, hB, hFv, hFb, hI2] at hR
          | some inv2VB =>
            simp only [hV, hB, hFv, hFb, hI2, Option.some.injEq] at hR; subst hR
            obtain ⟨hposM, huV⟩ := siMem_sqrtBr56 hV hA.v_mem
            have hposAll : ∀ x, boxMemV2 b x → 0 < fa x :=
              fun x hx => (siMem_sqrtBr56 hB (sVB56Spec_mem hb hA hx)).1
            refine ⟨hposAll, sActiveEncl_unary hb Real.sqrt hA _ _ _ _ ?_ huV ?_ ?_ ?_⟩
            · intro x hx; exact Real.contDiffAt_sqrt (ne_of_gt (hposAll x hx))
            · rw [deriv_sqrt_v2 hposM, two_mul]
              exact (siMem_invPos56 hFv (siMem_dbl huV)).2
            · intro x hx
              obtain ⟨hpx, huBx⟩ := siMem_sqrtBr56 hB (sVB56Spec_mem hb hA hx)
              rw [deriv_sqrt_v2 hpx, two_mul]
              exact (siMem_invPos56 hFb (siMem_dbl huBx)).2
            · intro x hx
              obtain ⟨hpx, huBx⟩ := siMem_sqrtBr56 hB (sVB56Spec_mem hb hA hx)
              rw [deriv2_sqrt_v2 hpx, two_mul, two_mul]
              exact siMem_neg (siMem_mul56 (siMem_invPos56 hFb (siMem_dbl huBx)).2
                (siMem_invPos56 hI2 (siMem_dbl (sVB56Spec_mem hb hA hx))).2)

theorem sActiveEncl_atan {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet56}
    (hA : SActiveEncl box b fa A) (hR : sAtanJet56 box A = some R) :
    SActiveEncl box b (fun x => Real.arctan (fa x)) R := by
  unfold sAtanJet56 at hR; injection hR with hReq; subst hReq
  refine sActiveEncl_unary hb Real.arctan hA _ _ _ _
    (fun _ _ => Real.contDiff_arctan.contDiffAt) (siMem_atanValue56 hA.v_mem) ?_ ?_ ?_
  · rw [(Real.hasDerivAt_arctan _).deriv, one_div]; exact siMem_atanFirst56 hA.v_mem
  · intro x hx; rw [(Real.hasDerivAt_arctan _).deriv, one_div]
    exact siMem_atanFirst56 (sVB56Spec_mem hb hA hx)
  · intro x hx; rw [deriv2_arctan_v2]; exact siMem_capTight56 (sVB56Spec_mem hb hA hx)

/-! ## 4. Generic `sFuseNodes56` / `sEvalRoot56` Soundness & Prefix Lemmas -/

/-- Generic real-number node evaluator (shared by `evalLpFunI`, `evalOxFunI`, `evalFlatFunI`). -/
noncomputable def evalV2Fun (evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ))
    (prevF : List ((Fin 6 → ℝ) → ℝ)) (nd : NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 =>
      match idxGetG prevF nd.a, idxGetG prevF nd.b with
      | some fa, some fb => some (fun x => fa x + fb x)
      | _, _ => none
  | 3 =>
      match idxGetG prevF nd.a, idxGetG prevF nd.b with
      | some fa, some fb => some (fun x => fa x - fb x)
      | _, _ => none
  | 4 =>
      match idxGetG prevF nd.a, idxGetG prevF nd.b with
      | some fa, some fb => some (fun x => fa x * fb x)
      | _, _ => none
  | 5 => match idxGetG prevF nd.a with | some fa => some (fun x => (fa x)⁻¹) | none => none
  | 6 => match idxGetG prevF nd.a with | some fa => some (fun x => Real.sqrt (fa x)) | none => none
  | 7 => evalLit7 nd
  | 11 =>
      match idxGetG prevF nd.a with
      | some fa => some (fun x => Real.arctan (fa x))
      | none => none
  | _ => none

/-- Interpret the interval evaluation nodes as real functions using the supplied literal
interpreter. -/
noncomputable def foldV2 (evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)) :
    List (NNode 6) → List ((Fin 6 → ℝ) → ℝ) → Option (List ((Fin 6 → ℝ) → ℝ))
  | [], acc => some acc
  | nd :: rest, acc =>
      match evalV2Fun evalLit7 acc nd with
      | some f => foldV2 evalLit7 rest (f :: acc)
      | none => none

private theorem idxGetG_cons_v2 {α : Type} {x : α} {pre : List α} {i : Nat} (hi : i ≤ pre.length) :
    idxGetG (x :: pre) i = if i = pre.length then some x else idxGetG pre i := by
  unfold idxGetG
  simp only [List.length_cons, Nat.add_sub_cancel]
  by_cases heq : i = pre.length
  · subst heq; simp [nthOptG]
  · have hsub : pre.length - i = (pre.length - 1 - i) + 1 := by omega
    simp only [heq, ↓reduceIte]; rw [hsub]; rfl

theorem sRule56_sound {invPosOnly : Bool}
    {lit7 : NNode 6 → Option SJet56} {evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (hlit7 : ∀ nd R fr, lit7 nd = some R → evalLit7 nd = some fr → SActiveEncl box b fr R)
    (pre : Tree4 SJet56) (prevF : List ((Fin 6 → ℝ) → ℝ))
    (hpre : ∀ (i : Nat) (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ),
      i < prevF.length → pre.get i = some A → idxGetG prevF i = some fa → SActiveEncl box b fa A)
    (nd : NNode 6) (hkids : pKidsOK prevF.length nd = true)
    {R : SJet56} {fr : (Fin 6 → ℝ) → ℝ}
    (hR : sRule56 invPosOnly lit7 box pre nd = some R)
    (hF : evalV2Fun evalLit7 prevF nd = some fr) :
    SActiveEncl box b fr R := by
  have hget : ∀ i A, i < prevF.length → pre.get i = some A →
      ∃ fa, idxGetG prevF i = some fa ∧ SActiveEncl box b fa A := by
    intro i A hi hA
    have hsome : ∃ fa, idxGetG prevF i = some fa := by
      unfold idxGetG
      have hnth : ∀ {α : Type} (l : List α) (k : Nat), k < l.length → ∃ v, nthOptG l k = some v :=
        by
        intro α l; induction l with
        | nil => intro k hk; simp at hk
        | cons x xs ih =>
          intro k hk; cases k with
          | zero => exact ⟨x, rfl⟩
          | succ k' => exact ih k' (by simp at hk; omega)
      exact hnth prevF (prevF.length - 1 - i) (by omega)
    obtain ⟨fa, hfa⟩ := hsome
    exact ⟨fa, hfa, hpre i A fa hi hA hfa⟩
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  simp only [sRule56] at hR
  simp only [evalV2Fun] at hF
  match op with
  | 0 =>
      injection hR with hR'; subst hR'; injection hF with hF'; subst hF'
      exact sActiveEncl_const (qrToQ p0 : ℝ) (siMem_packQR56 p0)
  | 1 =>
      simp only at hR; simp only at hF
      split at hF
      · rename_i hlt; injection hF with hF'; subst hF'
        exact sActiveEncl_coord hb ⟨a, hlt⟩ hR
      · cases hF
  | 2 =>
      simp only [pKidsOK, Bool.and_eq_true, decide_eq_true_eq] at hkids
      cases hA : pre.get a with
      | none => simp [hA] at hR
      | some A =>
        cases hB : pre.get nb with
        | none => simp [hA, hB] at hR
        | some B =>
          simp only [hA, hB, Option.some.injEq] at hR; subst hR
          obtain ⟨fa, hfa, hAE⟩ := hget a A hkids.1 hA
          obtain ⟨fb, hfb, hBE⟩ := hget nb B hkids.2 hB
          simp only [hfa, hfb, Option.some.injEq] at hF; subst hF
          exact sActiveEncl_add hb hAE hBE
  | 3 =>
      simp only [pKidsOK, Bool.and_eq_true, decide_eq_true_eq] at hkids
      cases hA : pre.get a with
      | none => simp [hA] at hR
      | some A =>
        cases hB : pre.get nb with
        | none => simp [hA, hB] at hR
        | some B =>
          simp only [hA, hB, Option.some.injEq] at hR; subst hR
          obtain ⟨fa, hfa, hAE⟩ := hget a A hkids.1 hA
          obtain ⟨fb, hfb, hBE⟩ := hget nb B hkids.2 hB
          simp only [hfa, hfb, Option.some.injEq] at hF; subst hF
          exact sActiveEncl_sub hb hAE hBE
  | 4 =>
      simp only at hR; simp only at hF
      simp only [pKidsOK, Bool.and_eq_true, decide_eq_true_eq] at hkids
      split at hR
      · rename_i heq
        have hab : a = nb := by simpa using heq
        subst hab
        cases hA : pre.get a with
        | none => simp [hA] at hR
        | some A =>
          simp only [hA, Option.some.injEq] at hR; subst hR
          obtain ⟨fa, hfa, hAE⟩ := hget a A hkids.1 hA
          simp only [hfa, Option.some.injEq] at hF; subst hF
          exact sActiveEncl_sqr hb hAE
      · cases hA : pre.get a with
        | none => simp [hA] at hR
        | some A =>
          cases hB : pre.get nb with
          | none => simp [hA, hB] at hR
          | some B =>
            simp only [hA, hB, Option.some.injEq] at hR; subst hR
            obtain ⟨fa, hfa, hAE⟩ := hget a A hkids.1 hA
            obtain ⟨fb, hfb, hBE⟩ := hget nb B hkids.2 hB
            simp only [hfa, hfb, Option.some.injEq] at hF; subst hF
            exact sActiveEncl_mulS hb hAE hBE
  | 5 =>
      simp only [pKidsOK, decide_eq_true_eq] at hkids
      cases hA : pre.get a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        obtain ⟨fa, hfa, hAE⟩ := hget a A hkids hA
        simp only [hfa, Option.some.injEq] at hF; subst hF
        exact (sActiveEncl_inv hb hAE hR).2
  | 6 =>
      simp only [pKidsOK, decide_eq_true_eq] at hkids
      cases hA : pre.get a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        obtain ⟨fa, hfa, hAE⟩ := hget a A hkids hA
        simp only [hfa, Option.some.injEq] at hF; subst hF
        exact (sActiveEncl_sqrt hb hAE hR).2
  | 7 => exact hlit7 _ R fr hR hF
  | 11 =>
      simp only [pKidsOK, Bool.and_eq_true, decide_eq_true_eq] at hkids
      cases hA : pre.get a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        obtain ⟨fa, hfa, hAE⟩ := hget a A hkids.1 hA
        simp only [hfa, Option.some.injEq] at hF; subst hF
        exact sActiveEncl_atan hb hAE hR
  | 8 | 9 | 10 | _ + 12 => cases hR

theorem sFuseNodes56_sound {invPosOnly : Bool}
    {lit7 : NNode 6 → Option SJet56} {evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (hlit7 : ∀ nd R fr, lit7 nd = some R → evalLit7 nd = some fr → SActiveEncl box b fr R) :
    ∀ (nodes : List (NNode 6)) (pre : Tree4 SJet56) (last : Option SJet56)
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (root : SJet56) (outF : List ((Fin 6 → ℝ) → ℝ)),
      (∀ (i : Nat) (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ),
        i < prevF.length → pre.get i = some A → idxGetG prevF i = some fa → SActiveEncl box b fa A)
          →
      (∀ (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ) (restF : List ((Fin 6 → ℝ) → ℝ)),
        last = some A → prevF = fa :: restF → SActiveEncl box b fa A) →
      sFuseNodes56 invPosOnly lit7 box nodes prevF.length pre last = some root →
      foldV2 evalLit7 nodes prevF = some outF →
      ∀ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
        outF = ff :: fs → SActiveEncl box b ff root
  | [], _, last, prevF, root, outF, _, hlast, hout, houtF, ff, fs, hff => by
      simp only [sFuseNodes56] at hout
      simp only [foldV2, Option.some.injEq] at houtF; subst houtF
      exact hlast root ff fs hout hff
  | nd :: rest, pre, _, prevF, root, outF, hpre, _, hout, houtF, ff, fs, hff => by
      simp only [sFuseNodes56] at hout
      split at hout
      · rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hlen16, hkids⟩ := hok
        cases hR : sRule56 invPosOnly lit7 box pre nd with
        | none => simp [hR] at hout
        | some R =>
          simp only [hR] at hout
          simp only [foldV2] at houtF
          cases hfr : evalV2Fun evalLit7 prevF nd with
          | none => simp [hfr] at houtF
          | some fr =>
            simp only [hfr] at houtF
            have hRE : SActiveEncl box b fr R := sRule56_sound hb hlit7 pre prevF hpre nd hkids hR
              hfr
            cases rest with
            | nil =>
              simp only [sFuseNodes56, Option.some.injEq] at hout; subst hout
              simp only [foldV2, Option.some.injEq] at houtF; subst houtF
              injection hff with h1 _; subst h1; exact hRE
            | cons nd2 rest2 =>
              have hpre' : ∀ (i : Nat) (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ),
                  i < (fr :: prevF).length → (pre.setAux 8 prevF.length R).get i = some A →
                  idxGetG (fr :: prevF) i = some fa → SActiveEncl box b fa A := by
                intro i A fa hi hAi hfi
                simp only [List.length_cons] at hi
                rw [Tree4.get_setAux 7 pre prevF.length i R (by omega)] at hAi
                rw [idxGetG_cons_v2 (by omega)] at hfi
                by_cases heq : i = prevF.length
                · simp only [heq, ↓reduceIte, Option.some.injEq] at hAi hfi; subst hAi; subst hfi;
                  exact hRE
                · simp only [heq, ↓reduceIte] at hAi hfi; exact hpre i A fa (by omega) hAi hfi
              have hlast' : ∀ (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ) (restF : List ((Fin 6 → ℝ) → ℝ)),
                  some R = some A → fr :: prevF = fa :: restF → SActiveEncl box b fa A := by
                intro A fa _ h1 h2; injection h1 with h1'; injection h2 with h2' _; subst h1'; subst
                  h2'; exact hRE
              exact sFuseNodes56_sound hb hlit7 (nd2 :: rest2) (pre.setAux 8 prevF.length R) (some
                R)
                (fr :: prevF) root outF hpre' hlast' (by simpa [List.length_cons] using hout) houtF
                  ff fs hff
      · cases hout

theorem sEvalRoot56_sound {invPosOnly : Bool}
    {lit7 : NNode 6 → Option SJet56} {evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (hlit7 : ∀ nd R fr, lit7 nd = some R → evalLit7 nd = some fr → SActiveEncl box b fr R)
    {nodes : List (NNode 6)} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hfold : foldV2 evalLit7 nodes [] = some (ff :: fs))
    (heval : sEvalRoot56 invPosOnly lit7 box nodes = some root) :
    SActiveEncl box b ff root := by
  rw [sEvalRoot56_eq] at heval
  exact sFuseNodes56_sound hb hlit7 nodes .empty none [] root (ff :: fs)
    (fun i _ _ hi _ _ => by simp at hi) (fun _ _ _ h _ => by cases h) heval hfold ff fs rfl

theorem sEvalRoot56_ne_nil {invPosOnly : Bool} {lit7 : NNode 6 → Option SJet56}
    {box : SBox56} {nodes : List (NNode 6)} {root : SJet56}
    (heval : sEvalRoot56 invPosOnly lit7 box nodes = some root) :
    nodes ≠ [] := by
  rw [sEvalRoot56_eq] at heval
  intro hnil; subst hnil; simp [sEvalRoot56Spec, sFuseNodes56] at heval

private theorem foldV2_idxGetG_preserve (evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)) :
    ∀ (nodes : List (NNode 6)) (prevF outF : List ((Fin 6 → ℝ) → ℝ)),
      foldV2 evalLit7 nodes prevF = some outF →
      ∀ i, i < prevF.length → idxGetG outF i = idxGetG prevF i
  | [], _, _, h, _, _ => by simp only [foldV2, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, prevF, outF, h, i, hi => by
      simp only [foldV2] at h
      cases hf : evalV2Fun evalLit7 prevF nd with
      | none => simp [hf] at h
      | some f =>
        simp only [hf] at h
        rw [foldV2_idxGetG_preserve evalLit7 rest (f :: prevF) outF h i (by simp; omega)]
        rw [idxGetG_cons_v2 (le_of_lt hi), ite_eq_right (ne_of_lt hi)]

/-- When `invPosOnly = true`, every `op = 5` (`inv`) node in a successful `sFuseNodes56` run has
strictly positive argument across ALL points of `b`! -/
theorem sFuseNodes56_invPos
    {lit7 : NNode 6 → Option SJet56} {evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (hlit7 : ∀ nd R fr, lit7 nd = some R → evalLit7 nd = some fr → SActiveEncl box b fr R) :
    ∀ (nodes : List (NNode 6)) (pre : Tree4 SJet56) (last : Option SJet56)
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (root : SJet56) (outF : List ((Fin 6 → ℝ) → ℝ)),
      (∀ (i : Nat) (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ),
        i < prevF.length → pre.get i = some A → idxGetG prevF i = some fa → SActiveEncl box b fa A)
          →
      sFuseNodes56 true lit7 box nodes prevF.length pre last = some root →
      foldV2 evalLit7 nodes prevF = some outF →
      ∀ m ∈ nodes, m.op = 5 → ∀ f, idxGetG outF m.a = some f → ∀ x, boxMemV2 b x → 0 < f x
  | [], _, _, _, _, _, _, _, _, m, hm, _, _, _, _, _ => by cases hm
  | nd :: rest, pre, _, prevF, root, outF, hpre, hout, houtF, m, hm, hop, f, hf, x, hx => by
      simp only [sFuseNodes56] at hout
      split at hout
      · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        cases hR : sRule56 true lit7 box pre nd with
        | none => simp [hR] at hout
        | some R =>
          simp only [hR] at hout
          simp only [foldV2] at houtF
          cases hfr : evalV2Fun evalLit7 prevF nd with
          | none => simp [hfr] at houtF
          | some fr =>
            simp only [hfr] at houtF
            have hRE := sRule56_sound hb hlit7 pre prevF hpre nd hok.2 hR hfr
            rcases List.mem_cons.mp hm with hmeq | hmem_rest
            · subst m
              rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
              dsimp only at hop hf; subst hop
              simp only [pKidsOK, decide_eq_true_eq] at hok
              have ha_lt : a < prevF.length := hok.2
              have hpres := foldV2_idxGetG_preserve evalLit7 rest (fr :: prevF) outF houtF a (by
                simp; omega)
              rw [hpres, idxGetG_cons_v2 (le_of_lt ha_lt), ite_eq_right (ne_of_lt ha_lt)] at hf
              simp only [sRule56] at hR
              cases hA : pre.get a with
              | none => simp [hA] at hR
              | some A =>
                simp only [hA] at hR
                exact (sActiveEncl_inv hb (hpre a A f ha_lt hA hf) hR).1 rfl x hx
            · cases rest with
              | nil => cases hmem_rest
              | cons nd2 rest2 =>
                have hpre' : ∀ (i : Nat) (A : SJet56) (fa : (Fin 6 → ℝ) → ℝ),
                    i < (fr :: prevF).length → (pre.setAux 8 prevF.length R).get i = some A →
                    idxGetG (fr :: prevF) i = some fa → SActiveEncl box b fa A := by
                  intro i A fa hi hAi hfi
                  simp only [List.length_cons] at hi
                  rw [Tree4.get_setAux 7 pre prevF.length i R (by omega)] at hAi
                  rw [idxGetG_cons_v2 (by omega)] at hfi
                  by_cases heq : i = prevF.length
                  · simp only [heq, ↓reduceIte, Option.some.injEq] at hAi hfi; subst hAi; subst hfi;
                    exact hRE
                  · simp only [heq, ↓reduceIte] at hAi hfi; exact hpre i A fa (by omega) hAi hfi
                exact sFuseNodes56_invPos hb hlit7 (nd2 :: rest2) (pre.setAux 8 prevF.length R)
                  (some R)
                  (fr :: prevF) root outF hpre' (by simpa [List.length_cons] using hout) houtF
                  m hmem_rest hop f hf x hx
      · cases hout

theorem sEvalRoot56_invPos_sound
    {lit7 : NNode 6 → Option SJet56} {evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (hlit7 : ∀ nd R fr, lit7 nd = some R → evalLit7 nd = some fr → SActiveEncl box b fr R)
    {nodes : List (NNode 6)} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hfold : foldV2 evalLit7 nodes [] = some (ff :: fs))
    (heval : sEvalRoot56 true lit7 box nodes = some root) :
    SActiveEncl box b ff root ∧
    (∀ m ∈ nodes, m.op = 5 → ∀ f, idxGetG (ff :: fs) m.a = some f → ∀ x, boxMemV2 b x → 0 < f x) :=
  ⟨sEvalRoot56_sound hb hlit7 hfold heval,
   sFuseNodes56_invPos hb hlit7 nodes .empty none [] root (ff :: fs)
     (fun i _ _ hi _ _ => by simp at hi) (by rwa [sEvalRoot56_eq] at heval) hfold⟩

/-- Direct positivity theorem for any `sqrt` node embedded anywhere in a `sEvalRoot56` DAG!
If `sEvalRoot56` succeeds on `pref ++ nd :: tail` with `nd.op = 6` (`sqrt`), and `pref` evaluates
semantically under `foldV2` to `acc` whose `nd.a`-th entry is `fa`, then `0 < fa x` on ALL of `b`!
-/
theorem sEvalRoot56_prefix_sqrt_pos {invPosOnly : Bool}
    {lit7 : NNode 6 → Option SJet56} {evalLit7 : NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (hlit7 : ∀ nd R fr, lit7 nd = some R → evalLit7 nd = some fr → SActiveEncl box b fr R)
    {pref tail : List (NNode 6)} {nd : NNode 6} {root : SJet56}
    {acc : List ((Fin 6 → ℝ) → ℝ)} {fa : (Fin 6 → ℝ) → ℝ}
    (hop : nd.op = 6) (_hpref_ne : pref ≠ [])
    (hfold : foldV2 evalLit7 pref [] = some acc)
    (hidx : idxGetG acc nd.a = some fa)
    (heval : sEvalRoot56 invPosOnly lit7 box (pref ++ nd :: tail) = some root) :
    ∀ x, boxMemV2 b x → 0 < fa x := by
  rw [sEvalRoot56_eq] at heval
  -- Run `sFuseNodes56` over `pref` and prove the Tree4 invariant holds for EVERY index <
  -- pref.length!
  have htree_inv : ∀ (ns : List (NNode 6)) (pre : Tree4 SJet56) (last : Option SJet56)
      (prevF : List ((Fin 6 → ℝ) → ℝ)) (outF : List ((Fin 6 → ℝ) → ℝ))
      (nd0 : NNode 6) (tail0 : List (NNode 6)) (root0 : SJet56),
      (∀ i A fa0, i < prevF.length → pre.get i = some A → idxGetG prevF i = some fa0 → SActiveEncl
        box b fa0 A) →
      foldV2 evalLit7 ns prevF = some outF →
      sFuseNodes56 invPosOnly lit7 box (ns ++ nd0 :: tail0) prevF.length pre last = some root0 →
      ∃ preMid lastMid,
        (∀ i A fa0, i < outF.length → preMid.get i = some A → idxGetG outF i = some fa0 →
          SActiveEncl box b fa0 A) ∧
        sFuseNodes56 invPosOnly lit7 box (nd0 :: tail0) outF.length preMid lastMid = some root0 :=
          by
    intro ns; induction ns with
    | nil =>
      intro pre last prevF outF nd0 tail0 root0 hpre hf hs
      simp only [foldV2, Option.some.injEq] at hf; subst hf
      exact ⟨pre, last, hpre, hs⟩
    | cons n rs ih =>
      intro pre last prevF outF nd0 tail0 root0 hpre hf hs
      simp only [List.cons_append, sFuseNodes56] at hs
      split at hs
      · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        cases hR : sRule56 invPosOnly lit7 box pre n with
        | none => simp [hR] at hs
        | some R =>
          simp only [hR] at hs
          simp only [foldV2] at hf
          cases hfr : evalV2Fun evalLit7 prevF n with
          | none => simp [hfr] at hf
          | some fr =>
            simp only [hfr] at hf
            have hRE := sRule56_sound hb hlit7 pre prevF hpre n hok.2 hR hfr
            have hpre' : ∀ i A fa0, i < (fr :: prevF).length →
                (pre.setAux 8 prevF.length R).get i = some A →
                idxGetG (fr :: prevF) i = some fa0 → SActiveEncl box b fa0 A := by
              intro i A fa0 hi hAi hfi
              simp only [List.length_cons] at hi
              rw [Tree4.get_setAux 7 pre prevF.length i R (by omega)] at hAi
              rw [idxGetG_cons_v2 (by omega)] at hfi
              by_cases heq : i = prevF.length
              · simp only [heq, ↓reduceIte, Option.some.injEq] at hAi hfi; subst hAi; subst hfi;
                exact hRE
              · simp only [heq, ↓reduceIte] at hAi hfi; exact hpre i A fa0 (by omega) hAi hfi
            cases rs with
            | nil =>
              exact ih (pre.setAux 8 prevF.length R) (some R) (fr :: prevF) outF nd0 tail0 root0
                hpre' hf
                (by simpa [List.length_cons] using hs)
            | cons n2 rs2 =>
              exact ih (pre.setAux 8 prevF.length R) (some R) (fr :: prevF) outF nd0 tail0 root0
                hpre' hf
                (by simpa [List.length_cons] using hs)
      · cases hs
  obtain ⟨preMid, lastMid, hinv, hstep⟩ :=
    htree_inv pref .empty none [] acc nd tail root (fun i _ _ hi _ _ => by simp at hi) hfold heval
  simp only [sFuseNodes56] at hstep
  split at hstep
  · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    cases hR : sRule56 invPosOnly lit7 box preMid nd with
    | none => simp [hR] at hstep
    | some R =>
      rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
      dsimp only at hop hidx; subst hop
      simp only [pKidsOK, decide_eq_true_eq] at hok
      simp only [sRule56] at hR
      cases hA : preMid.get a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        have hAE := hinv a A fa hok.2 hA hidx
        exact (sActiveEncl_sqrt hb hAE hR).1
  · cases hstep

/-- All nodes in a successful `sFuseNodes56` run satisfy `pKidsOK` at their exact step index. -/
theorem sFuseNodes56_all_kidsOK {invPosOnly : Bool} {lit7 : NNode 6 → Option SJet56}
    {box : SBox56} :
    ∀ (nodes : List (NNode 6)) (len : Nat) (pre : Tree4 SJet56) (last : Option SJet56) (root :
      SJet56),
      sFuseNodes56 invPosOnly lit7 box nodes len pre last = some root →
      ∀ (k : Nat) (nd : NNode 6), nodes[k]? = some nd → pKidsOK (len + k) nd = true
  | [], _, _, _, _, _, k, _, hk => by simp at hk
  | n :: rs, len, pre, _, root, h, k, nd, hk => by
      simp only [sFuseNodes56] at h
      split at h
      · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        cases hR : sRule56 invPosOnly lit7 box pre n with
        | none => simp [hR] at h
        | some R =>
          simp only [hR] at h
          cases k with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; simpa
            using hok.2
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            have ih := sFuseNodes56_all_kidsOK rs (len + 1) _ (some R) root h k' nd hk
            rwa [show len + 1 + k' = len + (k' + 1) by omega] at ih
      · cases h

end Kepler.Nli.Engines.LpCompact.V2Sound
