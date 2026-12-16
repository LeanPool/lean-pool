/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.AdjointRank

/-! The global small generating set on which both projections
have logarithmic rank at the same time. -/

@[expose] public noncomputable section
namespace BGT.Root
open Layers Finset Local Local.Paths Gap.Small
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {K : Local.Budget} {A T X : Finset G}
  {u E i k : ℕ}


open Classical in
/-- The finite normal kernel and rank data from the adjoint construction on the subgroup generated
by `T`. -/
def AdjointData (T : Finset G) (k : ℕ) : Prop :=
  let V := Layers.span T
  ∃ (I : Subgroup V) (_ : I.Normal) (r : ℕ), Finite I ∧ (I.map V.subtype : Set G) ⊆ T ∧
    2 ^ r ≤ 2 * k ^ 7 ∧ Alphabet ((sect V T).image (QuotientGroup.mk' I)) (r + 1) ∧
    RankLE (⊤ : Subgroup ((V ⧸ I) ⧸ Subgroup.center (V ⧸ I))) r

open Classical in
theorem Rich.target_room {h : (Global.total G).Covered K A}
    [Fintype (Window (Global.total G) A)] (Z : Rich h E) (l : i ≤ 7 * u + 1) :
    (innerSet Z.profile Z.reg (target E u)) ^ i ⊆ A ^ 4 := by
  let T := innerSet Z.profile Z.reg (target E u)
  intro x hx
  have v : x ∈ (Global.total G).power T i := by rw [Global.power]; exact hx
  obtain ⟨w, ⟨len, mem⟩, p⟩ := v
  have e := Z.reg.fold Z.profile (target_pos E u).le w
    (fun z hz => (mem_innerSet Z.profile Z.reg).mp (mem z hz))
    (by rw [len]; exact target_cost E l)
  rw [product_val p] at e
  have f := Z.inside (pad Z.profile e.1.1 (by decide) le_rfl)
  rwa [Global.power] at f

open Classical in
omit [DecidableEq G] in
theorem Rich.central {h : (Global.total G).Covered K A}
    [Fintype (Window (Global.total G) A)] (Z : Rich h E)
    (cube : (X : Set G) ⊆ (Global.total G).power A 3)
    (cov : (Global.total G).pair A A ⊆ (Global.total G).pair X A)
    (card : X.card ≤ k) (lim : k ≤ 2 ^ u) :
    AdjointData (innerSet Z.profile Z.reg (target E u)) k := by
  obtain ⟨hn, r, bd, cls, rk⟩ := Z.adjoint cube cov card lim
  obtain ⟨_, fin, sub, d, a⟩ := ball_data Z.profile Z.reg (target_pos E u).le
    ((target_small _ _).trans (by norm_num))
  exact ⟨_, hn, r, fin, sub, bd, ⟨a.unit, a.gen, a.stable, cls⟩, rk⟩

open Classical in
theorem central_set (h : (Global.total G).Covered K A) (lo : 2 ^ 32 ≤ u) (lim : param K ≤ 2 ^ u)
    (cube : (X : Set G) ⊆ (Global.total G).power A 3)
    (cov : (Global.total G).pair A A ⊆ (Global.total G).pair X A)
    (card : X.card ≤ param K) :
    ∃ T : Finset G, Gap.Alphabet T ∧ Stable T T ∧ AdjointData T (param K) ∧
      (∀ i ≤ 7 * u + 1, T ^ i ⊆ A ^ 4) ∧
      A.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) * T.card ∧
      (∃ X ⊆ A, X.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) ∧ A ⊆ X * T) ∧
      (A.image (QuotientGroup.mk (s := Layers.span T))).card ≤
        2 ^ (u ^ quasipolyLogStepLossExponent) := by
  let : Fintype (Window (Global.total G) A) := (finite_window h).fintype
  have C := scales lo
  obtain ⟨Z⟩ := C.rich h lim
  let a := target (u ^ 3502 + (u ^ 7006) ^ 1650) u
  let R := Z.reg
  have H := Z.profile
  let T := innerSet H R a
  have ap : 0 < a := target_pos _ _
  have small : a ≤ 1 / 1000 := target_small _ _
  have le : a ≤ 1 / 100 := by linarith
  have sub : R.inner (a / 10) ⊆ T := fun _ hx =>
    (mem_innerSet H R).mpr (R.mono (by linarith : a / 10 ≤ a) hx)
  let e := u ^ 3502 + (u ^ 7006) ^ 1650
  have q : (1 / 1000 : ℝ) / 2 ^ totalCuts e u ≤ a / 4 :=
    (side_quarter e u).trans (div_le_div_of_nonneg_right
      ((div_le_self (side_pos _ _).le (Local.Chart.growth_one _)).trans (side_fit _ _))
        (by norm_num))
  have et := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (quasi_cost C.first).1
  have b := class_cost lo et
  have sz := Z.volume (q.trans (by linarith : a / 4 ≤ a)) sub
  have cap := sz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b))
  have strong : ∀ i ≤ 7 * u + 1, T ^ i ⊆ A ^ 4 := fun _ hi => Z.target_room hi
  have t := alpha H R ap.le
  obtain ⟨Y, ys, yc, cover⟩ := Z.cover_at ap (by linarith) q sub
  refine ⟨T, t, ball_stable H R ap.le le, Z.central cube cov card lim, strong,?_,
    ⟨Y, ys, yc.trans (Nat.pow_le_pow_right (by decide) b), fun _ hx => mem_mul.mpr (cover hx)⟩,?_⟩
  · exact (window_lower (W := A) (fun _ hx => pad h (letter hx h) (by decide)
      (by decide))).trans cap
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ⟨_, t.unit⟩)
  apply (cosets_mul (Layers.span T) (P := T) Subgroup.subset_closure).trans
  apply (window_lower _).trans cap
  rw [Global.power]
  have sp : T ⊆ A ^ 4 := by simpa only [pow_one] using strong 1 (by omega)
  have st : A * T ⊆ A ^ 5 := by rw [pow_succ' A 4]; exact mul_subset_mul (Subset.refl _) sp
  exact st.trans (pow_subset_pow_right h.1.1 (by decide))

end BGT.Root
