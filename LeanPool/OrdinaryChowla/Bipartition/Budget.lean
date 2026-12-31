/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bipartition.Raw
public import LeanPool.OrdinaryChowla.Forbidden.Forms
public import LeanPool.OrdinaryChowla.MarkedGraph.Graph
public import LeanPool.OrdinaryChowla.Terminal.Rate

/-! # Uniform costs of the directed cut and the common automorphism -/

@[expose] public section
noncomputable section

/-! ## Counting rational automorphisms and common denominators -/

section

open Finset Module OAI.Erdos3 Chowla.Subdirect

namespace Chowla.Bipartition
open Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

/-- Lie automorphisms whose matrix and inverse matrix have bounded logarithmic height. -/
def maps (e : Basis (Fin m) ℚ L) (p : ℝ) : Set (L ≃ₗ⁅ℚ⁆ L) :=
  {φ | (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)}

theorem count_maps (e : Basis (Fin m) ℚ L) (p : ℝ) :
    (maps e p).Finite ∧ (maps e p).ncard ≤ formBound (m * m) ⌊Real.exp p⌋₊ := by
  let T : Set (Fin m × Fin m → ℚ) := {c | ∀ x, rationalLogHeight (c x) ≤ p}
  obtain ⟨ht, hc⟩ := finite_card_bounded_height_arrays T ⌊Real.exp p⌋₊
    (fun _ h x => (Subdirect.height_floor_exp _ _).mpr (h x))
  let f (φ : L ≃ₗ⁅ℚ⁆ L) := fun x : Fin m × Fin m => e.repr (φ (e x.1)) x.2
  have hf : Function.Injective f := by
    intro φ ψ he
    have hl : φ.toLinearEquiv.toLinearMap = ψ.toLinearEquiv.toLinearMap := by
      apply e.ext
      intro i
      apply e.repr.injective
      ext j
      exact congrFun he (i, j)
    ext x
    exact DFunLike.congr_fun hl x
  have hm : Set.MapsTo f (maps e p) T := fun _ h x => h.1 x.1 x.2
  refine ⟨Set.Finite.of_injOn hm hf.injOn ht, ?_⟩
  exact (Set.ncard_le_ncard_of_injOn f hm hf.injOn ht).trans
    (by simpa only [formBound, Fintype.card_prod, Fintype.card_fin] using hc)

/-- The palette also controls the inverse, which is needed when
returning a horizontal obstruction to the original vertex. -/
def palette (e : Basis (Fin m) ℚ L) (p : ℝ) : Finset ((L ≃ₗ⁅ℚ⁆ L) × ℕ) :=
  (count_maps e p).1.toFinset ×ˢ Ioc 0 ⌊Real.exp p⌋₊

theorem mem_palette {e : Basis (Fin m) ℚ L} {p : ℝ} {φ : L ≃ₗ⁅ℚ⁆ L} {b : ℕ} :
    (φ, b) ∈ palette e p ↔
      ((∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)) ∧
        0 < b ∧ (b : ℝ) ≤ Real.exp p := by
  rw [palette, mem_product, Set.Finite.mem_toFinset, mem_Ioc,
    Nat.le_floor_iff (Real.exp_pos _).le]
  rfl

/-- The factor 2 pays for the subsequent directed cut and its mirror. -/
theorem palette_cost (e : Basis (Fin m) ℚ L) {p T : ℝ}
    (hT : 6 ≤ T) (hp : Real.exp p ≤ T) :
    2 * ((palette e p).card : ℝ) ≤ T ^ (3 * (m * m) + 2) := by
  have hu : 2 * (palette e p).card ≤ labelBound (m * m) ⌊Real.exp p⌋₊ := by
    rw [palette, card_product, ← Set.ncard_eq_toFinset_card _ (count_maps e p).1,
      Nat.card_Ioc, Nat.sub_zero, labelBound]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (count_maps e p).2)
  have h₁ := labelBound_le (m := m * m) hT
    ((Nat.floor_le (Real.exp_pos _).le).trans hp)
  exact le_trans (by exact_mod_cast hu) h₁

theorem palette_exp (e : Basis (Fin m) ℚ L) {p : ℝ}
    (hp : 0 ≤ p) :
    2 * ((palette e p).card : ℝ) ≤ Real.exp (((3 * (m * m) + 2 : ℕ) : ℝ) * (p + 5)) := by
  have hm : 6 ≤ Real.exp (p + 5) := by linarith [Real.add_one_le_exp (p + 5)]
  rw [Real.exp_natCast_mul]
  exact palette_cost e hm (Real.exp_le_exp.mpr (by linarith))

end Chowla.Bipartition

end

/-! ## Retaining the graph bounds under a common rational identification -/

section

open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

variable {α γ ι : Type*} [Fintype α] {E F : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ T : ℝ}

theorem retain (g : Graph E z f U X h Q δ) (he : 0 ≤ δ) (ht : 1 ≤ T)
    (hs : F ≤ E) (hbal : Balanced F)
    (hm : countEdges E univ univ ≤ T * countEdges F univ univ) :
    Graph F z f U X h Q (δ / T) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨g.positions.sub hs, hbal, ?_, fun i l _ _ e => g.off (hs i l e), ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ T]
    exact g.dense.trans hm
  intro i l p q e
  have hq := g.positions.qpos
  exact (mul_le_mul_of_nonneg_right (div_le_self he ht)
    (show 0 ≤ MarkedGraph.width h Q by
      unfold MarkedGraph.width; positivity)).trans (g.large (hs i l e))

variable [Fintype ι] {B : Bracket ι} {C : Finset γ} {b : γ → ℕ}
    {H K K' : ℝ} {d : ℕ} {v : γ → Bool → α → ℕ → ι → ℝ}
    {w : γ → Bool → α → ℕ → ℝ}

/-- The graph keeps the original physical overlaps and a symmetric
family of two-step comparisons in the transformed coordinates. -/
theorem selectGraph (g : Graph E z f U X h Q δ) (he : 0 < δ) (hU : 0 < U.card)
    (ht : 1 ≤ T) (ht' : 2 * (C.card : ℝ) ≤ T)
    (hh : 0 < H) (hK : 0 ≤ K) (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (hedge : ∀ ⦃i l p q⦄, (p, q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (w a) (fun i => position h (z i)) Q H K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (δ / T) ∧
      Raw B d (b a) D (fun i => position h (z i))
        (fun i => v a (σ i) i) (fun i => w a (σ i) i) Q H K' := by
  have hy := g.positions.ypos
  have hc : 0 < countEdges E univ univ := lt_of_lt_of_le (by positivity) g.dense
  obtain ⟨a, ha, σ, D, hs, hb, hc, hr⟩ := selectRaw g.positions g.balanced
    (fun _ _ _ _ e => (g.off e).1) hc hh hK h₁ h₂ hedge
  have hd : 0 ≤ countEdges D univ univ := by unfold countEdges; positivity
  exact ⟨a, ha, σ, D, hs, retain g he.le ht hs hb
    (hc.trans (mul_le_mul_of_nonneg_right ht' hd)), hr⟩

end Chowla.Bipartition

end

open Finset Module Filter

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph Terminal Ladder

/-- One increase of the exponent pays both for the palette and for
the interpolation on the reversed edges. -/
structure Room (x : ℝ) (m d k : ℕ) : Prop where
  lower : 6 ≤ rate x k
  large : 1 ≤ Real.log (R x)
  width : ((3 * (m * m) + 3 : ℕ) : ℝ) ≤ Real.log (R x)
  inverse : reverseCost d 1 ≤ rate x k

variable {x p : ℝ} {m d k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem eventually_room (m d : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, Room x m d k := by
  filter_upwards [(rate_atTop k hk).eventually_ge_atTop 6,
    tendsto_log_R.eventually_ge_atTop 1,
    tendsto_log_R.eventually_ge_atTop ((3 * (m * m) + 3 : ℕ) : ℝ),
    (rate_atTop k hk).eventually_ge_atTop (reverseCost d 1)] with x h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

theorem Room.period (h : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (rate x k)) :
    2 * ((palette e p).card : ℝ) * rate x k ≤ rate x (k + 1) := by
  have hc := palette_cost e h.lower
    ((Real.exp_le_exp.mpr hp).trans_eq (Real.exp_log (rate_pos ..)))
  refine (mul_le_mul_of_nonneg_right hc (rate_pos ..).le).trans ?_
  rw [← pow_succ]
  exact rate_nat_pow h.width (by linarith [h.large]) k

theorem Room.reverse (h : Room x m d k) :
    reverseCost d (rate x k) ≤ rate x (k + 1) := by
  have hu := mul_le_mul_of_nonneg_right h.inverse (rate_pos x k).le
  have hq : (2 : ℝ) ≤ Real.log (R x) := by
    have hw := h.width
    push_cast at hw
    linarith [sq_nonneg (m : ℝ)]
  exact le_trans (b := rate x k ^ 2) (by unfold reverseCost at *; linarith)
    (rate_nat_pow (by simpa using hq) (by linarith) k)

variable {α ι : Type*} [Fintype α] [Fintype ι] {E : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q H : ℝ} {B : Bracket ι}
    {v : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ι → ℝ}
    {w : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ℝ}

theorem Room.select (u : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (rate x k))
    (hg : Graph E z f U X h Q (1 / rate x k)) (hU : 0 < U.card) (hh : 0 < H)
    (hedge : ∀ ⦃i l r s⦄, (r, s) ∈ E i l → ∃ φ b, (φ, b) ∈ palette e p ∧
      DirectedEdge B d b (v φ) (w φ) (fun i => position h (z i)) Q H (rate x k) i l r s) :
    ∃ φ b, (φ, b) ∈ palette e p ∧ ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (1 / rate x (k + 1)) ∧
      Raw B d b D (fun i => position h (z i))
        (fun i => v φ (σ i) i) (fun i => w φ (σ i) i) Q H (rate x (k + 1)) := by
  let T := rate x (k + 1) / rate x k
  have ht := rate_mono u.large (Nat.le_succ k)
  have hc : 2 * ((palette e p).card : ℝ) ≤ T :=
    (le_div_iff₀ (rate_pos ..)).mpr (u.period e hp)
  have ht' : 1 ≤ T := (one_le_div (rate_pos ..)).mpr ht
  have he : ∀ ⦃i l r s⦄, (r, s) ∈ E i l → ∃ a ∈ palette e p,
      DirectedEdge B d a.2 (v a.1) (w a.1) (fun i => position h (z i)) Q H (rate x k)
      i l r s := by
    intro i l r s he
    obtain ⟨φ, b, hb, hw⟩ := hedge he
    exact ⟨(φ, b), hb, hw⟩
  obtain ⟨⟨φ, b⟩, ha, σ, D, hs, hd, hr⟩ := selectGraph (b := Prod.snd)
    (v := fun a => v a.1) (w := fun a => w a.1) hg
    (one_div_pos.mpr (rate_pos ..)) hU ht' hc hh (rate_pos ..).le ht u.reverse he
  have heq : 1 / rate x k / T = 1 / rate x (k + 1) := by
    have hk := rate_pos x k
    have hk' := rate_pos x (k + 1)
    unfold T
    field_simp
  rw [heq] at hd
  exact ⟨φ, b, ha, σ, D, hs, hd, hr⟩

end Chowla.Bipartition
