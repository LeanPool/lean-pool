/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Reach
public import LeanPool.OrdinaryChowla.Paths.Comparison

/-! # Growing four layers and controlling the paths that leave them

A four-step walk has two legs of length two, one from each endpoint.
Discarded mass is estimated separately for the two legs.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w d β σ : ℝ} {T T' : α → α → ℝ}
  {s t V W U : Finset α}

theorem leg_mass (h : Bounds w T) (s : Finset α) :
    edges w (two w T) univ s =
      avg w univ (fun z => deg w T z univ * deg w T z s) := by
  unfold edges
  simp_rw [deg_two h]
  exact step_sum h (fun z => deg w T z s)

theorem quad_loss_legs (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    (s t : Finset α) :
    quad w T s t - quad w T' s t ≤
      (edges w (two w T) univ s - edges w (two w T') univ s) +
      (edges w (two w T) univ t - edges w (two w T') univ t) := by
  unfold quad edges
  rw [← avg_sub, ← avg_sub, ← avg_sub, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd (u : Finset α) : deg w (two w T') x u ≤ deg w (two w T) x u :=
    avg_le h.hw fun y _ => two_le h h' hle x y
  linarith [mul_nonneg (sub_nonneg.mpr (hd s)) (sub_nonneg.mpr (h.two.deg_le x t)),
    mul_nonneg (sub_nonneg.mpr (hd t)) (sub_nonneg.mpr (h'.two.deg_le x s))]

variable [DecidableEq α]

/-- Induced subgraph, viewed as a kernel on the fixed ambient space. -/
def cut (T : α → α → ℝ) (V : Finset α) (x y : α) : ℝ :=
  if x ∈ V ∧ y ∈ V then T x y else 0

theorem cut_le (h : Bounds w T) (V : Finset α) (x y : α) : cut T V x y ≤ T x y := by
  unfold cut
  split
  · exact le_rfl
  · exact h.nonneg _ _

theorem cut_mono (h : Bounds w T) (hle : ∀ x y, T x y ≤ T' x y)
    (hV : V ⊆ W) (x y : α) : cut T V x y ≤ cut T' W x y := by
  unfold cut
  split
  · rename_i hxy
    rw [ite_eq_left ⟨hV hxy.1, hV hxy.2⟩]
    exact hle _ _
  · split
    · exact (h.nonneg _ _).trans (hle _ _)
    · exact le_rfl

theorem Bounds.cut (h : Bounds w T) (V : Finset α) : Bounds w (cut T V) where
  hw := h.hw
  nonneg x y := by
    unfold Chowla.Paths.cut
    split
    · exact h.nonneg _ _
    · exact le_rfl
  symm x y := by simp only [Chowla.Paths.cut, h.symm x y, and_comm]
  row x := (avg_le h.hw fun y _ => cut_le h V x y).trans (h.row x)

omit [Fintype α] in
theorem deg_cut {x : α} (hx : x ∈ V) (hs : s ⊆ V) :
    deg w (cut T V) x s = deg w T x s :=
  avg_congr fun _ hy => ite_eq_left ⟨hx, hs hy⟩

theorem deg_cut_univ {x : α} (hx : x ∈ V) :
    deg w (cut T V) x univ = deg w T x V := by
  unfold deg cut
  simp [hx, avg]

theorem edges_cut_univ (w : ℝ) (T : α → α → ℝ) (V : Finset α) :
    edges w (cut T V) univ univ = edges w T V V := by
  unfold edges
  rw [← avg_ind_mul w V]
  apply avg_congr
  intro x _
  by_cases hx : x ∈ V
  · simp [deg_cut_univ hx, ind, hx]
  · simp [deg, cut, avg, ind, hx]

/-- One layer of vertices with substantial weighted degree into its predecessor. -/
def grow (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) : Finset α :=
  V ∪ univ.filter fun x => d ≤ deg w T x V

theorem subset_grow (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) :
    V ⊆ grow w T d V := subset_union_left

theorem outside_grow {x : α} (hx : x ∉ grow w T d V) : deg w T x V < d :=
  lt_of_not_ge fun hn => hx (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hn⟩)))

theorem new_grow {x : α} (hx : x ∈ grow w T d V \ V) : d ≤ deg w T x V := by
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hx
  exact (mem_filter.mp ((mem_union.mp h₁).resolve_left h₂)).2

/-- Vertices obtained after a prescribed number of growth steps starting from `V`. -/
def layer (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) : ℕ → Finset α
  | 0 => V
  | n + 1 => grow w T d (layer w T d V n)

theorem layer_mono (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) :
    Monotone (layer w T d V) :=
  monotone_nat_of_le_succ fun _ => subset_grow _ _ _ _

theorem layer_init (w : ℝ) (T : α → α → ℝ) (d : ℝ) (V : Finset α) (i : ℕ) :
    V ⊆ layer w T d V i :=
  layer_mono w T d V (Nat.zero_le i)

theorem layer_new {x : α} {i : ℕ}
    (hx : x ∈ layer w T d V (i + 1) \ layer w T d V i) :
    d ≤ deg w T x (layer w T d V i) := new_grow hx

/-- With two retained layers, the whole loss for one leg is at most 4d. -/
theorem layer_leg_loss (h : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 ≤ d) (hs : s ⊆ V) (hW : grow w T d (grow w T d V) ⊆ W) :
    edges w (two w T) univ s - edges w (two w (cut T W)) univ s ≤ 4 * d := by
  let A := grow w T d V
  have hA : A ⊆ W := (subset_grow _ _ _ A).trans hW
  have hs' : s ⊆ W := (hs.trans (subset_grow w T d V)).trans hA
  have hf (x : α) :
      deg w T x univ * deg w T x s - deg w (cut T W) x univ * deg w (cut T W) x s ≤
        d + ind A x * deg w T x (univ \ W) := by
    by_cases hx : x ∈ A
    · rw [deg_cut_univ (hA hx), deg_cut (hA hx) hs', ← sub_mul]
      have hh : deg w T x univ - deg w T x W = deg w T x (univ \ W) :=
        sub_eq_of_eq_add (avg_sdiff (subset_univ W) w (T x)).symm
      rw [hh, ind, ite_eq_left hx, one_mul]
      exact (mul_le_of_le_one_right (h.deg_nn _ _) (h.deg_le _ _)).trans
        (le_add_of_nonneg_left hd)
    · rw [ind, ite_eq_right hx, zero_mul, add_zero]
      refine (sub_le_self _ (mul_nonneg ((h.cut W).deg_nn _ _) ((h.cut W).deg_nn _ _))).trans ?_
      exact (mul_le_of_le_one_left (h.deg_nn _ _) (h.row x)).trans
        ((h.deg_mono x hs).trans (outside_grow hx).le)
  rw [leg_mass h, leg_mass (h.cut W), ← avg_sub]
  refine le_trans (avg_le h.hw (g := fun x => d + ind A x * deg w T x (univ \ W))
    (fun x _ => hf x)) ?_
  rw [avg_add, avg_const, avg_ind_mul]
  change _ + edges w T A (univ \ W) ≤ _
  rw [edges_swap h.symm]
  have hb : edges w T (univ \ W) A ≤ mass w (univ \ W) * d := by
    rw [← avg_const]
    exact avg_le h.hw fun x hx => (outside_grow
      (fun hg => (mem_sdiff.mp hx).2 (hW hg) : x ∉ grow w T d A)).le
  have hm' := (mass_mono h.hw (subset_univ (univ \ W))).trans hm
  linarith [mul_le_mul_of_nonneg_right hm hd, mul_le_mul_of_nonneg_right hm' hd]

theorem PathBound.layers (hp : PathBound w T U σ β) (h : Bounds w T)
    (hm : mass w (univ : Finset α) ≤ 2) (hd : 0 ≤ d) (hsmall : 32 * d ≤ β)
    (hu : U ⊆ V) :
    PathBound w (cut T (layer w T d V 4)) U σ (3 * β / 4) := by
  let L := layer w T d V 4
  have hL : grow w T d (grow w T d V) ⊆ L :=
    layer_mono w T d V (show 2 ≤ 4 by decide)
  intro s hs t ht hs' ht'
  have hq := quad_loss_legs h (h.cut L) (cut_le h L) s t
  change 3 * β / 4 ≤ quad w (cut T L) s t
  linarith [layer_leg_loss h hm hd (hs.trans hu) hL,
    layer_leg_loss h hm hd (ht.trans hu) hL, hp s hs t ht hs' ht']

end Chowla.Paths
