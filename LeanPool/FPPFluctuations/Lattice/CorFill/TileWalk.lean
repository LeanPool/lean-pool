/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-! Mapping paths to a grid of chart tiles, removing loops, and counting the resulting paths. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- Tile coordinates obtained by integer division in the sheared chart. -/
def corFillTile (k : ℤ) (ℓ : ℕ) (x : Vertex 1) : ℤ × ℤ :=
  (corColumn k x / ℓ, x.2 0 / ℓ)

/-- Base lattice vertex of tile `t` in the sheared chart. -/
def corFillTileBase (k : ℤ) (ℓ : ℕ) (t : ℤ × ℤ) : Vertex 1 :=
  corVtx k ((ℓ : ℤ) * t.1) ((ℓ : ℤ) * t.2)

/-- Graph connecting distinct tiles at max-norm distance at most one. -/
def corFillTileGraph : SimpleGraph (ℤ × ℤ) where
  Adj u v := u ≠ v ∧ |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem corFill_ediv_lip {a b d : ℤ} (hd : 0 < d) (h : |b - a| ≤ 1) :
    |b / d - a / d| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have ha := Int.mul_ediv_add_emod a d
  have hb := Int.mul_ediv_add_emod b d
  have hra := Int.emod_nonneg a hd.ne'
  have hrb := Int.emod_nonneg b hd.ne'
  have hd' : 1 ≤ d := by omega
  have hra' := Int.emod_lt_of_pos a hd
  have hrb' := Int.emod_lt_of_pos b hd
  apply abs_le.mpr
  constructor
  · by_contra! hbad
    have h' : (b / d - a / d) * d ≤ -2 * d :=
      mul_le_mul_of_nonneg_right (by omega) hd.le
    nlinarith only [ha, hb, hrb', hra, h₁, h', hd']
  · by_contra! hbad
    have h' : 2 * d ≤ (b / d - a / d) * d :=
      mul_le_mul_of_nonneg_right (by omega) hd.le
    nlinarith only [ha, hb, hra', hrb, h₂, h', hd']

theorem corFill_tile_walk {k : ℤ} (hk : |k| ≤ 1) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) :
    ∃ η : corFillTileGraph.Walk (corFillTile k ℓ x) (corFillTile k ℓ y),
      η.support ⊆ γ.support.map (corFillTile k ℓ) := by
  induction γ with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x z y hadj γ ih =>
    obtain ⟨η, hη⟩ := ih
    by_cases h : corFillTile k ℓ x = corFillTile k ℓ z
    · refine ⟨η.copy h.symm rfl, ?_⟩
      rw [Walk.support_copy, Walk.support_cons, List.map_cons]
      intro v hv
      exact List.mem_cons_of_mem _ (hη hv)
    · have hrad := corRadius_eq_one_of_adj hk hadj
      have hf : |corColumn k z - corColumn k x| ≤ 1 := by
        have hle := le_max_left (corColumn k (z - x)).natAbs ((z - x).2 0).natAbs
        rw [← corRadius, hrad, corColumn_sub] at hle
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      have hj : |z.2 0 - x.2 0| ≤ 1 := by
        have hle := le_max_right (corColumn k (z - x)).natAbs ((z - x).2 0).natAbs
        rw [← corRadius, hrad, Prod.snd_sub, Pi.sub_apply] at hle
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
      have ha : corFillTileGraph.Adj (corFillTile k ℓ x) (corFillTile k ℓ z) :=
        ⟨h, corFill_ediv_lip hℓ' hf, corFill_ediv_lip hℓ' hj⟩
      exact ⟨η.cons ha, fun _ hw => (List.mem_cons.mp hw).elim
        (fun he => List.mem_cons.mpr (Or.inl he)) (fun he => List.mem_cons_of_mem _ (hη he))⟩

private theorem corFill_tile_delta_le_length {u v : ℤ × ℤ} (γ : corFillTileGraph.Walk u v) :
    |v.1 - u.1| ≤ γ.length ∧ |v.2 - u.2| ≤ γ.length := by
  induction γ with
  | nil => simp
  | @cons u w v h p ih =>
    have h₁ := abs_add_le (v.1 - w.1) (w.1 - u.1)
    have h₂ := abs_add_le (v.2 - w.2) (w.2 - u.2)
    rw [sub_add_sub_cancel] at h₁ h₂
    exact ⟨h₁.trans (add_le_add ih.1 h.2.1), h₂.trans (add_le_add ih.2 h.2.2)⟩

theorem corFill_abs_sub_le_of_ediv {a b d q : ℤ} (hd : 0 < d) (h : |b / d - a / d| ≤ q) :
    |b - a| ≤ d * (q + 1) := by
  have hr₁ := Int.mul_ediv_add_emod a d
  have hr₂ := Int.mul_ediv_add_emod b d
  have h₁ := Int.emod_nonneg a hd.ne'
  have h₂ := Int.emod_nonneg b hd.ne'
  have h₃ := Int.emod_lt_of_pos a hd
  have h₄ := Int.emod_lt_of_pos b hd
  obtain ⟨h₅, h₆⟩ := abs_le.mp h
  have h₇ := mul_le_mul_of_nonneg_right h₅ hd.le
  have h₈ := mul_le_mul_of_nonneg_right h₆ hd.le
  exact abs_le.mpr ⟨by nlinarith only [hr₁, hr₂, h₂, h₃, h₇],
    by nlinarith only [hr₁, hr₂, h₁, h₄, h₈]⟩

theorem corFill_ediv_sub_le_of_abs {a b d q : ℤ} (hd : 0 < d) (h : |b - a| ≤ d * q) :
    |b / d - a / d| ≤ q + 1 := by
  have hr₁ := Int.mul_ediv_add_emod a d
  have hr₂ := Int.mul_ediv_add_emod b d
  have h₁ := Int.emod_nonneg a hd.ne'
  have h₂ := Int.emod_nonneg b hd.ne'
  have h₃ := Int.emod_lt_of_pos a hd
  have h₄ := Int.emod_lt_of_pos b hd
  obtain ⟨h₅, h₆⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · by_contra! hf
    have hf' := mul_le_mul_of_nonneg_right (show b / d - a / d ≤ -q - 2 by omega) hd.le
    nlinarith only [hr₁, hr₂, h₂, h₄, h₁, h₅, hf', hd]
  · by_contra! hf
    have hf' := mul_le_mul_of_nonneg_right (show q + 2 ≤ b / d - a / d by omega) hd.le
    nlinarith only [hr₁, hr₂, h₁, h₃, h₂, h₆, hf', hd]

theorem corFill_tile_path_prefix {k : ℤ} (hk : |k| ≤ 1) {ℓ R : ℕ} (hℓ : 0 < ℓ)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (hdiam : R ≤ 2 * corRadius k (y - x)) :
    ∃ (t : ℤ × ℤ) (η : corFillTileGraph.Walk (corFillTile k ℓ x) t),
      η.IsPath ∧ η.length = R / (4 * ℓ) ∧ η.support ⊆ γ.support.map (corFillTile k ℓ) := by
  classical
  obtain ⟨ζ, hζ⟩ := corFill_tile_walk hk hℓ γ
  let η := ζ.bypass
  let q := R / (4 * ℓ)
  obtain ⟨h₁, h₂⟩ := corFill_tile_delta_le_length η
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have h₁' := corFill_abs_sub_le_of_ediv hℓ' h₁
  have h₂' := corFill_abs_sub_le_of_ediv hℓ' h₂
  have hrad : corRadius k (y - x) ≤ ℓ * (η.length + 1) := by
    unfold corRadius
    rw [corColumn_sub, Prod.snd_sub, Pi.sub_apply]
    apply max_le
    · change |corColumn k y - corColumn k x| ≤ _ at h₁'
      rw [← Int.natCast_natAbs] at h₁'
      exact_mod_cast h₁'
    · change |y.2 0 - x.2 0| ≤ _ at h₂'
      rw [← Int.natCast_natAbs] at h₂'
      exact_mod_cast h₂'
  have hR' : R ≤ 2 * (ℓ * (η.length + 1)) := hdiam.trans (Nat.mul_le_mul_left 2 hrad)
  have hq : q ≤ η.length := by
    by_contra! hbad
    have h₃ := Nat.mul_le_mul_left (4 * ℓ) (show η.length + 1 ≤ q by omega)
    have h₄ := Nat.mul_div_le R (4 * ℓ)
    have h₅ : 0 < ℓ * (η.length + 1) := by positivity
    dsimp only [q] at h₃
    nlinarith only [hR', h₃, h₄, h₅]
  refine ⟨η.getVert q, η.take q, ?_, ?_, ?_⟩
  · exact Walk.isPath_of_isSubwalk (η.isSubwalk_take q) ζ.bypass_isPath
  · simpa only [min_eq_left hq] using (show (η.take q).length = min q η.length by simp)
  · rw [Walk.support_take]
    intro t ht
    exact hζ (ζ.support_bypass_subset_support (List.mem_of_mem_take ht))

/-- There are at most nine possibilities for each tile step, including the zero displacement
in the coding alphabet. -/
theorem corFill_tile_walk_count (u : ℤ × ℤ) (n : ℕ) :
    ∃ inst : Fintype {p : Σ v, corFillTileGraph.Walk u v // p.2.length = n},
      @Fintype.card _ inst ≤ 9 ^ n := by
  classical
  let Step := (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 : Finset (ℤ × ℤ))
  let W := {p : Σ v, corFillTileGraph.Walk u v // p.2.length = n}
  let code (p : W) (i : Fin n) : Step := by
    have hi : (i : ℕ) < p.val.2.length := by rw [p.property]; exact i.isLt
    obtain ⟨_, h₁, h₂⟩ := p.val.2.adj_getVert_succ hi
    refine ⟨p.val.2.getVert (i + 1) - p.val.2.getVert i, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    exacts [Finset.mem_Icc.mpr (abs_le.mp h₁), Finset.mem_Icc.mpr (abs_le.mp h₂)]
  have hinj : Function.Injective code := by
    intro p q hpq
    have hverts (i : ℕ) (hi : i ≤ n) : p.val.2.getVert i = q.val.2.getVert i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := congrArg Subtype.val (congrFun hpq ⟨i, by omega⟩)
        change p.val.2.getVert (i + 1) - p.val.2.getVert i =
          q.val.2.getVert (i + 1) - q.val.2.getVert i at h
        rwa [ih (by omega), sub_left_inj] at h
    obtain ⟨⟨v, γ⟩, hγ⟩ := p
    obtain ⟨⟨w, η⟩, hη⟩ := q
    have hvw : v = w := by
      have he := hverts n le_rfl
      change γ.getVert n = η.getVert n at he
      exact (γ.getVert_of_length_le hγ.le).symm.trans (he.trans (η.getVert_of_length_le hη.le))
    subst w
    have heq : γ = η := Walk.ext_getVert_le_length (hγ.trans hη.symm) fun i hi =>
      hverts i (hi.trans hγ.le)
    exact Subtype.ext (congrArg (Sigma.mk v) heq)
  let inst : Fintype W := Fintype.ofInjective code hinj
  refine ⟨inst, (@Fintype.card_le_of_injective W _ inst _ code hinj).trans ?_⟩
  have hStep : Fintype.card Step = 9 := by
    simp [Step, Finset.card_product, Int.card_Icc]
  simp [hStep]

end FPPLattice
