/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Packing
public import LeanPool.PlanarHalvingLines.Chains.Lemma53
public import LeanPool.PlanarHalvingLines.Lemma61.Paths

/-! # Path estimates for Lemma 6.1 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma61

open Finset Process Packing

section Paths

variable {N : ℕ}

open Classical in
/-- The uniform condition on r paths eq5 3 used in the lemma6 1 argument. -/
def pathsEq53 (x y : Fin N → ℝ) (r : Set ℝ → Finset (Fin N) → ℝ) (C : ℝ) : Prop :=
  ∀ (I : Set ℝ), I.OrdConnected → ∀ (sI θ : ℝ), (∀ s ∈ I, sI ≤ s ∧ s ≤ sI + θ) →
    ∀ (U : Finset (Fin N)),
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (ch : κ → List (Fin N)),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k ≤ C * r I U) ∧
      (∀ k, ∀ P ∈ ch k, ∀ Q ∈ ch k, x P ≤ x Q →
        0 ≤ (y Q - sI * x Q) - (y P - sI * x P) ∧
          (y Q - sI * x Q) - (y P - sI * x P) ≤ θ * (x Q - x P)) ∧
      (∀ X Y : Set ℝ, X.OrdConnected → Y.OrdConnected →
        r I (U.filter fun P => x P ∈ X ∧ y P - sI * x P ∈ Y) ≤
          C * ∑ k, if (∃ P ∈ ch k, x P ∈ X ∧ y P - sI * x P ∈ Y) then w k else 0)

open Classical in
theorem R_paths_mono {x y : Fin N → ℝ} {r : Set ℝ → Finset (Fin N) → ℝ} {C C' : ℝ}
    (hr : ∀ I U, 0 ≤ r I U) (hCC : C ≤ C') (h : pathsEq53 x y r C) :
    pathsEq53 x y r C' := by
  intro I hI sI θ hθ U
  obtain ⟨κ, hκ, w, ch, h1, h2, h3, h4⟩ := h I hI sI θ hθ U
  refine ⟨κ, hκ, w, ch, h1, h2.trans (mul_le_mul_of_nonneg_right hCC (hr I U)), h3,
    fun X Y hX hY => (h4 X Y hX hY).trans (mul_le_mul_of_nonneg_right hCC
      (sum_nonneg fun k _ => ?_))⟩
  split_ifs
  · exact h1 k
  · exact le_rfl

open Classical in
theorem flag_R_paths_eq5_3 :
    ∃ C12 : ℝ, 1 ≤ C12 ∧ ∀ {N : ℕ} (F : Flags.FlagSetup N), pathsEq53 F.x F.y F.r C12 := by
  obtain ⟨C, hC, h⟩ := Chains.Chain.chains_eq5_3_pw
  refine ⟨max C 1, le_max_right _ _, fun {N} F =>
    R_paths_mono (fun I U => Chains.Chain.r_nonneg F I U) (le_max_left _ _) ?_⟩
  intro I hI sI θ hθ U
  obtain ⟨κ, hκ, w, ch, h1, h2, -, -, h5, h6⟩ := h N F I hI sI θ hθ U
  exact ⟨κ, hκ, w, ch, h1, h2, h5, h6⟩

end Paths

open Classical in
theorem near_core {A wc ρ X0 Y0 W H xP xP' yq yP yP' : ℝ} {a b b' bj β : ℤ} {j k b0 : ℕ}
    (hA : 1 ≤ A) (hwc : 0 < wc) (hρ : 0 < ρ) (hW : W = 2 * ρ) (hH : H = 2 * (A * wc * ρ))
    (hb0 : 4 * A ≤ 2 ^ b0) (hk : j + 1 + b0 ≤ k)
    (hxP : xP ∈ Set.Ico (X0 + (a : ℝ) * (W / 2 ^ (j + 1))) (X0 + ((a : ℝ) + 1) * (W / 2 ^ (j + 1))))
    (hxP' : xP' ∈ Set.Ico (X0 + (a : ℝ) * (W / 2 ^ (j + 1)))
      (X0 + ((a : ℝ) + 1) * (W / 2 ^ (j + 1))))
    (hyP : yP ∈ Set.Ico (Y0 + (b : ℝ) * (H / 2 ^ (j + 1))) (Y0 + ((b : ℝ) + 1) * (H / 2 ^ (j + 1))))
    (hyP' : yP' ∈ Set.Ico (Y0 + (b' : ℝ) * (H / 2 ^ (j + 1)))
      (Y0 + ((b' : ℝ) + 1) * (H / 2 ^ (j + 1))))
    (hbb : b' ≠ b) (hb : b / 2 = bj) (hb' : b' / 2 = bj)
    (hyq : yq ∈ Set.Ico (Y0 + (β : ℝ) * (H / 2 ^ k)) (Y0 + ((β : ℝ) + 1) * (H / 2 ^ k)))
    (hyPk : yP ∈ Set.Ico (Y0 + (β : ℝ) * (H / 2 ^ k)) (Y0 + ((β : ℝ) + 1) * (H / 2 ^ k)))
    (hch : |yP' - yP| ≤ wc * |xP' - xP|) :
    |yq - (Y0 + ((bj : ℝ) + 1 / 2) * (H / 2 ^ j))| ≤ 2 * (H / 2 ^ j) / A := by
  subst hW hH
  obtain ⟨hx1, hx2⟩ := hxP
  obtain ⟨hx1', hx2'⟩ := hxP'
  obtain ⟨hy1, hy2⟩ := hyP
  obtain ⟨hy1', hy2'⟩ := hyP'
  obtain ⟨hq1, hq2⟩ := hyq
  obtain ⟨hk1, hk2⟩ := hyPk
  have hA0 : 0 < A := by linarith
  have hw1pos : 0 < 2 * ρ / 2 ^ (j + 1) := by positivity
  have hh1pos : 0 < 2 * (A * wc * ρ) / 2 ^ (j + 1) := by positivity
  have hdx : |xP' - xP| ≤ 2 * ρ / 2 ^ (j + 1) := by
    rw [abs_le]; constructor <;> nlinarith
  have hdy : |yP' - yP| ≤ wc * (2 * ρ / 2 ^ (j + 1)) :=
    hch.trans (mul_le_mul_of_nonneg_left hdx hwc.le)
  have hHj : 2 * (A * wc * ρ) / 2 ^ j = 2 * (2 * (A * wc * ρ) / 2 ^ (j + 1)) := by
    rw [pow_succ]; field_simp
  have hw : 0 ≤ wc * (2 * ρ / 2 ^ (j + 1)) := (mul_pos hwc hw1pos).le
  have hmid : |yP - (Y0 + ((bj : ℝ) + 1 / 2) * (2 * (A * wc * ρ) / 2 ^ j))| ≤
      wc * (2 * ρ / 2 ^ (j + 1)) := by
    rw [hHj]
    rw [abs_le] at hdy
    rcases (show (b = 2 * bj ∧ b' = 2 * bj + 1) ∨ (b = 2 * bj + 1 ∧ b' = 2 * bj) by omega) with
      ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have c1 : (b : ℝ) = 2 * bj := by exact_mod_cast e1
      have c2 : (b' : ℝ) = 2 * bj + 1 := by exact_mod_cast e2
      rw [c1] at hy1 hy2
      rw [c2] at hy1' hy2'
      rw [abs_le]; constructor <;> nlinarith
    · have c1 : (b : ℝ) = 2 * bj + 1 := by exact_mod_cast e1
      have c2 : (b' : ℝ) = 2 * bj := by exact_mod_cast e2
      rw [c1] at hy1 hy2
      rw [c2] at hy1' hy2'
      rw [abs_le]; constructor <;> nlinarith
  have hq : |yq - yP| ≤ 2 * (A * wc * ρ) / 2 ^ k := by
    rw [abs_le]; constructor <;> nlinarith
  have hk' : 2 * (A * wc * ρ) / 2 ^ k ≤ 2 * (A * wc * ρ) / 2 ^ (j + 1 + b0) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hu0 : 0 ≤ wc * ρ / 2 ^ j := by positivity
  have e1 : 2 * (A * wc * ρ) / 2 ^ (j + 1 + b0) = A * (wc * ρ / 2 ^ j) / 2 ^ b0 := by
    rw [pow_add, pow_succ]; field_simp
  have e2 : wc * (2 * ρ / 2 ^ (j + 1)) = wc * ρ / 2 ^ j := by
    rw [pow_succ]; field_simp
  have e3 : 2 * (2 * (A * wc * ρ) / 2 ^ j) / A = 4 * (wc * ρ / 2 ^ j) := by
    field_simp; ring
  have e4 : A * (wc * ρ / 2 ^ j) / 2 ^ b0 ≤ wc * ρ / 2 ^ j / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hb0 hu0]
  rw [e3]
  calc |yq - (Y0 + ((bj : ℝ) + 1 / 2) * (2 * (A * wc * ρ) / 2 ^ j))|
      ≤ |yq - yP| + |yP - (Y0 + ((bj : ℝ) + 1 / 2) * (2 * (A * wc * ρ) / 2 ^ j))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * (A * wc * ρ) / 2 ^ k + wc * (2 * ρ / 2 ^ (j + 1)) := add_le_add hq hmid
    _ ≤ 4 * (wc * ρ / 2 ^ j) := by linarith

section Flags

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
/-- The numerical near mid used in the lemma6 1 estimate. -/
def nearMid (π : Proc N Φ C) (l : ℕ) (g : Φ) (j : ℕ) : Prop :=
  |π.sy (π.cOf l g) (π.P g) - (π.rootY l (π.hist l g) (π.cOf l g) (π.vOf l g) +
      (((π.cellAt l (π.hist l g) (π.cOf l g) (π.vOf l g) j (π.P g)).2 : ℝ) + 1 / 2) *
        (π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j))| ≤
    2 * (π.rootH (π.hist l g) (π.cOf l g) / 2 ^ j) / π.A

open Classical in
/-- The sum defining the bflag in the lemma6 1 calculation. -/
def Bflag (π : Proc N Φ C) (hH : π.Hyp) (nd l : ℕ) (g : Φ) : ℝ :=
  ∑ j ∈ range nd,
    if (2 : ℝ) ^ (-π.Dsc l g) ≤ (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) ∧
        nearMid π l g j then
      min (-Real.logb 2 ((Proc.treeOf hH l g).mass (j + 1) (Proc.ptOf hH l g) /
        (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g))) (π.Cc * π.Dsc l g)
    else 0

open Classical in
/--
The ebdry given by `Ex π (fun g => ∑ l ∈ range n, if π.selected l g then Bflag π hH nd l g
else 0)`.
-/
def Ebdry (π : Proc N Φ C) (hH : π.Hyp) (nd n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, if π.selected l g then Bflag π hH nd l g else 0)

open Classical in
/-- The numerical ysel used in the lemma6 1 estimate. -/
def Ysel (π : Proc N Φ C) (hH : π.Hyp) (C12 : ℝ) (nd l : ℕ) (g : Φ) : ℝ :=
  (if Proc.Regular hH l g then
      -Real.logb 2 (Proc.leafMass hH l g) - ∑ j ∈ range (Proc.leafDepth hH l g), Proc.uInfo hH l g j
        - Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 * l + 2 + 1) g)
    else 0) - (Bflag π hH nd l g + (2 + 2 * Real.logb 2 C12))

open Classical in
omit [DecidableEq C] in
theorem cellAt_le (π : Proc N Φ C) {l : ℕ} {h : C × List (SegRec N)} {c : C} {v : ℤ} {j k : ℕ}
    (hjk : j ≤ k) {p p' : Fin N} (e : π.cellAt l h c v k p = π.cellAt l h c v k p') :
    π.cellAt l h c v j p = π.cellAt l h c v j p' := by
  unfold Proc.cellAt at e ⊢
  exact dyadicCell_le _ _ _ _ _ hjk _ _ e

open Classical in
theorem rr_succ_of_not_regular (π : Proc N Φ C) (hH : π.Hyp) (l : ℕ) (g : Φ)
    (hr : ¬ Proc.Regular hH l g) : π.rr (3 * l + 2 + 1) g = π.rr (3 * l + 2) g := by
  have hU : (π.recOf l g).U = π.stripOf l g := by
    by_cases hs : π.selected l g
    · rw [Proc.recOf_sel hH l g hs]
      unfold Proc.selRec
      rw [ite_eq_right (show ¬ π.Reg (π.RecF l) l (π.hist l g) (π.cOf l g) (π.vOf l g) (π.P g)
        (Proc.good_of_flag hH l g) from fun h => hr ⟨hs, h⟩)]
      rfl
    · rw [π.recOf_unsel l g hs]
      rfl
  rw [show 3 * l + 2 + 1 = 3 * (l + 1) by ring, π.rr_three, π.rr_three2, π.hist_succ]
  dsimp only
  rw [Usp_concat, hU]

open Classical in
theorem logb_rr_of_not_regular (π : Proc N Φ C) (hH : π.Hyp) (l : ℕ) (g : Φ)
    (hr : ¬ Proc.Regular hH l g) :
    Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 * l + 2 + 1) g) = 0 := by
  rw [rr_succ_of_not_regular π hH l g hr]
  rcases eq_or_ne (π.rr (3 * l + 2) g) 0 with h0 | h0
  · rw [h0, div_zero, Real.logb_zero]
  · rw [div_self h0, Real.logb_one]

end Flags

section Seg
variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]
variable (π : Proc N Φ C) (hH : π.Hyp) (l : ℕ) (g₀ : Φ)

open Classical in
/-- The tau given by `(Proc.treeOf hH l g₀).leafLevel (π.Dsc l g₀) q`. -/
def tau (q : {q // q ∈ π.locOf l g₀}) : ℕ := (Proc.treeOf hH l g₀).leafLevel (π.Dsc l g₀) q

open Classical in
/-- The numerical n0 used in the lemma6 1 estimate. -/
def N0 : Finset {q // q ∈ π.locOf l g₀} :=
  univ.filter fun q => ((Proc.treeOf hH l g₀).mass (tau π hH l g₀ q) q ≤ 2 ^ (-π.Dsc l g₀) ∧
    2 ^ (-(π.Cc * π.Dsc l g₀)) ≤ (Proc.treeOf hH l g₀).mass (tau π hH l g₀ q) q) ∧
    0 < (Proc.treeOf hH l g₀).σ q

open Classical in
/-- The u0 given by `Usp (π.hist l g₀).2 ∩ π.stripOf l g₀`. -/
def U0 : Finset (Fin N) := Usp (π.hist l g₀).2 ∩ π.stripOf l g₀

open Classical in
/--
The vq given by `π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0)
q.1`.
-/
def Vq (q : {q // q ∈ π.locOf l g₀}) : ℤ × ℤ :=
  π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0) q.val

open Classical in
/-- The numerical in v used in the lemma6 1 estimate. -/
def inV (q : {q // q ∈ π.locOf l g₀}) (P : Fin N) : Prop :=
  π.x P ∈ π.VX l (π.hist l g₀) (tau π hH l g₀ q + π.b0) (Vq π hH l g₀ q).1 ∧
    π.y P - π.sc (π.cOf l g₀) * π.x P ∈
      π.VY l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0) (Vq π hH l g₀ q).2

open Classical in
/-- The rold given by `π.r (π.Icell (π.cOf l g₀)) (U0 π l g₀)`. -/
def rold : ℝ := π.r (π.Icell (π.cOf l g₀)) (U0 π l g₀)

open Classical in
/-- The numerical rnew used in the lemma6 1 estimate. -/
def rnew (q : {q // q ∈ π.locOf l g₀}) : ℝ :=
  π.r (π.Icell (π.cOf l g₀)) ((U0 π l g₀).filter fun P =>
    π.x P ∈ π.VX l (π.hist l g₀) (tau π hH l g₀ q + π.b0) (Vq π hH l g₀ q).1 ∧
    π.y P - π.sc (π.cOf l g₀) * π.x P ∈
      π.VY l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0) (Vq π hH l g₀ q).2)

open Classical in
/-- The numerical near k used in the lemma6 1 estimate. -/
def nearK (q : {q // q ∈ π.locOf l g₀}) (j : ℕ) : Prop :=
  |π.sy (π.cOf l g₀) q.val - (π.rootY l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) +
      (((π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) j q.val).2 : ℝ) + 1 / 2) *
        (π.rootH (π.hist l g₀) (π.cOf l g₀) / 2 ^ j))| ≤
    2 * (π.rootH (π.hist l g₀) (π.cOf l g₀) / 2 ^ j) / π.A

open Classical in
/-- The sum defining the b k in the lemma6 1 calculation. -/
def bK (nd : ℕ) (q : {q // q ∈ π.locOf l g₀}) : ℝ :=
  ∑ j ∈ range nd,
    if (2 : ℝ) ^ (-π.Dsc l g₀) ≤ LowerBound.cyl (bits (Proc.treeOf hH l g₀).cell)
        (Proc.treeOf hH l g₀).σ (LowerBound.pre (bits (Proc.treeOf hH l g₀).cell) q j) ∧
        nearK π l g₀ q j then
      min (LowerBound.infoQ (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ q j)
        (π.Cc * π.Dsc l g₀)
    else 0

open Classical in
/-- The numerical yk used in the lemma6 1 estimate. -/
def YK (C12 : ℝ) (nd : ℕ) (q : {q // q ∈ π.locOf l g₀}) : ℝ :=
  (if q ∈ N0 π hH l g₀ then
      LowerBound.Mleaf (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ (tau π hH l g₀) q
      - ∑ j ∈ range (tau π hH l g₀ q),
          LowerBound.uH (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ q j
      - Real.logb 2 (rold π l g₀ / rnew π hH l g₀ q)
    else 0) - (bK π hH l g₀ nd q + (2 + 2 * Real.logb 2 C12))

open Classical in
theorem halves : Halves (Proc.treeOf hH l g₀).cell := by
  intro j q
  exact dyadicCell_half _ _ _ _ _ j _
open Classical in
theorem atom_facts {g : Φ} (hg : g ∈ π.atom l g₀) :
    π.hist l g = π.hist l g₀ ∧ π.cOf l g = π.cOf l g₀ ∧ π.vOf l g = π.vOf l g₀ ∧
      π.selected l g := by
  obtain ⟨h1, h2⟩ := (π.mem_atom l g₀ g).1 hg
  obtain ⟨e1, e2, e3⟩ := (π.obs32_eq l g g₀).1 h1
  exact ⟨e1, e2, e3, h2⟩

open Classical in
theorem tree_transport {β : Sort*} {g : Φ} (hg : g ∈ π.atom l g₀)
    (F : (s : Finset (Fin N)) → Rectangles.Tree {q // q ∈ s} (ℤ × ℤ) → {q // q ∈ s} → β) :
    F (π.locOf l g) (Proc.treeOf hH l g) (Proc.ptOf hH l g) =
      F (π.locOf l g₀) (Proc.treeOf hH l g₀) ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  obtain ⟨e1, e2, e3, -⟩ := atom_facts π l g₀ hg
  have hgP : π.Good (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (π.P g) :=
    ⟨Proc.atom_sub_loc hH l g₀ g hg, (Proc.good_of_flag hH l g₀).2⟩
  have key : ∀ (h h' : C × List (SegRec N)) (c c' : C) (v v' : ℤ)
      (hg1 : π.Good h c v (π.P g)) (hg2 : π.Good h' c' v' (π.P g)), h = h' → c = c' → v = v' →
      F (π.locSet h c v) (π.tree (π.RecF l) l h c v (π.P g) hg1) ⟨π.P g, hg1.1⟩ =
        F (π.locSet h' c' v') (π.tree (π.RecF l) l h' c' v' (π.P g) hg2) ⟨π.P g, hg2.1⟩ := by
    intro h h' c c' v v' hg1 hg2 e1 e2 e3
    subst e1 e2 e3
    rfl
  exact key _ _ _ _ _ _ (Proc.good_of_flag hH l g) hgP e1 e2 e3

open Classical in
theorem tr_Dsc {g : Φ} (hg : g ∈ π.atom l g₀) : π.Dsc l g = π.Dsc l g₀ := by
  unfold Proc.Dsc
  rw [(atom_facts π l g₀ hg).1]

open Classical in
theorem tr_mass {g : Φ} (hg : g ∈ π.atom l g₀) (j : ℕ) :
    (Proc.treeOf hH l g).mass j (Proc.ptOf hH l g) =
      (Proc.treeOf hH l g₀).mass j ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ :=
  tree_transport π hH l g₀ hg (fun _ T q => T.mass j q)
open Classical in
theorem tr_leafDepth {g : Φ} (hg : g ∈ π.atom l g₀) :
    Proc.leafDepth hH l g = tau π hH l g₀ ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  unfold Proc.leafDepth
  rw [tr_Dsc π l g₀ hg]
  exact tree_transport π hH l g₀ hg (fun s T q => T.leafLevel (π.Dsc l g₀) q)

open Classical in
theorem tr_leafMass {g : Φ} (hg : g ∈ π.atom l g₀) :
    Proc.leafMass hH l g = (Proc.treeOf hH l g₀).mass
      (tau π hH l g₀ ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩)
      ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  unfold Proc.leafMass Proc.leafDepth
  rw [tr_Dsc π l g₀ hg]
  exact tree_transport π hH l g₀ hg (fun s T q => T.mass (T.leafLevel (π.Dsc l g₀) q) q)

open Classical in
theorem tr_negLog {g : Φ} (hg : g ∈ π.atom l g₀) :
    -Real.logb 2 (Proc.leafMass hH l g) =
      LowerBound.Mleaf (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ (tau π hH l g₀)
        ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  rw [Mleaf_eq _ (halves π hH l g₀), tr_leafMass π hH l g₀ hg]

open Classical in
theorem tr_uInfo {g : Φ} (hg : g ∈ π.atom l g₀) (j : ℕ) :
    Proc.uInfo hH l g j = LowerBound.uH (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ
      ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ j := by
  rw [uH_eq _ (halves π hH l g₀)]
  exact tree_transport π hH l g₀ hg (fun s T q =>
    -Real.logb 2 ((∑ y ∈ univ.filter (fun y => T.cell j y = T.cell j q ∧
      (T.cell (j + 1) y).1 = (T.cell (j + 1) q).1), T.σ y) / T.mass j q))

open Classical in
theorem tr_sum_uInfo {g : Φ} (hg : g ∈ π.atom l g₀) :
    ∑ j ∈ range (Proc.leafDepth hH l g), Proc.uInfo hH l g j =
      ∑ j ∈ range (tau π hH l g₀ ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩),
        LowerBound.uH (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ
          ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ j := by
  rw [tr_leafDepth π hH l g₀ hg]
  exact sum_congr rfl fun j _ => tr_uInfo π hH l g₀ hg j

open Classical in
theorem tr_regular (hs : π.selected l g₀) {g : Φ} (hg : g ∈ π.atom l g₀) :
    Proc.Regular hH l g ↔
      (⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ : {q // q ∈ π.locOf l g₀}) ∈ N0 π hH l g₀ := by
  have hσ : 0 < (Proc.treeOf hH l g₀).σ ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
    rw [Proc.sigmaE_eq hH l g₀ hs]
    apply div_pos
    · exact lt_of_lt_of_le (π.μ_pos g)
        (single_le_sum (fun g' _ => (π.μ_pos g').le) (mem_filter.2 ⟨hg, rfl⟩))
    · exact lt_of_lt_of_le (π.μ_pos g₀)
        (single_le_sum (fun g' _ => (π.μ_pos g').le) (Proc.self_mem_atom l g₀ hs))
  unfold Proc.Regular N0
  simp only [mem_filter, mem_univ, true_and]
  rw [tr_leafMass π hH l g₀ hg, tr_Dsc π l g₀ hg]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hσ⟩
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨(atom_facts π l g₀ hg).2.2.2, h1, h2⟩

open Classical in
theorem tr_rr2 {g : Φ} (hg : g ∈ π.atom l g₀) : π.rr (3 * l + 2) g = rold π l g₀ := by
  obtain ⟨e1, e2, e3, -⟩ := atom_facts π l g₀ hg
  rw [π.rr_three2, Proc.stripOf, e1, e2, e3]
  rfl

open Classical in
theorem tr_rr3 {g : Φ} (hg : g ∈ π.atom l g₀) (hr : Proc.Regular hH l g) :
    π.rr (3 * l + 2 + 1) g = rnew π hH l g₀ ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  obtain ⟨e1, e2, e3, -⟩ := atom_facts π l g₀ hg
  have hd := tr_leafDepth π hH l g₀ hg
  have hg0 := Proc.good_of_flag hH l g₀
  rw [show 3 * l + 2 + 1 = 3 * (l + 1) by ring, π.rr_three, π.hist_succ]
  dsimp only
  rw [Usp_concat, Proc.recOf_regular hH l g hr]
  dsimp only
  rw [hd, Proc.stripOf, e1, e2, e3]
  unfold rnew U0 Vq
  congr 1
  ext P
  simp only [mem_inter, mem_filter, Proc.Vset, mem_univ, true_and, Proc.stripOf,
    π.cellAt_eq_iff (π.rootW_pos hg0) (π.rootH_pos hg0)]
  tauto

open Classical in
theorem tr_Bflag (nd : ℕ) {g : Φ} (hg : g ∈ π.atom l g₀) :
    Bflag π hH nd l g = bK π hH l g₀ nd ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  obtain ⟨e1, e2, e3, -⟩ := atom_facts π l g₀ hg
  unfold Bflag bK
  refine sum_congr rfl fun j _ => ?_
  have hn : nearMid π l g j ↔ nearK π l g₀ ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ j := by
    simp only [nearMid, nearK, e1, e2, e3]
  rw [tr_mass π hH l g₀ hg j, tr_mass π hH l g₀ hg (j + 1), tr_Dsc π l g₀ hg,
    cyl_eq _ (halves π hH l g₀), infoQ_eq _ (halves π hH l g₀)]
  exact if_congr (and_congr Iff.rfl hn) rfl rfl

open Classical in
theorem Ysel_eq (hs : π.selected l g₀) (C12 : ℝ) (nd : ℕ) {g : Φ} (hg : g ∈ π.atom l g₀) :
    Ysel π hH C12 nd l g = YK π hH l g₀ C12 nd ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ := by
  unfold Ysel YK
  rw [tr_Bflag π hH l g₀ nd hg]
  by_cases hr : Proc.Regular hH l g
  · rw [ite_eq_left hr, ite_eq_left ((tr_regular π hH l g₀ hs hg).1 hr), tr_negLog π hH l g₀ hg,
      tr_sum_uInfo π hH l g₀ hg, tr_rr2 π l g₀ hg, tr_rr3 π hH l g₀ hg hr]
  · rw [ite_eq_right hr, ite_eq_right (fun h => hr ((tr_regular π hH l g₀ hs hg).2 h))]

open Classical in
theorem exists_flag (hs : π.selected l g₀) {q : {q // q ∈ π.locOf l g₀}}
    (hq : 0 < (Proc.treeOf hH l g₀).σ q) :
    ∃ g, ∃ hg : g ∈ π.atom l g₀,
      (⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩ : {q // q ∈ π.locOf l g₀}) = q := by
  rw [Proc.sigmaE_eq hH l g₀ hs q] at hq
  obtain ⟨g, hg⟩ : ((π.atom l g₀).filter (fun g => π.P g = q.val)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    rw [he, sum_empty, zero_div] at hq
    exact lt_irrefl _ hq
  obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
  exact ⟨g, hg1, Subtype.ext hg2⟩

open Classical in
theorem atom_sum (hs : π.selected l g₀) (F : {q // q ∈ π.locOf l g₀} → ℝ) :
    ∑ g ∈ (π.atom l g₀).attach, π.μ g.val * F ⟨π.P g.val,
        Proc.atom_sub_loc hH l g₀ g.val g.property⟩ =
      (∑ g ∈ π.atom l g₀, π.μ g) * ∑ q, (Proc.treeOf hH l g₀).σ q * F q := by
  have hZ : 0 < ∑ g ∈ π.atom l g₀, π.μ g :=
    lt_of_lt_of_le (π.μ_pos g₀)
      (single_le_sum (fun g _ => (π.μ_pos g).le) (Proc.self_mem_atom l g₀ hs))
  have hZ' : (∑ g ∈ π.atom l g₀, π.μ g) ≠ 0 := hZ.ne'
  let F' : Fin N → ℝ := fun p => if hp : p ∈ π.locOf l g₀ then F ⟨p, hp⟩ else 0
  have e1 : ∑ g ∈ (π.atom l g₀).attach,
      π.μ g.val * F ⟨π.P g.val, Proc.atom_sub_loc hH l g₀ g.val g.property⟩ =
        ∑ g ∈ π.atom l g₀, π.μ g * F' (π.P g) := by
    rw [← sum_attach (π.atom l g₀) (fun g => π.μ g * F' (π.P g))]
    refine sum_congr rfl fun g _ => ?_
    simp only [F', dite_eq_left (Proc.atom_sub_loc hH l g₀ g.val g.property)]
  rw [e1, ← sum_fiberwise_of_maps_to (g := π.P) (t := π.locOf l g₀)
    (fun g hg => Proc.atom_sub_loc hH l g₀ g hg), ← sum_coe_sort (π.locOf l g₀), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have e2 : ∑ g ∈ (π.atom l g₀).filter (fun g => π.P g = q.val), π.μ g * F' (π.P g) =
      (∑ g ∈ (π.atom l g₀).filter (fun g => π.P g = q.val), π.μ g) * F q := by
    rw [sum_mul]
    refine sum_congr rfl fun g hg => ?_
    rw [(mem_filter.1 hg).2]
    simp only [F', dite_eq_left q.property]
  rw [e2, Proc.sigmaE_eq hH l g₀ hs q]
  field_simp

open Classical in
theorem geom_near (hb0 : 4 * π.A ≤ 2 ^ π.b0) {q q' : {q // q ∈ π.locOf l g₀}} {j : ℕ}
    (hj : j < tau π hH l g₀ q) (hj' : j < tau π hH l g₀ q')
    (hc1 : ((Proc.treeOf hH l g₀).cell (j + 1) q').1 = ((Proc.treeOf hH l g₀).cell (j + 1) q).1)
    (hc2 : ((Proc.treeOf hH l g₀).cell (j + 1) q').2 ≠ ((Proc.treeOf hH l g₀).cell (j + 1) q).2)
    (hc3 : ((Proc.treeOf hH l g₀).cell (j + 1) q').2 / 2 = ((Proc.treeOf hH l g₀).cell j q).2)
    (hc4 : ((Proc.treeOf hH l g₀).cell (j + 1) q).2 / 2 = ((Proc.treeOf hH l g₀).cell j q).2)
    {P P' : Fin N} (hP : inV π hH l g₀ q P) (hP' : inV π hH l g₀ q' P')
    (hch : |π.sy (π.cOf l g₀) P' - π.sy (π.cOf l g₀) P| ≤
      π.wc (π.cOf l g₀) * |π.x P' - π.x P|) :
    nearK π l g₀ q j := by
  have hg0 := Proc.good_of_flag hH l g₀
  have hW := π.rootW_pos hg0
  have hHt := π.rootH_pos hg0
  have hkP : π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0) P =
      π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0) q.val :=
    (π.cellAt_eq_iff hW hHt _ P _).2 hP
  have hkP' : π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q' + π.b0) P' =
      π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q' + π.b0) q'.val :=
    (π.cellAt_eq_iff hW hHt _ P' _).2 hP'
  have h1 := (π.cellAt_eq_iff hW hHt (j + 1) P _).1 (cellAt_le π (by omega) hkP)
  have h1' := (π.cellAt_eq_iff hW hHt (j + 1) P' _).1 (cellAt_le π (by omega) hkP')
  have hq := (π.cellAt_eq_iff (l := l) (v := π.vOf l g₀) hW hHt (tau π hH l g₀ q +
      π.b0) q.val _).1 rfl
  change (π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (j + 1) q'.val).1 =
    (π.cellAt l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (j + 1) q.val).1 at hc1
  rw [hc1] at h1'
  exact near_core (W := rootW (π.hist l g₀)) (H := π.rootH (π.hist l g₀) (π.cOf l g₀))
    (ρ := hρ (π.hist l g₀)) hH.A_ge (hH.wc_pos _) (Proc.hist_props hH l g₀).1 rfl rfl hb0
    (show j + 1 + π.b0 ≤ tau π hH l g₀ q + π.b0 by omega) h1.1 h1'.1 h1.2 h1'.2 hc2 hc4 hc3
    hq.2 hP.2 hch

open Classical in
theorem atom_ineq (hpos : π.Rpos) {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : pathsEq53 π.x π.y π.r C12) (hb0 : 4 * π.A ≤ 2 ^ π.b0) (hCc : 0 ≤ π.Cc)
    (hδ : 0 ≤ π.δK) (nd : ℕ) (hs : π.selected l g₀)
    (hn : ∀ q ∈ N0 π hH l g₀, tau π hH l g₀ q ≤ nd) :
    ∑ q, (Proc.treeOf hH l g₀).σ q * YK π hH l g₀ C12 nd q ≤ 0 := by
  have hh := halves π hH l g₀
  have hg0 := Proc.good_of_flag hH l g₀
  have hW : 0 < rootW (π.hist l g₀) := π.rootW_pos hg0
  have hHt : 0 < π.rootH (π.hist l g₀) (π.cOf l g₀) := π.rootH_pos hg0
  obtain ⟨κ, hκ, w, ch, hw0, hwsum, hpw, hcov⟩ := hch (π.Icell (π.cOf l g₀))
    (by unfold Proc.Icell; exact Set.ordConnected_Ico) (π.sc (π.cOf l g₀)) (π.wc (π.cOf l g₀))
    (fun s hs => by unfold Proc.Icell at hs; exact ⟨hs.1, hs.2.le⟩) (U0 π l g₀)
  have hrold : 0 < rold π l g₀ := hpos g₀ _ _ (hH.mem_cell (l + 1) g₀)
    (mem_inter.2 ⟨(Proc.hist_props hH l g₀).2.1, Proc.P_mem_strip hH l g₀⟩)
  have hselfV : ∀ q : {q // q ∈ π.locOf l g₀}, inV π hH l g₀ q q.val := fun q =>
    (π.cellAt_eq_iff (l := l) (v := π.vOf l g₀) hW hHt _ q.val _).1 rfl
  have hU0 : ∀ q : {q // q ∈ π.locOf l g₀}, q.val ∈ U0 π l g₀ := fun q => by
    obtain ⟨h1, h2, -⟩ := π.mem_locSet.1 q.property
    exact mem_inter.2 ⟨h1, h2⟩
  have h12 : ∀ q ∈ N0 π hH l g₀, 0 < (Proc.treeOf hH l g₀).σ q →
      0 < rnew π hH l g₀ q ∧
        rnew π hH l g₀ q ≤ C12 * ∑ y with (∃ P ∈ ch y, inV π hH l g₀ q P), w y := by
    intro q _ hσq
    constructor
    · obtain ⟨g, hg, rfl⟩ := exists_flag π hH l g₀ hs hσq
      obtain ⟨-, e2, -, -⟩ := atom_facts π l g₀ hg
      have hS : π.S g ∈ π.Icell (π.cOf l g₀) := by
        rw [← e2]; exact hH.mem_cell (l + 1) g
      exact hpos g _ _ hS (mem_filter.2 ⟨hU0 ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩,
        hselfV ⟨π.P g, Proc.atom_sub_loc hH l g₀ g hg⟩⟩)
    · have := hcov (π.VX l (π.hist l g₀) (tau π hH l g₀ q + π.b0) (Vq π hH l g₀ q).1)
        (π.VY l (π.hist l g₀) (π.cOf l g₀) (π.vOf l g₀) (tau π hH l g₀ q + π.b0)
          (Vq π hH l g₀ q).2)
        (by unfold Proc.VX; exact Set.ordConnected_Ico)
        (by unfold Proc.VY; exact Set.ordConnected_Ico)
      refine le_trans this (le_of_eq ?_)
      rw [sum_filter]
      exact congrArg _ (sum_congr rfl fun k _ => if_congr Iff.rfl rfl rfl)
  have hgeo : ∀ q ∈ N0 π hH l g₀, 0 < (Proc.treeOf hH l g₀).σ q → ∀ y,
      (∃ P ∈ ch y, inV π hH l g₀ q P) → 0 < w y → ∀ j < tau π hH l g₀ q,
      ∀ q' ∈ N0 π hH l g₀, 0 < (Proc.treeOf hH l g₀).σ q' →
      LowerBound.pre (bits (Proc.treeOf hH l g₀).cell) q' (j + 1) =
        LowerBound.pre (bits (Proc.treeOf hH l g₀).cell) q j ++
          [((bits (Proc.treeOf hH l g₀).cell q j).1, !(bits (Proc.treeOf hH l g₀).cell q j).2)] →
      (∃ P ∈ ch y, inV π hH l g₀ q' P) → nearK π l g₀ q j := by
    rintro q - - y ⟨P, hP, hPV⟩ - j hj q' - - hpre ⟨P', hP', hP'V⟩
    obtain ⟨hc, hc1, hc2, hc3, hc4⟩ := sibling _ (Proc.treeOf hH l g₀).root hh hpre
    have hj' : j < tau π hH l g₀ q' := by
      by_contra hle
      push Not at hle
      have hst := Rectangles.Tree.stops_leafLevel (T := Proc.treeOf hH l g₀) (π.Dsc l g₀) q'
      have hc' := Rectangles.Tree.cell_le (T := Proc.treeOf hH l g₀) hle hc
      exact Rectangles.Tree.not_stops_of_lt (T := Proc.treeOf hH l g₀) (D := π.Dsc l g₀)
        (lt_of_le_of_lt hle hj) ((Rectangles.Tree.stops_congr hc').1 hst)
    have hchain : |π.sy (π.cOf l g₀) P' - π.sy (π.cOf l g₀) P| ≤
        π.wc (π.cOf l g₀) * |π.x P' - π.x P| := by
      unfold Proc.sy
      rcases le_total (π.x P) (π.x P') with hx | hx
      · obtain ⟨h1, h2⟩ := hpw y P hP P' hP' hx
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
        exact h2
      · obtain ⟨h1, h2⟩ := hpw y P' hP' P hP hx
        rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h2
    exact geom_near π hH l g₀ hb0 hj hj' hc1 hc2 hc3 hc4 hPV hP'V hchain
  have hτD : ∀ q ∈ N0 π hH l g₀, ∀ j < tau π hH l g₀ q,
      (2 : ℝ) ^ (-π.Dsc l g₀) < LowerBound.cyl (bits (Proc.treeOf hH l g₀).cell)
        (Proc.treeOf hH l g₀).σ (LowerBound.pre (bits (Proc.treeOf hH l g₀).cell) q j) := by
    intro q _ j hj
    rw [cyl_eq _ hh]
    have := Rectangles.Tree.not_stops_of_lt (T := Proc.treeOf hH l g₀) (D := π.Dsc l g₀) hj
    unfold Rectangles.Tree.Stops at this
    push Not at this
    exact this.1
  have hM : ∀ q ∈ N0 π hH l g₀, 0 < (Proc.treeOf hH l g₀).σ q →
      LowerBound.Mleaf (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ (tau π hH l g₀) q ≤
        π.Cc * π.Dsc l g₀ := by
    intro q hq _
    rw [Mleaf_eq _ hh]
    have hr := ((mem_filter.1 hq).2.1).2
    have h2 : (0 : ℝ) < 2 ^ (-(π.Cc * π.Dsc l g₀)) := Real.rpow_pos_of_pos (by norm_num) _
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2 hr
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith
  have hCD : 0 ≤ π.Cc * π.Dsc l g₀ := mul_nonneg hCc (π.Dsc_nonneg hδ l g₀)
  have L := LowerBound.lemma6_1_local (Proc.treeOf hH l g₀).σ (Proc.treeOf hH l g₀).nonneg
    (Proc.treeOf hH l g₀).total.le (bits (Proc.treeOf hH l g₀).cell) (tau π hH l g₀)
    (fun q q' h => leafLevel_stop _ hh _ q q' h) (N0 π hH l g₀) w hw0
    (fun q y => ∃ P ∈ ch y, inV π hH l g₀ q P) C12 (rold π l g₀) hC12 hrold (rnew π hH l g₀)
    hwsum h12 (nearK π l g₀) hgeo
  have B := LowerBound.near_le_B_eq3_2 (Proc.treeOf hH l g₀).σ (Proc.treeOf hH l g₀).nonneg
    (Proc.treeOf hH l g₀).total.le (bits (Proc.treeOf hH l g₀).cell) (tau π hH l g₀)
    (N0 π hH l g₀) (nearK π l g₀) nd π.Cc (π.Dsc l g₀) hCD hn hτD hM
  have hB : LowerBound.B_eq3_2 (Proc.treeOf hH l g₀).σ (bits (Proc.treeOf hH l g₀).cell)
      (nearK π l g₀) nd π.Cc (π.Dsc l g₀) =
        ∑ q, (Proc.treeOf hH l g₀).σ q * bK π hH l g₀ nd q := rfl
  have e1 : ∀ q, (Proc.treeOf hH l g₀).σ q * YK π hH l g₀ C12 nd q =
      (if q ∈ N0 π hH l g₀ then
        ((Proc.treeOf hH l g₀).σ q * LowerBound.Mleaf (bits (Proc.treeOf hH l g₀).cell)
            (Proc.treeOf hH l g₀).σ (tau π hH l g₀) q
          - (Proc.treeOf hH l g₀).σ q * ∑ j ∈ range (tau π hH l g₀ q),
              LowerBound.uH (bits (Proc.treeOf hH l g₀).cell) (Proc.treeOf hH l g₀).σ q j
          - (Proc.treeOf hH l g₀).σ q * Real.logb 2 (rold π l g₀ / rnew π hH l g₀ q)) else 0)
      - (Proc.treeOf hH l g₀).σ q * bK π hH l g₀ nd q
      - (2 + 2 * Real.logb 2 C12) * (Proc.treeOf hH l g₀).σ q := by
    intro q
    unfold YK
    split_ifs <;> ring
  have e2 : ∀ F : {q // q ∈ π.locOf l g₀} → ℝ,
      ∑ q, (if q ∈ N0 π hH l g₀ then F q else 0) = ∑ q ∈ N0 π hH l g₀, F q := by
    intro F
    rw [← sum_filter]
    congr 1
    ext q
    simp
  rw [sum_congr rfl fun q _ => e1 q, sum_sub_distrib, sum_sub_distrib, e2, ← mul_sum,
    (Proc.treeOf hH l g₀).total, mul_one, sum_sub_distrib, sum_sub_distrib, ← hB]
  linarith [L, B]

open Classical in
theorem local_ineq (hpos : π.Rpos) {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : pathsEq53 π.x π.y π.r C12) (hb0 : 4 * π.A ≤ 2 ^ π.b0) (hCc : 0 ≤ π.Cc)
    (hδ : 0 ≤ π.δK) (nd : ℕ) (hnd : ∀ g, Proc.Regular hH l g → Proc.leafDepth hH l g ≤ nd)
    (hs : π.selected l g₀) :
    ∑ g ∈ (π.atom l g₀).attach, π.μ g.val * Ysel π hH C12 nd l g.val ≤ 0 := by
  have hY : ∀ g ∈ (π.atom l g₀).attach, π.μ g.val * Ysel π hH C12 nd l g.val =
      π.μ g.val * YK π hH l g₀ C12 nd ⟨π.P g.val, Proc.atom_sub_loc hH l g₀ g.val g.property⟩ := by
    intro g _
    rw [Ysel_eq π hH l g₀ hs C12 nd g.property]
  rw [sum_congr rfl hY, atom_sum π hH l g₀ hs (YK π hH l g₀ C12 nd)]
  have hn : ∀ q ∈ N0 π hH l g₀, tau π hH l g₀ q ≤ nd := by
    intro q hq
    obtain ⟨g, hg, rfl⟩ := exists_flag π hH l g₀ hs ((mem_filter.1 hq).2.2)
    rw [← tr_leafDepth π hH l g₀ hg]
    exact hnd g ((tr_regular π hH l g₀ hs hg).2 hq)
  exact mul_nonpos_of_nonneg_of_nonpos (sum_nonneg fun g _ => (π.μ_pos g).le)
    (atom_ineq π hH l g₀ hpos hC12 hch hb0 hCc hδ nd hs hn)

end Seg

section Main

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
theorem seg_ineq (π : Proc N Φ C) (hH : π.Hyp) (hpos : π.Rpos) {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : pathsEq53 π.x π.y π.r C12) (hb0 : 4 * π.A ≤ 2 ^ π.b0) (hCc : 0 ≤ π.Cc)
    (hδ : 0 ≤ π.δK) (nd l : ℕ)
    (hnd : ∀ g, Proc.Regular hH l g → Proc.leafDepth hH l g ≤ nd) :
    Ex π (fun g => if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0)
      - Ex π (fun g => if Proc.Regular hH l g then
          ∑ j ∈ range (Proc.leafDepth hH l g), Proc.uInfo hH l g j else 0)
      - Ex π (fun g => if π.selected l g then Bflag π hH nd l g else 0)
      - (2 + 2 * Real.logb 2 C12) * Ex π (fun g => if π.selected l g then (1 : ℝ) else 0)
      ≤ Ex π (fun g => Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 * l + 2 + 1) g)) := by
  have key : ∀ g, π.μ g * ((if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0)
      - (if Proc.Regular hH l g then
          ∑ j ∈ range (Proc.leafDepth hH l g), Proc.uInfo hH l g j else 0)
      - (if π.selected l g then Bflag π hH nd l g else 0)
      - (2 + 2 * Real.logb 2 C12) * (if π.selected l g then (1 : ℝ) else 0)
      - Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 * l + 2 + 1) g)) =
      if π.selected l g then π.μ g * Ysel π hH C12 nd l g else 0 := by
    intro g
    by_cases hs : π.selected l g
    · by_cases hr : Proc.Regular hH l g
      · simp only [Ysel, hs, hr, ↓reduceIte]
        ring
      · simp only [Ysel, hs, hr, ↓reduceIte, logb_rr_of_not_regular π hH l g hr]
        ring
    · have hr : ¬ Proc.Regular hH l g := fun h => hs h.1
      simp only [hs, hr, ↓reduceIte, logb_rr_of_not_regular π hH l g hr]
      ring
  have hsum : ∑ g, (if π.selected l g then π.μ g * Ysel π hH C12 nd l g else 0) ≤ 0 := by
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun g => π.obs (3 * l + 2) g)
      (t := (univ.filter (fun g => π.selected l g)).image (fun g => π.obs (3 * l + 2) g))
      (fun g hg => mem_image_of_mem _ hg)]
    refine sum_nonpos fun k hk => ?_
    obtain ⟨g₀, hg₀, rfl⟩ := mem_image.1 hk
    have hs0 : π.selected l g₀ := (mem_filter.1 hg₀).2
    have hfib : (univ.filter (fun g => π.selected l g)).filter
        (fun g => π.obs (3 * l + 2) g = π.obs (3 * l + 2) g₀) = π.atom l g₀ := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      rw [π.mem_atom l g₀ g, π.model_obs]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hfib, ← sum_attach]
    exact local_ineq π hH l g₀ hpos hC12 hch hb0 hCc hδ nd hnd hs0
  have h0 : Ex π (fun g => (if Proc.Regular hH l g then -Real.logb 2 (Proc.leafMass hH l g) else 0)
      - (if Proc.Regular hH l g then
          ∑ j ∈ range (Proc.leafDepth hH l g), Proc.uInfo hH l g j else 0)
      - (if π.selected l g then Bflag π hH nd l g else 0)
      - (2 + 2 * Real.logb 2 C12) * (if π.selected l g then (1 : ℝ) else 0)
      - Real.logb 2 (π.rr (3 * l + 2) g / π.rr (3 * l + 2 + 1) g)) ≤ 0 := by
    unfold Ex
    rw [sum_congr rfl fun g _ => key g]
    exact hsum
  rw [Ex_sub, Ex_sub, Ex_sub, Ex_sub, Ex_smul] at h0
  linarith

open Classical in
omit [DecidableEq C] in
theorem Ex_sum (π : Proc N Φ C) (s : Finset ℕ) (f : ℕ → Φ → ℝ) :
    Ex π (fun g => ∑ l ∈ s, f l g) = ∑ l ∈ s, Ex π (f l) := by
  unfold Ex
  simp only [mul_sum]
  rw [sum_comm]

open Classical in
theorem lemma6_1_proc (π : Proc N Φ C) (hH : π.Hyp) (hpos : π.Rpos) {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : pathsEq53 π.x π.y π.r C12) (hb0 : 4 * π.A ≤ 2 ^ π.b0) (hCc : 0 ≤ π.Cc)
    (hδ : 0 ≤ π.δK) (n nd : ℕ)
    (hnd : ∀ l < n, ∀ g, Proc.Regular hH l g → Proc.leafDepth hH l g ≤ nd) :
    Msum hH n - Hsum hH n - Ebdry π hH nd n - (2 + 2 * Real.logb 2 C12) * Nsel π n ≤
      Space π n := by
  have h := sum_le_sum fun l (hl : l ∈ range n) =>
    seg_ineq π hH hpos hC12 hch hb0 hCc hδ nd l (hnd l (mem_range.1 hl))
  simp only [sum_sub_distrib, ← mul_sum] at h
  unfold Msum Hsum Ebdry Nsel Space
  rw [Ex_sum, Ex_sum, Ex_sum, Ex_sum, Ex_sum]
  exact h

open Classical in
theorem lemma6_1_avg {Θ : Type} [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ)
    {π : Θ → Proc N Φ C} (hH : ∀ θ, (π θ).Hyp) (hpos : ∀ θ, (π θ).Rpos) {C12 : ℝ}
    (hC12 : 1 ≤ C12) (hch : ∀ θ, pathsEq53 (π θ).x (π θ).y (π θ).r C12)
    (hb0 : ∀ θ, 4 * (π θ).A ≤ 2 ^ (π θ).b0) (hCc : ∀ θ, 0 ≤ (π θ).Cc) (hδ : ∀ θ, 0 ≤ (π θ).δK)
    (n nd : ℕ)
    (hnd : ∀ θ, ∀ l < n, ∀ g, Proc.Regular (hH θ) l g → Proc.leafDepth (hH θ) l g ≤ nd)
    (K3_2 : ℝ)
    (hbd : avg w (fun θ => Ebdry (π θ) (hH θ) nd n) ≤ K3_2 * avg w (fun θ => Dsel (π θ) n)) :
    avg w (fun θ => Msum (hH θ) n) - avg w (fun θ => Hsum (hH θ) n)
      - (K3_2 * avg w (fun θ => Dsel (π θ) n)
        + (2 + 2 * Real.logb 2 C12) * avg w (fun θ => Nsel (π θ) n))
      ≤ avg w (fun θ => Space (π θ) n) := by
  have h := avg_mono hw fun θ =>
    lemma6_1_proc (π θ) (hH θ) (hpos θ) hC12 (hch θ) (hb0 θ) (hCc θ) (hδ θ) n nd (hnd θ)
  rw [avg_sub, avg_sub, avg_sub, avg_smul] at h
  linarith

open Classical in
theorem hL61 {Θ : Type} [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) {π : Θ → Proc N Φ C}
    {Pa : Params} {q Cq Cv C8 : ℝ} {n : ℕ} {d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (hpos : ∀ θ, (π θ).Rpos) {C12 : ℝ} (hC12 : 1 ≤ C12)
    (hch : ∀ θ, pathsEq53 (π θ).x (π θ).y (π θ).r C12) (hb0 : 4 * Pa.A ≤ 2 ^ Pa.b0)
    (nd : ℕ)
    (hnd : ∀ θ, ∀ l < n, ∀ g, Proc.Regular (H.hH θ) l g → Proc.leafDepth (H.hH θ) l g ≤ nd)
    (K3_2 : ℝ)
    (hbd : avg w (fun θ => Ebdry (π θ) (H.hH θ) nd n) ≤ K3_2 * avg w (fun θ => Dsel (π θ) n)) :
    avg w (fun θ => Msum (H.hH θ) n) - avg w (fun θ => Hsum (H.hH θ) n)
      - (K3_2 * avg w (fun θ => Dsel (π θ) n)
        + (2 + 2 * Real.logb 2 C12) * avg w (fun θ => Nsel (π θ) n))
      ≤ avg w (fun θ => Space (π θ) n) :=
  lemma6_1_avg hw H.hH hpos hC12 hch
    (fun θ => by
      rw [show (π θ).A = Pa.A from congrArg Params.A (H.hPa θ),
        show (π θ).b0 = Pa.b0 from congrArg Params.b0 (H.hPa θ)]
      exact hb0)
    (fun θ => by
      rw [show (π θ).Cc = Pa.Cc from congrArg Params.Cc (H.hPa θ)]
      linarith [H.hC])
    (fun θ => by
      rw [show (π θ).δK = Pa.δK from congrArg Params.δK (H.hPa θ)]
      exact H.hδ.le)
    n nd hnd K3_2 hbd

end Main

end Lemma61
end Halving
