/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GateResolution
public import LeanPool.EffectiveBGT.StepTrees

/-! Transfer vanishing of commutator trees from a subgroup generated
by small test elements back into the original local quotient. The
word induction adapts LATrack from the constant-power project. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Subgroup Local Local.Paths Global.Window
open scoped Pointwise

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ : ℝ} {M N r n : ℕ} (P : Patch R ρ H)
  {l t : R.Class} {b₁ b₂ : P.W} {g : Fin r → span (P.T N)} {w : Fin r → R.Class}

open Classical in
/-- A common small representative giving the indicated class and patch quotient value. -/
def Track (l : R.Class) (b : P.W) : Prop :=
  ∃ x ∈ R.inner (1 * ρ), R.pi P.h x = l ∧ P.q x = b

open Classical in
theorem track_flip (h : P.Track l b₁) : P.Track ((R.quotient P.h).inv l) b₁⁻¹ := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact ⟨_, R.inverse P.h hx, (R.flip_pi P.h (P.small hx)).symm, P.q_inv hx⟩

open Classical in
theorem track_compose {s : R.Class} (l₁ : P.Track l b₁) (l₂ : P.Track t b₂)
    (m : (R.quotient P.h).mul l t s) (bd : (R.chart P.h).d s ≤ 2 * ρ) :
    P.Track s (b₁ * b₂) := by
  obtain ⟨x, hx, rfl, rfl⟩ := l₁
  obtain ⟨y, hy, rfl, rfl⟩ := l₂
  obtain ⟨z, hz, rfl, mul⟩ := R.lift P.h (P.small hx) (P.small hy) m
  change R.size _ ≤ _ at bd
  rw [R.size_pi P.h hz] at bd
  have sm : z ∈ R.inner (1 * ρ) := ⟨hz.1, by linarith [P.pos]⟩
  exact ⟨_, sm, rfl, P.q_mul hx hy (P.big sm (by norm_num)) mul⟩

open Classical in
theorem tracked (lift : ∀ i, P.Track (w i) (g i).val) (W : Local.Word r) {z : R.Class}
    (prod : (R.quotient P.h).Product (W.map ((R.quotient P.h).readLetter w)) z)
    (sm : weightSum (R.chart P.h).d (W.map ((R.quotient P.h).readLetter w)) ≤ ρ) :
    P.Track z (eval g W).val := by
  induction W generalizing z with
  | nil =>
    rw [prod.nil _]
    exact ⟨_, R.unit P.h (by linarith [P.pos]), rfl, P.q_one⟩
  | cons a W ih =>
    obtain ⟨x, y, hx, hy, m⟩ := prod.cut _ [(R.quotient P.h).readLetter w a] (W.map _) rfl
    rw [hx.single _] at m
    have h : P.Track ((R.quotient P.h).readLetter w a) (signed g a).val := by
      unfold Local.readLetter signed
      split
      · exact lift _
      exact P.track_flip (lift _)
    have b := (R.chart P.h).short _ (sm.trans (by linarith [P.cap]))
    rw [product_val prod] at b
    have zt := b.trans (mul_le_mul_of_nonneg_left sm (by norm_num))
    rw [List.map_cons, weightSum_cons] at sm
    exact P.track_compose h (ih hy (by linarith [(R.chart P.h).nn ((R.quotient P.h).readLetter w
        a)])) m zt

open Classical in
theorem track_unit (h : P.Track l 1) : l = (R.quotient P.h).e := by
  obtain ⟨x, hx, rfl, eq⟩ := h
  exact (P.q_eq hx (R.unit P.h (by linarith [P.pos]))).mp (eq.trans P.q_one.symm)

open Classical in
theorem point (hl : (R.chart P.h).d l ≤ (1 / N) * ρ) :
    ∃ b : span (P.T N), P.Track l b.val := by
  change 10 * R.t (R.rep l) ≤ (1 / N) * ρ at hl
  have hx : R.rep l ∈ R.inner ((1 / N) * ρ) :=
    ⟨(R.rep_mem l).1, by linarith [R.nn (R.near P.h (R.rep_mem l))]⟩
  have v : P.q (R.rep l) ∈ P.T N := P.mem_ball.mpr ⟨_, hx, rfl⟩
  exact ⟨⟨_, Subgroup.subset_closure v⟩, _, P.within hx one_le, R.pi_rep _ _, rfl⟩

open Local.Chart

open Classical in
theorem trees {δ : ℝ} {m : Fin r → ℝ} {S : ℕ → R.Class → Prop}
    (cls : upperCentralSeries (span (P.T N)) n = ⊤)
    (fit : δ ≤ (1 / N) * ρ) (trees : (4 : ℝ) ^ (r + 1) * δ ≤ ρ)
    (T : Tower δ (R.chart P.h) w m S) (b : Chart.Budget r r δ) :
    ∀ W, Local.Tree (min n r + 1) W →
      (R.quotient P.h).Product (W.map ((R.quotient P.h).readLetter w)) (R.quotient P.h).e := by
  rcases le_total r n with le|le
  · rw [min_eq_right le]
    exact T.nilpotent b.pos.le b.small b.tree
  rw [min_eq_left le]
  let : Group.IsNilpotent (span (P.T N)) := ⟨n, cls⟩
  choose g lift using fun i => P.point (((T.gen i).trans (T.le i)).trans fit)
  intro W tree
  have length : (W.length : ℝ) ≤ 4 ^ (r + 1) := by
    exact_mod_cast tree.bound.2.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le))
  have l := ((R.chart P.h).word_length_bound w (fun i => (T.gen i).trans (T.le i)) W).trans
    ((mul_le_mul_of_nonneg_right length b.pos.le).trans trees)
  have p := (R.chart P.h).product _ (l.trans (by linarith [P.cap]))
  have h := P.tracked lift W p l
  rw [tree_nil g (upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp cls) tree] at h
  rw [P.track_unit h] at p
  exact p

end BGT.Layers.Patch
