/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Models

/-!
# Mesh estimates for repeated barycentric subdivision
-/

@[expose] public section

noncomputable section
namespace OddZero
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The barycenter of a list of vertices, with value zero on the empty list. -/
def avg (l : List X) := (l.length : ℝ)⁻¹ • l.sum
lemma avg_odd (l : List X) : avg (flipL l) = -avg l := by
  have E : (flipL l).sum = -l.sum := by
    induction l with
    | nil => simp [flipL]
    | cons x l ih => simp [ih, add_comm]
  simp [avg, E, show (flipL l).length = l.length from List.length_map _]

/-- Every two vertices in the list are at distance at most `r`. -/
def Fine (l : List X) (r : ℝ) := ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ r
/-- The set defined by `P` contains the barycenter of each nonempty list of its points. -/
def ClosedAvg (P : X → Prop) := ∀ l : List X, l ≠ [] → (∀ x ∈ l, P x) → P (avg l)

lemma basic (l : List X) (r : ℝ) (x : X) (h : ∀ y ∈ l, dist y x ≤ r) :
    ‖l.sum - (l.length : ℝ) • x‖ ≤ (l.length : ℝ) * r := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    rw [show y + l.sum - ((l.length : ℝ) • x + x) = y - x + (l.sum - (l.length : ℝ) • x) by abel,
      add_mul, one_mul, add_comm ((l.length : ℝ) * r)]
    exact (norm_add_le _ _).trans (add_le_add (by rw [← dist_eq_norm];exact h _ (by simp))
      (ih fun z hz => h _ (by simp [hz])))

lemma improve (l : List X) (r : ℝ) (x : X) (h : ∀ y ∈ l, dist y x ≤ r) (hx : x ∈ l) :
    ‖l.sum - (l.length : ℝ) • x‖ ≤ ((l.length : ℝ) - 1) * r := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    have hh (z) (hz : z ∈ l) := h z (List.mem_cons_of_mem _ hz)
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ, add_smul,
      one_smul, add_sub_cancel_right]
    rw [show y + l.sum - ((l.length : ℝ) • x + x) = y - x + (l.sum - (l.length : ℝ) • x) by abel]
    rcases List.mem_cons.mp hx with he|ht
    · subst y; simpa using basic l r x hh
    refine (norm_add_le _ _).trans ?_
    have hb := h y (by simp)
    rw [dist_eq_norm] at hb
    nlinarith [ih hh ht]

lemma avg_eq (l : List X) (hn : l ≠ []) (x : X) :
    dist (avg l) x = ‖l.sum - (l.length : ℝ) • x‖ / (l.length : ℝ) := by
  have h : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.mpr hn
  rw [avg, dist_eq_norm, show (l.length : ℝ)⁻¹ • l.sum - x =
    (l.length : ℝ)⁻¹ • (l.sum - (l.length : ℝ) • x) by rw [smul_sub, inv_smul_smul₀ h.ne'],
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]

lemma closed_ball (x : X) (r : ℝ) : ClosedAvg (fun y => dist y x ≤ r) := by
  intro l hn h
  have hp : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.mpr hn
  rw [avg_eq _ hn]
  exact (div_le_iff₀ hp).mpr (by rw [mul_comm];exact basic l r x h)

/-- The mesh contraction factor `N / (N + 1)` for barycentric subdivision in dimension N. -/
def shrink (N : ℕ) := (N : ℝ) / ((N : ℝ) + 1)

lemma squeeze {l : List X} {N : ℕ} (hn : l.length ≤ N)
    {r : ℝ} (hr : 0 ≤ r) (hl : Fine l r) (x : X) (hx : x ∈ l) :
    dist x (avg l) ≤ r * shrink N := by
  have hp : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_of_mem hx
  rw [dist_comm, avg_eq _ (by rintro rfl;contradiction), shrink]
  apply (div_le_iff₀ hp).mpr
  apply (improve l r x (fun y hy => hl y hy x hx) hx).trans
  rw [show ((l.length : ℝ) - 1) * r = r * ((l.length : ℝ) - 1) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have he : (l.length : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith

lemma small {l : List X} {N : ℕ} (hn : l.length ≤ N)
    {r : ℝ} (hr : 0 ≤ r) (hl : Fine l r)
    {f : Co X} (h : sd avg l.length f l ≠ 0) :
    ∃ s : List X, f s ≠ 0 ∧ s.length = l.length ∧ Fine s (r * shrink N) ∧
      ∀ P : X → Prop, ClosedAvg P → (∀ x ∈ l, P x) → (∀ y ∈ s, P y) := by
  by_cases he : l = []
  · subst l
    exact ⟨[], by simpa using h, rfl, by simp [Fine], by simp⟩
  have hlen : l.length = l.length - 1 + 1 := by have := List.length_pos_iff.mpr he; omega
  rw [hlen, sdstep _ _ _ he] at h
  obtain ⟨a, ha, hs, hb⟩ := face h
  rw [show l.length - 1 = a.length by omega] at hb
  obtain ⟨s, hf, hs', hsf, hsP⟩ := small (N:=N) (l:=a) (by omega) hr
    (fun x hx y hy => hl x (ha hx) y (ha hy)) hb
  refine ⟨avg l::s, hf, by simp [hs', hs], ?_, ?_⟩
  · have hc := hsP _ (closed_ball (avg l) (r * shrink N))
      (fun x hx => squeeze hn hr hl x (ha hx))
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · rw [dist_self];unfold shrink;positivity
    · rw [dist_comm];exact hc y hy
    · exact hc x hx
    · exact hsf x hx y hy
  intro P hp hpl x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hp l he hpl
  exact hsP P hp (fun v hv => hpl v (ha hv)) x hx
termination_by l.length

end OddZero
