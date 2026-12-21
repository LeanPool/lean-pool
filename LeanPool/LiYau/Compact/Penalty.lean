/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Bounded
public import LeanPool.LiYau.Compact.Envelope

/-! # Uniform control of active indices for quadratic penalization -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.Envelope
noncomputable section
variable {X : Type*} [TopologicalSpace X] {K T : Set X} {q : X → X → ℝ}
  {f : X → ℝ} {a : ℕ → X → X} {x y : X}

/-- Subtract the scaled penalty for y from the value of f at y. -/
def branch (f : X → ℝ) (q : X → X → ℝ) (n : ℕ) (x y : X) :=
  f y - n * q x y

theorem branch_continuous (c : Continuous f) (b : Continuous (Function.uncurry q)) (n : ℕ) :
    Continuous (Function.uncurry (branch f q n)) :=
  (c.comp continuous_snd).sub (continuous_const.mul b)

theorem selectors (k : IsCompact K) (m : K.Nonempty) (c : Continuous f)
    (b : Continuous (Function.uncurry q)) :
    ∃ a : ℕ → X → X, ∀ n x, a n x ∈ K ∧ IsMaxOn (branch f q n x) K (a n x) := by
  choose a h p using fun (n : ℕ) (x : X) =>
    k.exists_isMaxOn m (show ContinuousOn (branch f q n x) K from
      ((branch_continuous c b n).comp (continuous_const.prodMk continuous_id)).continuousOn)
  exact ⟨a,fun n x => ⟨h n x,p n x⟩⟩

theorem concentration (k : IsCompact K) (t : IsCompact T) (s : T ⊆ K) (c : Continuous f)
    (b : Continuous (Function.uncurry q)) (z : ∀ x ∈ K, q x x = 0)
    (pos : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < q x y)
    {P : X → X → Prop} (j : ∀ x ∈ T, ∀ᶠ p : X × X in 𝓝 (x, x), P p.1 p.2) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, ∀ y ∈ K, IsMaxOn (branch f q n x) K y → P x y := by
  let S := (T ×ˢ K) ∩ (interior {p : X × X | P p.1 p.2})ᶜ
  have h : IsCompact S := (t.prod k).inter_right isOpen_interior.isClosed_compl
  have u : ∀ᶠ n : ℕ in atTop, ∀ p ∈ S, f p.2 - f p.1 < n * q p.1 p.2 := by
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨⟨x,y⟩,l,d⟩ := h.exists_isMinOn ne b.continuousOn
    have r : x ≠ y := by
      rintro rfl
      exact l.2 (mem_interior_iff_mem_nhds.mpr (j x l.1.1))
    have v := pos x (s l.1.1) y l.1.2 r
    obtain ⟨M,B⟩ := k.exists_bound_of_continuousOn (f := f) c.continuousOn
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (2*M / q x y))] with n hn p hp
    have w := (div_lt_iff₀ v).mp hn
    have A := abs_le.mp (show |f p.2| ≤ M from B _ hp.1.2)
    have C := abs_le.mp (show |f p.1| ≤ M from B _ (s hp.1.1))
    exact lt_of_lt_of_le (by linarith : f p.2 - f p.1 < n * q x y)
      (mul_le_mul_of_nonneg_left (d hp) (Nat.cast_nonneg _))
  filter_upwards [u] with n hn x hx y hy m
  by_contra e
  have p := hn (x,y) ⟨⟨hx,hy⟩,fun i => e (interior_subset i)⟩
  have l : branch f q n x x ≤ branch f q n x y := m (s hx)
  simp only [branch,z x (s hx)] at l
  dsimp at p
  linarith


theorem concentration_bound (k : IsCompact K) (t : IsCompact T) (s : T ⊆ interior K)
    (c : Continuous f) (b : Continuous (Function.uncurry q)) (z : ∀ x ∈ K, q x x = 0)
    (pos : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < q x y) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, ∀ y ∈ K, IsMaxOn (branch f q n x) K y →
      y ∈ interior K ∧ n * q x y < δ ∧ |branch f q n x y - f x| < δ := by
  have j (x) (hx : x ∈ T) : ∀ᶠ a : X × X in 𝓝 (x,x),
      a.2 ∈ interior K ∧ f a.2 - f a.1 < δ := by
    have d := ((c.comp continuous_snd).sub (c.comp continuous_fst) :
      Continuous (fun a : X × X => f a.2 - f a.1))
    exact ((continuous_snd.tendsto (x,x)).eventually (isOpen_interior.mem_nhds (s hx))).and
      ((d.tendsto _).eventually (gt_mem_nhds (by simpa)))
  filter_upwards [concentration k t (s.trans interior_subset) c b z pos
    (P:=fun x y => y ∈ interior K ∧ f y - f x < δ) j] with n hn x hx y hy m
  have u := interior_subset (s hx)
  obtain ⟨l,r⟩ := hn x hx y hy m
  have a : branch f q n x x ≤ branch f q n x y := m u
  have i : 0 ≤ q x y := by
    by_cases e : x = y
    · rw [← e,z _ u]
    exact (pos x u y hy e).le
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) i
  simp only [branch,z x u] at a
  exact ⟨l,by linarith,abs_lt.mpr (by unfold branch; constructor <;> linarith)⟩

end
end LiYau.Envelope
