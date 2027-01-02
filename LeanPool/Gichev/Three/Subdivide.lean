/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Mesh
public import LeanPool.Gichev.Three.Label

/-!
# Arbitrarily fine subdivisions and the antipodal obstruction
-/

@[expose] public section

noncomputable section
namespace OddZero
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- The vertices lie in a subset of `U` closed under finite nonempty averages. -/
def Region (U : X → Prop) (l : List X) :=
  ∃ P : X → Prop, ClosedAvg P ∧ (∀ x, P x → U x) ∧ (∀ x ∈ l, P x)
lemma smaller {U : X → Prop} {l s : List X} (h : Region U l) (hs : s ⊆ l) :
    Region U s := by
  obtain ⟨P, hP, hU, hp⟩ := h
  exact ⟨P, hP, hU, fun x hx => hp _ (hs hx)⟩
lemma region_in {U : X → Prop} {l : List X} (h : Region U l) (x) (hx : x ∈ l) : U x := by
  obtain ⟨P, _, hU, hp⟩ := h
  exact hU _ (hp x hx)

lemma lift_step {U : X → Prop} {f : ℕ → Co X} (h : Tower (Region U) f)
    (bound : ∀ x, U x → ‖x‖ ≤ 1) :
    Tower (Region U) (fun n => sd avg n (f n)) := by
  refine ⟨by simpa using h.start, ?_⟩
  intro n l len hl
  have H (x) (hx : x ∈ l) := bound x (region_in hl x hx)
  have fine : Fine l 2 := by
    intro x hx y hy
    rw [dist_eq_norm]
    linarith [H x hx, H y hy, norm_sub_le x y]
  change sd avg (n + 1) (f (n + 1)) l + sd avg (n + 1) (f (n + 1)) (l.map Neg.neg) =
    δ (sd avg n (f n)) l
  rw [sdmap _ _ avg_odd, ←sdδ, ←congrFun (sdadd _ _ _ _) l]
  let g : Co X := fun s => f (n + 1) s + f (n + 1) (flipL s)
  have hz : sd avg (n + 1) (fun s => g s + δ (f n) s) l = 0 := by
    by_contra hb
    rw [← len] at hb
    obtain ⟨s, hs, hle, _, hp⟩ := small (le_refl _) (by norm_num) fine hb
    obtain ⟨P, hP, hU, hx⟩ := hl
    have hh : g s = δ (f n) s := h.descend n s (hle.trans len) ⟨P, hP, hU, hp _ hP hx⟩
    exact hs (by rw [hh, twice])
  rw [sdadd] at hz
  change sd avg (n + 1) g l + sd avg (n + 1) (δ (f n)) l = 0 at hz
  have hh := congrArg (· + sd avg (n + 1) (δ (f n)) l) hz
  rw [add_assoc, twice, add_zero, zero_add] at hh
  exact hh

/-- Apply barycentric subdivision repeatedly to each cochain in the sequence. -/
def refineN (f : ℕ → Co X) : ℕ → ℕ → Co X
  | 0 => f
  | k + 1 => fun n => sd avg n (refineN f k n)

lemma finemesh {U : X → Prop} (bound : ∀ x, U x → ‖x‖ ≤ 1)
    {f : ℕ → Co X} (h : Tower (Region U) f)
    (l : List X) (hl : ∀ s, Signed l s → Region U s) (k : ℕ) :
    ∃ s, Region U s ∧ s.length = l.length ∧ Fine s (2 * (shrink l.length) ^ k) ∧
      f l.length s ≠ 0 := by
  have th (i : ℕ) : Tower (Region U) (refineN f i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact lift_step ih bound
  have step' (i : ℕ) (t : List X) (ht : Region U t) (hL : t.length = l.length)
      (r : ℝ) (hr : 0 ≤ r) (htf : Fine t r) (hne : refineN f i l.length t ≠ 0) :
      ∃ s, Region U s ∧ s.length = l.length ∧ Fine s (r * shrink l.length ^ i) ∧
      f l.length s ≠ 0 := by
    induction i generalizing t r with
    | zero => exact ⟨_, ht, hL, by simpa using htf, hne⟩
    | succ i ih =>
      change sd avg l.length (refineN f i l.length) t ≠ 0 at hne
      rw [←hL] at hne
      obtain ⟨s, hs, hle, hsf, hp⟩ := small hL.le hr htf hne
      obtain ⟨P, hP, hU, hx⟩ := ht
      rw [hL] at hs
      rw [pow_succ', ←mul_assoc]
      exact ih s ⟨P, hP, hU, hp P hP hx⟩ (hle.trans hL) _ (by unfold shrink;positivity) hsf hs
  obtain ⟨t, ht, hn⟩ := extract (show cross l (refineN f k l.length) ≠ 0 by
    rw [parity (th k) l hl (fun H a => smaller H a)];decide)
  apply step' k t (hl _ ht) ht.size _ (by norm_num) _ hn
  intro x hx y hy
  rw [dist_eq_norm]
  linarith [bound _ (region_in (hl _ ht) x hx), bound _ (region_in (hl _ ht) y hy), norm_sub_le x y]

theorem obstruction {U : X → Prop} (bound : ∀ x, U x → ‖x‖ ≤ 1)
    (l : List X) (hl : ∀ s, Signed l s → Region U s)
    (hnon : 0 < l.length) (p : Paint X) (hp : p.OddOn U)
    (hRank : ∀ x, U x → p.rank x + 1 < l.length)
    {d : ℝ} (hd : 0 < d)
    (unif : ∀ x, U x → ∀ y, U y → dist x y < d → p.rank x = p.rank y → p.plus x = p.plus y) :
    False := by
  have hf : Tower (Region U) p.flag := ⟨rfl, fun n a hn h =>
    p.descent hp n a hn (region_in h)⟩
  have hr : shrink l.length < 1 := by
    unfold shrink
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hd) hr
  obtain ⟨s, hs, hL, fine, hne⟩ := finemesh bound hf l hl k
  cases he : l.length with
  | zero =>
    omega
  | succ n =>
    rw [he] at hne
    obtain ⟨x, hx, _, hb⟩ := p.lower (hL.trans he) hne (fun x hx y hy =>
      unif x (region_in hs _ hx) y (region_in hs _ hy)
        ((fine x hx y hy).trans_lt (by linarith)))
    have := hRank x (region_in hs x hx)
    omega
end OddZero
