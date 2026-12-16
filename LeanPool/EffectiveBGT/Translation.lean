/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Subgroup

/-! # Translation in the approximate-group development -/

@[expose] public section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
variable (h : L.Covered K A)

theorem letter {x : G} (hx : x ∈ A) (h : L.Covered K A) :
    x ∈ L.power A 1 := by
  obtain ⟨z, p⟩ := L.shorter h [x] (by simp) (by simp [hx])
  exact ⟨[x], ⟨rfl, by simp [hx]⟩, p.single L ▸ p⟩

include h

theorem join {m n : ℕ} {x y : G}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (len : m + n ≤ 200) :
    ∃ z ∈ L.power A (m + n), L.mul x y z := by
  obtain ⟨a, ⟨ha, ma⟩, pa⟩ := hx
  obtain ⟨b, ⟨hb, mb⟩, pb⟩ := hy
  have mem : ∀ t ∈ a ++ b, t ∈ A := by
    intro t ht
    exact (List.mem_append.mp ht).elim (ma t) (mb t)
  have l : (a ++ b).length = m + n := by rw [List.length_append, ha, hb]
  obtain ⟨z, p⟩ := L.shorter h _ (l ▸ len : (a ++ b).length ≤ 200) mem
  obtain ⟨u, v, pu, pv, t⟩ := p.cut L a b rfl
  rw [pu.unique L pa, pv.unique L pb] at t
  exact ⟨z, ⟨a ++ b, ⟨l, mem⟩, p⟩, t⟩

theorem joined {m n : ℕ} {x y z : G}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (len : m + n ≤ 200)
    (p : L.mul x y z) : z ∈ L.power A (m + n) := by
  obtain ⟨u, hu, t⟩ := join h hx hy len
  rwa [L.unique p t]

theorem shift_undo {n : ℕ} {s x y : G} (hs : s ∈ A)
    (hx : x ∈ L.power A n) (len : 1 + (1 + n) ≤ 200)
    (p : L.mul (L.inv s) x y) : L.mul s y x := by
  have hy := joined h (letter (h.1.2 s hs) h) hx (by omega) p
  obtain ⟨z, _, q⟩ := join h (letter hs h) hy len
  rwa [L.assoc (L.rightInv s) p (L.left x) q]

theorem shift_cancel {n : ℕ} {s x y : G} (hs : s ∈ A)
    (hx : x ∈ L.power A n) (len : 1 + (1 + n) ≤ 200)
    (p : L.mul s x y) : L.mul (L.inv s) y x := by
  have hy := joined h (letter hs h) hx (by omega) p
  obtain ⟨z, _, q⟩ := join h (letter (h.1.2 s hs) h) hy len
  rwa [L.assoc (L.leftInv s) p (L.left x) q]

/-- Nonzero entries of the untruncated right-step kernel J. -/
def Edge (M : Local G) (B : Finset G) (x y : G) : Prop :=
  ∃ b ∈ B, M.mul x b y

/-- Entrywise R J L_s = (L_{s⁻¹})* J R*. No translation on the
outer boundary of the 60-fold domain is used. -/
theorem restricted_shift {s x y sx sy : G} (hs : s ∈ A)
    (hx : x ∈ L.power A 54) (hy : y ∈ L.power A 54)
    (px : L.mul (L.inv s) x sx) (py : L.mul s y sy) :
    L.Edge A x sy ↔ L.Edge A sx y := by
  have hsi := letter (h.1.2 s hs) h
  have hsx := joined h hsi hx (by decide) px
  constructor
  · rintro ⟨b, hb, t⟩
    obtain ⟨z, _, p⟩ := join h hsx (letter hb h) (by decide)
    have eq := L.assoc px t p (shift_cancel h hs hy (by decide) py)
    exact ⟨b, hb, eq ▸ p⟩
  · rintro ⟨b, hb, t⟩
    obtain ⟨z, _, p⟩ := join h hx (letter hb h) (by decide)
    have eq := L.assoc (shift_undo h hs hx (by decide) px) t p py
    exact ⟨b, hb, eq ▸ p⟩

end BGT.Local

namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}

theorem inverse_of_left {x y : G} (m : L.mul y x L.e) : L.inv x = y :=
  L.assoc m (L.rightInv x) (L.left _) (L.right _)

variable (h : L.Covered K A)
include h

theorem inverse_power {n : ℕ} {x : G} (hx : x ∈ L.power A n) (l : n ≤ 100) :
    L.inv x ∈ L.power A n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w, ⟨len, _⟩, p⟩ := hx
    have e := List.eq_nil_of_length_eq_zero len
    subst w
    rw [p.nil L, inverse_of_left (L.left L.e)]
    exact ⟨[], ⟨rfl, by simp⟩, p.nil L ▸ p⟩
  | succ n ih =>
    obtain ⟨w, ⟨len, mem⟩, p⟩ := hx
    cases w with
    | nil => simp at len
    | cons a w =>
      have ha := mem a (by simp)
      obtain ⟨b, y, pb, py, m⟩ := p.cut L [a] w rfl
      rw [pb.single L] at m
      have hy : y ∈ L.power A n :=
        ⟨w, ⟨by simpa using len, fun u hu => mem u (by simp [hu])⟩, py⟩
      have hi := ih hy (by omega)
      obtain ⟨z, hz, q⟩ := join h hi (letter (h.1.2 a ha) h) (by omega)
      obtain ⟨u, _, t⟩ := join h hz (letter ha h) (by omega)
      have e := L.assoc q (L.leftInv a) t (L.right _)
      subst u
      have xx := joined h (letter ha h) hy (by omega) m
      obtain ⟨v, _, r⟩ := join h hz xx (by omega)
      have f := L.assoc t m (L.leftInv y) r
      subst v
      rwa [inverse_of_left r]

theorem edge_formula {x y : G} {m n : ℕ}
    (hx : x ∈ L.power A m) (hy : y ∈ L.power A n) (l : m ≤ 99) (k : n ≤ 100) :
    L.Edge A x y ↔ ∃ b ∈ A, L.mul (L.inv x) y b := by
  constructor
  · rintro ⟨b, hb, p⟩
    obtain ⟨z, _, q⟩ := join h (inverse_power h hx (by omega)) hy (by omega)
    exact ⟨b, hb, (L.assoc (L.leftInv x) p (L.left b) q).symm ▸ q⟩
  · rintro ⟨b, hb, p⟩
    obtain ⟨z, _, q⟩ := join h hx (letter hb h) (by omega)
    exact ⟨b, hb, (L.assoc (L.rightInv x) p (L.left y) q).symm ▸ q⟩

theorem kernel_identity {s x y sx sy : G} (hs : s ∈ A)
    (hx : x ∈ L.power A 54) (hy : y ∈ L.power A 54)
    (px : L.mul (L.inv s) x sx) (py : L.mul s y sy) :
    (∃ b ∈ A, L.mul (L.inv x) sy b) ↔ (∃ b ∈ A, L.mul (L.inv sx) y b) := by
  have hsx := joined h (letter (h.1.2 s hs) h) hx (by decide) px
  have hsy := joined h (letter hs h) hy (by decide) py
  rw [← edge_formula h hx hsy (by decide) (by decide),
      ← edge_formula h hsx hy (by decide) (by decide)]
  exact restricted_shift h hs hx hy px py

end BGT.Local
