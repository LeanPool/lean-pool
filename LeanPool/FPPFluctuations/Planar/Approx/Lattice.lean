/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Defs
import Mathlib.Data.Nat.Find

/-!
# Lattice walks and first exits

A route from an arm's seed towards an obstacle gives an adjacent pair at the first
hit. The arm is the component of the seed after removing both obstacles and
restricting to the box.
-/

@[expose] public section

namespace FPPFluctuations.Planar

open Set

/-- A nearest-neighbour lattice walk within a set, with specified endpoints. -/
def ApproxWalk (S : Set (ℤ × ℤ)) (x y : ℤ × ℤ) : Prop :=
  ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = x ∧ f n = y ∧
    (∀ i ≤ n, f i ∈ S) ∧ ∀ i < n, LatAdj (f i) (f (i + 1))

theorem approxLatAdj_symm {x y : ℤ × ℤ} (h : LatAdj x y) : LatAdj y x := by
  simpa only [LatAdj, abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2] using h

theorem ApproxWalk.refl {S : Set (ℤ × ℤ)} {x : ℤ × ℤ} (hx : x ∈ S) :
    ApproxWalk S x x :=
  ⟨0, fun _ => x, rfl, rfl, fun _ _ => hx, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem ApproxWalk.single {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : LatAdj x y) : ApproxWalk S x y := by
  refine ⟨1, fun i => if i = 0 then x else y, by simp, by simp, ?_, ?_⟩
  · intro i _
    dsimp only
    split <;> assumption
  · intro i hi
    have : i = 0 := by omega
    simpa [this] using hxy

theorem ApproxWalk.symm {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (h : ApproxWalk S x y) : ApproxWalk S y x := by
  obtain ⟨n, f, h0, hn, hS, hstep⟩ := h
  refine ⟨n, fun i => f (n - i), by simpa using hn, by simpa using h0, ?_, ?_⟩
  · intro i _
    exact hS _ (Nat.sub_le ..)
  · intro i hi
    have he : n - (i + 1) + 1 = n - i := by omega
    apply approxLatAdj_symm
    simpa only [he] using hstep (n - (i + 1)) (by omega)

theorem ApproxWalk.trans {S : Set (ℤ × ℤ)} {x y z : ℤ × ℤ}
    (hxy : ApproxWalk S x y) (hyz : ApproxWalk S y z) : ApproxWalk S x z := by
  obtain ⟨m, f, hf0, hfm, hf, hfstep⟩ := hxy
  obtain ⟨n, g, hg0, hgn, hg, hgstep⟩ := hyz
  refine ⟨m + n, fun i => if i < m then f i else g (i - m), ?_, ?_, ?_, ?_⟩
  · by_cases hm : 0 < m
    · simp [hm, hf0]
    · have hzero : m = 0 := by omega
      simp only [hm, ↓reduceIte, Nat.zero_sub, hg0]
      exact hfm.symm.trans (hzero ▸ hf0)
  · have hh : ¬ m + n < m := by omega
    simp [hh, hgn]
  · intro i hi
    dsimp only
    split
    · exact hf _ (by omega)
    · exact hg _ (by omega)
  · intro i hi
    by_cases hlt : i < m
    · by_cases hnext : i + 1 < m
      · simpa only [hlt, hnext, ↓reduceIte] using hfstep i hlt
      · have he : i + 1 = m := by omega
        simpa [hlt, he, hg0, hfm] using hfstep i hlt
    · have hnext : ¬ i + 1 < m := by omega
      have hsub : i + 1 - m = (i - m) + 1 := by omega
      simpa only [hlt, hnext, ↓reduceIte, hsub] using hgstep (i - m) (by omega)

theorem ApproxWalk.mono {S T : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (h : ApproxWalk S x y) (hST : S ⊆ T) : ApproxWalk T x y := by
  obtain ⟨n, f, h0, hn, hS, hstep⟩ := h
  exact ⟨n, f, h0, hn, fun i hi => hST (hS i hi), hstep⟩

private theorem walk_component {S : Set (ℤ × ℤ)} {s : ℤ × ℤ} :
    LatConnected {x | ApproxWalk S s x} := by
  intro x hx y hy
  change ApproxWalk S s x at hx
  change ApproxWalk S s y at hy
  obtain ⟨n, f, h0, hn, hS, hstep⟩ := hx.symm.trans hy
  refine ⟨n, f, h0, hn, ?_, hstep⟩
  intro i hi
  exact hx.trans ⟨i, f, h0, rfl, fun j hj => hS j (hj.trans hi),
    fun j hj => hstep j (hj.trans_le hi)⟩

private theorem walk_endpoint {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (h : ApproxWalk S x y) : y ∈ S := by
  obtain ⟨n, f, _, hn, hS, _⟩ := h
  exact hn ▸ hS n le_rfl

private theorem walk_first_exit {S G : Set (ℤ × ℤ)} {s t : ℤ × ℤ}
    (h : ApproxWalk S s t) (hs : s ∈ G) (ht : t ∉ G) :
    ∃ x, ApproxWalk G s x ∧ ∃ y ∈ S, y ∉ G ∧ LatAdj x y := by
  classical
  obtain ⟨n, f, h0, hn, hS, hstep⟩ := h
  have hex : ∃ k, f k ∉ G := ⟨n, hn ▸ ht⟩
  let k := Nat.find hex
  have hkn : k ≤ n := Nat.find_min' hex (hn ▸ ht)
  have hkpos : 0 < k := by
    refine Nat.pos_of_ne_zero fun he => ?_
    have hkbad : f k ∉ G := Nat.find_spec hex
    exact hkbad (by rwa [he, h0])
  have hk : k - 1 + 1 = k := by omega
  refine ⟨f (k - 1), ⟨k - 1, f, h0, rfl, ?_, ?_⟩, f k, hS _ hkn,
    Nat.find_spec hex, ?_⟩
  · intro j hj
    by_contra hbad
    exact (Nat.not_lt_of_ge (Nat.find_min' hex hbad)) (by omega)
  · intro j hj
    exact hstep j (by omega)
  · simpa only [hk] using hstep (k - 1) (by omega)

private theorem inner_step {N : ℤ} {x y : ℤ × ℤ} (hx : x ∈ LatBox (N - 1))
    (hxy : LatAdj x y) : y ∈ LatBox N := by
  change |x.1| ≤ N - 1 ∧ |x.2| ≤ N - 1 at hx
  change |x.1 - y.1| + |x.2 - y.2| = 1 at hxy
  change |y.1| ≤ N ∧ |y.2| ≤ N
  have h1 := abs_nonneg (x.1 - y.1)
  have h2 := abs_nonneg (x.2 - y.2)
  have ht1 := abs_sub_le y.1 x.1 0
  have ht2 := abs_sub_le y.2 x.2 0
  rw [sub_zero, sub_zero, abs_sub_comm y.1 x.1] at ht1
  rw [sub_zero, sub_zero, abs_sub_comm y.2 x.2] at ht2
  obtain ⟨hx1, hx2⟩ := hx
  exact ⟨by omega, by omega⟩

/-- Assemble the three lattice arms by following three routes from each seed and taking
the first hit of either obstacle or the first exit from the box. -/
theorem approx_lattice_of_routes (hlat : LatticeNoThreeArms)
    {N : ℤ} {B₁ B₂ : Set (ℤ × ℤ)} (hB₁ : LatConnected B₁) (hB₂ : LatConnected B₂)
    (hI₁ : B₁ ⊆ LatBox (N - 1)) (hI₂ : B₂ ⊆ LatBox (N - 1)) (hBB : Disjoint B₁ B₂)
    {A P Q O : Fin 3 → Set (ℤ × ℤ)} (hAA : Pairwise fun i j => Disjoint (A i) (A j))
    (hP : ∀ i, P i ⊆ A i) (hQ : ∀ i, Q i ⊆ A i) (hO : ∀ i, O i ⊆ A i)
    (hPI : ∀ i, P i ⊆ LatBox N) (hQI : ∀ i, Q i ⊆ LatBox N)
    (hPB : ∀ i, Disjoint (P i) B₂) (hQB : ∀ i, Disjoint (Q i) B₁)
    (hOB : ∀ i, Disjoint (O i) (B₁ ∪ B₂))
    {s p q o : Fin 3 → ℤ × ℤ}
    (hp : ∀ i, ApproxWalk (P i) (s i) (p i)) (hpB : ∀ i, p i ∈ B₁)
    (hq : ∀ i, ApproxWalk (Q i) (s i) (q i)) (hqB : ∀ i, q i ∈ B₂)
    (ho : ∀ i, ApproxWalk (O i) (s i) (o i)) (hoI : ∀ i, o i ∉ LatBox N) : False := by
  let G (i : Fin 3) := SDiff.sdiff (A i ∩ LatBox N) (B₁ ∪ B₂)
  let K (i : Fin 3) : Set (ℤ × ℤ) := {x | ApproxWalk (G i) (s i) x}
  have hKG (i : Fin 3) : K i ⊆ G i := fun _ hx => walk_endpoint hx
  have hs (i : Fin 3) : s i ∈ G i := by
    have start {S : Set (ℤ × ℤ)} {t : ℤ × ℤ} (h : ApproxWalk S (s i) t) : s i ∈ S :=
      walk_endpoint h.symm
    exact ⟨⟨hP i (start (hp i)), hPI i (start (hp i))⟩,
      (disjoint_left.mp (hOB i)) (start (ho i))⟩
  refine hlat N B₁ B₂ K hB₁ hB₂ hI₁ hI₂ hBB (fun _ => walk_component)
    (fun i _ hx => (hKG i hx).1.2) ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    exact (hAA hij).mono (fun _ hx => (hKG i hx).1.1) (fun _ hx => (hKG j hx).1.1)
  · intro i
    exact disjoint_left.mpr fun _ hx => (hKG i hx).2
  · intro i
    obtain ⟨x, hx, y, hy, hyG, hxy⟩ :=
      walk_first_exit (hp i) (hs i) (fun h => h.2 (Or.inl (hpB i)))
    refine ⟨x, hx, y, ?_, hxy⟩
    by_contra hy₁
    exact hyG ⟨⟨hP i hy, hPI i hy⟩, fun h => h.elim hy₁ (disjoint_left.mp (hPB i) hy)⟩
  · intro i
    obtain ⟨x, hx, y, hy, hyG, hxy⟩ :=
      walk_first_exit (hq i) (hs i) (fun h => h.2 (Or.inr (hqB i)))
    refine ⟨x, hx, y, ?_, hxy⟩
    by_contra hy₂
    exact hyG ⟨⟨hQ i hy, hQI i hy⟩, fun h => h.elim (disjoint_left.mp (hQB i) hy) hy₂⟩
  · intro i
    obtain ⟨x, hx, y, hy, hyG, hxy⟩ :=
      walk_first_exit (ho i) (hs i) (fun h => hoI i h.1.2)
    exact ⟨x, hx, fun hxI =>
      hyG ⟨⟨hO i hy, inner_step hxI hxy⟩, disjoint_left.mp (hOB i) hy⟩⟩

end FPPFluctuations.Planar
