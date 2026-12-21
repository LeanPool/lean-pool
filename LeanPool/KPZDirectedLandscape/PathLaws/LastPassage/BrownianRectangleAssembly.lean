/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleVerticalCut

/-! # Brownian rectangle assembly -/

@[expose] public section

namespace PathLaws.DL

private theorem rectangle_cut_cover {n : ℕ} (k : Fin (n + 1))
    (T : ℝ) (hT : 0 ≤ T) (γ : StationaryOCY.closedSimplex (n - k.val)) :
    StationaryOCY.jump γ.val (Fin.last (n - k.val)) ≤ T ∨
      ∃ q : {q : Fin (n + 1) // k ≤ q ∧ q < Fin.last n},
        γ ∈ verticalCut k q.val q.property.1 q.property.2 T := by
  classical
  by_cases hlast : StationaryOCY.jump γ.val (Fin.last (n - k.val)) ≤ T
  · exact Or.inl hlast
  · right
    -- Take the first extended jump strictly above T, including its bound.
    have hex : ∃ j : ℕ, ∃ hj : j < n - k.val + 1,
        T < StationaryOCY.jump γ.val ⟨j, hj⟩ :=
      ⟨n - k.val, by omega, lt_of_not_ge hlast⟩
    obtain ⟨hj, hcross⟩ := Nat.find_spec hex
    have hnonzero : Nat.find hex ≠ 0 := by
      intro hz
      have he : (⟨Nat.find hex, hj⟩ : Fin (n - k.val + 1)) = 0 := Fin.ext hz
      rw [he, StationaryOCY.jump_zero] at hcross
      exact (not_lt_of_ge hT) hcross
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hnonzero
    have hrbound : r < n - k.val := by omega
    -- Minimality places the preceding jump weakly below T.
    have hprev : StationaryOCY.jump γ.val ⟨r, by omega⟩ ≤ T := by
      by_contra h
      exact Nat.find_min hex (show r < Nat.find hex by omega)
        ⟨by omega, lt_of_not_ge h⟩
    let q : Fin (n + 1) := ⟨k.val + r, by omega⟩
    have hkq : k ≤ q := by change k.val ≤ k.val + r; omega
    have hqn : q < Fin.last n := by change k.val + r < n; omega
    refine ⟨⟨q, hkq, hqn⟩, ?_⟩
    change StationaryOCY.jump γ.val ⟨q.val - k.val, _⟩ ≤ T ∧
      T ≤ StationaryOCY.jump γ.val ⟨q.val - k.val + 1, _⟩
    have hleft : q.val - k.val = r := by dsimp only [q]; omega
    constructor
    · simpa only [hleft] using hprev
    · have he : (⟨q.val - k.val + 1, by omega⟩ : Fin (n - k.val + 1)) =
          ⟨Nat.find hex, hj⟩ := by
        apply Fin.ext
        change q.val - k.val + 1 = Nat.find hex
        omega
      rw [he]
      exact hcross.le

/-- The rate-one KH value is the maximum of the horizontal rectangle value and
all eligible vertical rectangle values (eq:BDPstatcoupling). The inserted
horizontal value also covers the terminal row, where no vertical cut exists.
For the full rectangle `k = 0`, forward row `j` is KH row `q = n - j`. -/
theorem rectangle_sSup {n : ℕ} (M : StationaryOCY.LastPassageModel n)
    (k : Fin (n + 1)) (T : ℝ) (hT : 0 ≤ T) :
    T + StationaryOCY.L M (-T) k - M.val (Fin.last n) 0 =
      sSup (insert (lastPassage (horizontalProfiles M.val k) (horizontalInterval T hT))
        (Set.range (fun q : {q : Fin (n + 1) // k ≤ q ∧ q < Fin.last n} =>
          StationaryOCY.L M 0 q.val - M.val (Fin.last n) 0 +
            lastPassage (verticalProfiles M.val k q.val q.property.1)
              (horizontalInterval T hT)))) := by
  classical
  let f := fun γ : StationaryOCY.closedSimplex (n - k.val) =>
    T + StationaryOCY.lastPassageEnergy M.val (-T) k γ - M.val (Fin.last n) 0
  let H := {γ : StationaryOCY.closedSimplex (n - k.val) |
    StationaryOCY.jump γ.val (Fin.last (n - k.val)) ≤ T}
  let V := fun q : {q : Fin (n + 1) // k ≤ q ∧ q < Fin.last n} =>
    verticalCut k q.val q.property.1 q.property.2 T
  let C := insert (sSup (f '' H)) (Set.range (fun q => sSup (f '' V q)))
  let γ₀ : StationaryOCY.closedSimplex (n - k.val) :=
    ⟨fun _ => 0, vertical_mem_closedSimplex _ (fun _ => le_rfl) (fun _ _ _ => le_rfl)⟩
  -- The zero tuple makes the full energy range and horizontal image nonempty.
  have hzero (i : Fin (n - k.val + 1)) : StationaryOCY.jump γ₀.val i = 0 := by
    refine Fin.cases (StationaryOCY.jump_zero _) (fun j => ?_) i
    rw [StationaryOCY.jump_succ]
  have hH : H.Nonempty := ⟨γ₀, by change StationaryOCY.jump γ₀.val _ ≤ T; rw [hzero]; exact hT⟩
  have hfull : (Set.range f).Nonempty := ⟨f γ₀, Set.mem_range_self γ₀⟩
  have hupper (γ : StationaryOCY.closedSimplex (n - k.val)) :
      f γ ≤ T + StationaryOCY.L M (-T) k - M.val (Fin.last n) 0 := by
    have he := le_csSup (M.property (-T) k) (Set.mem_range_self γ)
    change StationaryOCY.lastPassageEnergy M.val (-T) k γ ≤ StationaryOCY.L M (-T) k at he
    dsimp only [f]
    linarith only [he]
  have hb : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨γ, rfl⟩; exact hupper γ⟩
  -- Translate upper bounds in both directions; the stationary value stays a supremum.
  have hnormalized : sSup (Set.range f) =
      T + StationaryOCY.L M (-T) k - M.val (Fin.last n) 0 := by
    apply le_antisymm
    · exact csSup_le hfull (by rintro _ ⟨γ, rfl⟩; exact hupper γ)
    · have hL : StationaryOCY.L M (-T) k ≤
          sSup (Set.range f) - T + M.val (Fin.last n) 0 := by
        apply csSup_le ⟨_, Set.mem_range_self γ₀⟩
        rintro _ ⟨γ, rfl⟩
        have he := le_csSup hb (Set.mem_range_self γ)
        dsimp only [f] at he
        linarith only [he]
      linarith only [hL]
  -- The constant T tuple belongs to every eligible closed vertical cut.
  let γT : StationaryOCY.closedSimplex (n - k.val) :=
    ⟨fun _ => T, vertical_mem_closedSimplex _ (fun _ => hT) (fun _ _ _ => le_rfl)⟩
  have hconst (i : Fin (n - k.val + 1)) :
      StationaryOCY.jump γT.val i = if i.val = 0 then 0 else T := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [StationaryOCY.jump_zero, Fin.val_zero, ite_true]
    · rw [StationaryOCY.jump_succ]
      change T = if j.val + 1 = 0 then 0 else T
      rw [ite_eq_right (by omega)]
  have hV (q : {q : Fin (n + 1) // k ≤ q ∧ q < Fin.last n}) : (V q).Nonempty := by
    refine ⟨γT, ?_⟩
    change StationaryOCY.jump γT.val _ ≤ T ∧ T ≤ StationaryOCY.jump γT.val _
    rw [hconst, hconst]
    constructor
    · split_ifs
      · exact hT
      · exact le_rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, le_refl]
  have hsubset (S : Set (StationaryOCY.closedSimplex (n - k.val))) :
      f '' S ⊆ Set.range f := by rintro _ ⟨γ, _, rfl⟩; exact Set.mem_range_self γ
  have hHle : sSup (f '' H) ≤ sSup (Set.range f) :=
    csSup_le_csSup hb (hH.image f) (hsubset H)
  have hVle (q : {q : Fin (n + 1) // k ≤ q ∧ q < Fin.last n}) :
      sSup (f '' V q) ≤ sSup (Set.range f) :=
    csSup_le_csSup hb ((hV q).image f) (hsubset (V q))
  -- Every candidate is bounded by the full supremum, including the singleton case.
  have hC : C.Nonempty := ⟨_, Set.mem_insert _ _⟩
  have hCle : ∀ z ∈ C, z ≤ sSup (Set.range f) := by
    intro z hz
    rcases hz with rfl | ⟨q, rfl⟩
    · exact hHle
    · exact hVle q
  have hbC : BddAbove C := ⟨_, hCle⟩
  have hassembly : sSup (Set.range f) = sSup C := by
    apply le_antisymm
    · apply csSup_le hfull
      rintro _ ⟨γ, rfl⟩
      -- The least-crossing cover places each full energy in a branch image.
      rcases rectangle_cut_cover k T hT γ with hh | ⟨q, hq⟩
      · have he : f γ ≤ sSup (f '' H) :=
          le_csSup (hb.mono (hsubset H)) ⟨γ, hh, rfl⟩
        exact he.trans (le_csSup hbC (Set.mem_insert _ _))
      · have he : f γ ≤ sSup (f '' V q) :=
          le_csSup (hb.mono (hsubset (V q))) ⟨γ, hq, rfl⟩
        exact he.trans (le_csSup hbC (Set.mem_insert_of_mem _ (Set.mem_range_self q)))
    · exact csSup_le hC hCle
  -- Substitute the two accepted branch identities as proof terms.
  have hhorizontal := horizontal_sSup M k T hT
  have hvertical (q : {q : Fin (n + 1) // k ≤ q ∧ q < Fin.last n}) :=
    vertical_sSup M k q.val q.property.1 q.property.2 T hT
  rw [← hnormalized, hassembly]
  change sSup (insert (sSup (f '' H)) (Set.range (fun q => sSup (f '' V q)))) = _
  dsimp only [f, H, V] at *
  simp_rw [hhorizontal, hvertical]

end PathLaws.DL

end
