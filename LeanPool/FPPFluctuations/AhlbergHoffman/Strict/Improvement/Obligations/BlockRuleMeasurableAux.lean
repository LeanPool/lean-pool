/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleMeasurableAuxBasic

/-!
# Helpers for `blockRule_measurable`: measurability of a rule of the shared description

Source: Part V, Definition 3.2 and Sections 3.2 and 4.3.

`measurable_rule_of_data`: let `Tc m` (the selected end of the block `m`) and `bc m` (its block
walk, valued in the
countable discrete type `Option AnyWalk`) be measurable maps of a measurable space `Ω`, and let `Rw
: Ω → ParametrizedWalk`
satisfy, at every `x`, the shared description (with the datum `(k, idx, W, T, θ, good)`). Then `x ↦
(Rw x).1` is measurable.

Proof. The used block `W m` and its clock `θ m y` are functions of the countably valued measurable
triple
`(Tc m, Tc (m+1), bc m)` (`blockPick`), hence measurable; the label offsets `idx m` are measurable
by induction on `m`
(the increments are functions of two used blocks); each block has length at least `1`, so every
integer lies in exactly
one cell `[idx m, idx (m+1))` (`exists_cell`). On the measurable cell `m` the unshifted vertex at a
fixed label and the
unshifted clock at a fixed parameter are given by a function of the discrete key `(idx m, W (m-1), W
m)` and of the
measurable maps `Tc m`, `θ m y` (`measurable_of_cover`). The normalization `k` of the labels is
characterized by the
clock at two unshifted parameters (`F (-κ-1) < 0 ≤ F (-κ)`), hence is measurable. Finally the vertex
at a label and the clock
at a parameter are the unshifted ones at the shifted arguments, selected by the countably valued
`k`; measurability into
`C(ℝ, ℝ)` is the evaluation criterion `ContinuousMap.measurable_iff_eval`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux

namespace AhlbergHoffman.Strict.Improvement.BlockRuleMeasurableAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The vertex at the unshifted label `s` in the cell with offset `c` between the used blocks `w₁`
and `w₂`.
-/
def vertexAt (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (s : ℤ) (p : ℤ × AnyWalk × AnyWalk) : ℤ × ℤ :=
  if (s - p.1).toNat ≤ (conn p.2.1.finish p.2.2.start).length then
    (conn p.2.1.finish p.2.2.start).getVert (s - p.1).toNat
  else p.2.2.2.2.getVert ((s - p.1).toNat - (conn p.2.1.finish p.2.2.start).length)

/-- A rule of the shared description is measurable, given measurable selected ends and block walks.
-/
theorem measurable_rule_of_data
    (Dr : ℝ) (conn : ∀ a b : ℤ × ℤ, grid.Walk a b)
    (blk : ℤ → AnyWalk) (hblk : ∀ m : ℤ, 1 ≤ (blk m).length)
    (Gd : ℤ → ℤ → AnyWalk → Prop) (hGd : ∀ t u w, Gd t u w → 1 ≤ w.length)
    (clk : ℤ → ℤ → AnyWalk → ℝ → ℝ)
    (Tc : ℤ → Ω → ℤ) (hTc : ∀ m, Measurable (Tc m))
    (bc : ℤ → Ω → Option AnyWalk) (hbc : ∀ m, Measurable (bc m))
    (Rw : Ω → ParametrizedWalk)
    (hRw : ∀ x : Ω, ∃ (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ)
        (good : ℤ → AnyWalk → Prop),
      idx 0 = 0 ∧ (∀ m, T m = Tc m x) ∧
      (∀ (m : ℤ) (w : AnyWalk), good m w ↔ Gd (T m) (T (m + 1)) w) ∧
      (∀ (m : ℤ) (w : AnyWalk), bc m x = some w → good m w →
        W m = w ∧ θ m = clk (T m) (T (m + 1)) w) ∧
      (∀ m : ℤ, (¬ ∃ w : AnyWalk, bc m x = some w ∧ good m w) →
        W m = blk m ∧ ∀ y : ℝ, θ m y =
          (T m : ℝ) + ((T (m + 1) : ℝ) - (T m : ℝ)) * (y / ((blk m).length : ℝ))) ∧
      (∀ m : ℤ, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) +
        ((W m).length : ℤ)) ∧
      (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
        (Rw x).1.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W m).start).getVert i) ∧
      (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
        (Rw x).1.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i : ℤ) + k) =
          (W m).2.2.getVert i) ∧
      (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length : ℝ) →
        (Rw x).1.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / Dr) ∧
      (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
        (Rw x).1.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k : ℤ) : ℝ) + y)
          =
          θ m y / Dr)) :
    Measurable (fun x => (Rw x).1) := by
  classical
  choose k idx W T θ good h0 hT hgood hWg hWn hidx hv1 hv2 hc1 hc2 using hRw
  have hkey : ∀ m, Measurable (fun x => (Tc m x, Tc (m + 1) x, bc m x)) := fun m =>
    (hTc m).prodMk ((hTc (m + 1)).prodMk (hbc m))
  -- the good-ness at the selected ends
  have hgood' : ∀ x m w, good x m w ↔ Gd (Tc m x) (Tc (m + 1) x) w := fun x m w => by
    rw [hgood x m w, hT x m, hT x (m + 1)]
  -- the used blocks and their clocks are functions of the discrete datum
  have hW : ∀ x m, W x m = blockPick Gd (fun _ _ => blk m) (fun _ _ w => w) (Tc m x) (Tc (m + 1) x)
      (bc m x) := by
    intro x m
    by_cases h : ∃ w, bc m x = some w ∧ good x m w
    · obtain ⟨w, hw, hg⟩ := h
      rw [blockPick_of_good hw ((hgood' x m w).1 hg)]
      exact (hWg x m w hw hg).1
    · rw [blockPick_of_not ?_]
      · exact (hWn x m h).1
      · rintro ⟨w, hw, hg⟩
        exact h ⟨w, hw, (hgood' x m w).2 hg⟩
  have hθ : ∀ x m y, θ x m y = blockPick Gd
      (fun t u => (t : ℝ) + ((u : ℝ) - t) * (y / ((blk m).length : ℝ)))
      (fun t u w => clk t u w y) (Tc m x) (Tc (m + 1) x) (bc m x) := by
    intro x m y
    by_cases h : ∃ w, bc m x = some w ∧ good x m w
    · obtain ⟨w, hw, hg⟩ := h
      rw [blockPick_of_good hw ((hgood' x m w).1 hg), (hWg x m w hw hg).2, hT x m, hT x (m + 1)]
    · rw [blockPick_of_not ?_]
      · rw [(hWn x m h).2 y, hT x m, hT x (m + 1)]
      · rintro ⟨w, hw, hg⟩
        exact h ⟨w, hw, (hgood' x m w).2 hg⟩
  have hWm : ∀ m, Measurable (fun x => W x m) := fun m => by
    have e : (fun x => W x m) = fun x => blockPick Gd (fun _ _ => blk m) (fun _ _ w => w)
        (Tc m x) (Tc (m + 1) x) (bc m x) := funext fun x => hW x m
    rw [e]
    exact (measurable_of_countable (fun p : ℤ × ℤ × Option AnyWalk =>
      blockPick Gd (fun _ _ => blk m) (fun _ _ w => w) p.1 p.2.1 p.2.2)).comp (hkey m)
  have hθm : ∀ m y, Measurable (fun x => θ x m y) := fun m y => by
    have e : (fun x => θ x m y) = fun x => blockPick Gd
        (fun t u => (t : ℝ) + ((u : ℝ) - t) * (y / ((blk m).length : ℝ)))
        (fun t u w => clk t u w y) (Tc m x) (Tc (m + 1) x) (bc m x) := funext fun x => hθ x m y
    rw [e]
    exact (measurable_of_countable (fun p : ℤ × ℤ × Option AnyWalk => blockPick Gd
      (fun t u => (t : ℝ) + ((u : ℝ) - t) * (y / ((blk m).length : ℝ)))
      (fun t u w => clk t u w y) p.1 p.2.1 p.2.2)).comp (hkey m)
  -- every used block has positive length, so the offsets increase strictly
  have hlen : ∀ x m, 1 ≤ (W x m).length := by
    intro x m
    by_cases h : ∃ w, bc m x = some w ∧ good x m w
    · obtain ⟨w, hw, hg⟩ := h
      rw [(hWg x m w hw hg).1]
      exact hGd _ _ _ ((hgood' x m w).1 hg)
    · rw [(hWn x m h).1]
      exact hblk m
  have hmono : ∀ x m, idx x m + 1 ≤ idx x (m + 1) := by
    intro x m
    have := hlen x m
    rw [hidx x m]
    omega
  -- the offsets are measurable
  have hstep : ∀ m, Measurable (fun x => ((conn (W x (m - 1)).finish (W x m).start).length : ℤ) +
      ((W x m).length : ℤ)) := fun m =>
    measurable_comp₂ (hWm (m - 1)) (hWm m)
      (fun w₁ w₂ => ((conn w₁.finish w₂.start).length : ℤ) + (w₂.length : ℤ))
  have hidxm : ∀ m, Measurable (fun x => idx x m) := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      have e : (fun x => idx x 0) = fun _ => (0 : ℤ) := funext h0
      rw [e]
      exact measurable_const
    | succ i ih =>
      have e : (fun x => idx x ((i : ℤ) + 1)) = fun x => idx x i +
          (((conn (W x ((i : ℤ) - 1)).finish (W x i).start).length : ℤ) + ((W x i).length : ℤ)) :=
        funext fun x => by rw [hidx x i]; ring
      rw [e]
      exact ih.add (hstep i)
    | pred i ih =>
      have e : (fun x => idx x (-(i : ℤ) - 1)) = fun x => idx x (-(i : ℤ)) -
          (((conn (W x (-(i : ℤ) - 1 - 1)).finish (W x (-(i : ℤ) - 1)).start).length : ℤ) +
            ((W x (-(i : ℤ) - 1)).length : ℤ)) := by
        funext x
        have := hidx x (-(i : ℤ) - 1)
        rw [sub_add_cancel] at this
        linarith
      rw [e]
      exact ih.sub (hstep (-(i : ℤ) - 1))
  have hcell : ∀ x (z : ℤ), ∃ m, idx x m ≤ z ∧ z < idx x (m + 1) := fun x z =>
    exists_cell (idx x) (hmono x) z
  have hSmeas : ∀ (z : ℤ) m, MeasurableSet {x | idx x m ≤ z ∧ z < idx x (m + 1)} := fun z m =>
    (measurableSet_le (hidxm m) measurable_const).inter (measurableSet_lt measurable_const (hidxm
      (m + 1)))
  have hkey' : ∀ m, Measurable (fun x => (idx x m, W x (m - 1), W x m)) := fun m =>
    (hidxm m).prodMk ((hWm (m - 1)).prodMk (hWm m))
  -- the unshifted vertex at a label
  have hV : ∀ s : ℤ, Measurable (fun x => (Rw x).1.1 (s + k x)) := by
    intro s
    refine measurable_of_cover (S := fun m => {x | idx x m ≤ s ∧ s < idx x (m + 1)}) (hSmeas s)
      (fun x => hcell x s) (G := fun m x => vertexAt conn s (idx x m, W x (m - 1), W x m))
      (fun m => (measurable_of_countable (vertexAt conn s)).comp (hkey' m)) ?_
    rintro m x ⟨h1, h2⟩
    have hi : (((s - idx x m).toNat : ℕ) : ℤ) = s - idx x m := Int.toNat_of_nonneg (by omega)
    have hx := hidx x m
    dsimp only [vertexAt]
    split_ifs with hle
    · rw [← hv1 x m _ hle]
      exact congrArg (Rw x).1.1 (by omega)
    · have hle' : (s - idx x m).toNat - (conn (W x (m - 1)).finish (W x m).start).length ≤
          (W x m).length := by omega
      rw [← hv2 x m _ hle']
      exact congrArg (Rw x).1.1 (by omega)
  -- the unshifted clock at a parameter
  have hF : ∀ u : ℝ, Measurable (fun x => (Rw x).1.2 (u + (k x : ℝ))) := by
    intro u
    refine measurable_of_cover (S := fun m => {x | idx x m ≤ ⌊u⌋ ∧ ⌊u⌋ < idx x (m + 1)}) (hSmeas
      ⌊u⌋)
      (fun x => hcell x ⌊u⌋)
      (G := fun m x => if u - ((idx x m : ℤ) : ℝ) ≤
          ((conn (W x (m - 1)).finish (W x m).start).length : ℝ) then (Tc m x : ℝ) / Dr
        else θ x m (u - ((idx x m : ℤ) : ℝ) - ((conn (W x (m - 1)).finish (W x m).start).length :
          ℝ)) / Dr)
      (fun m => ?_) ?_
    · have := copyMeasurable_select (hkey' m) (F := fun p x => if u - ((p.1 : ℤ) : ℝ) ≤
          ((conn p.2.1.finish p.2.2.start).length : ℝ) then (Tc m x : ℝ) / Dr
        else θ x m (u - ((p.1 : ℤ) : ℝ) - ((conn p.2.1.finish p.2.2.start).length : ℝ)) / Dr) (fun
          p => by
          split_ifs
          · exact ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp (hTc m)).div_const Dr
          · exact (hθm m _).div_const Dr)
      exact this
    · rintro m x ⟨h1, h2⟩
      have hx := hidx x m
      have hy0 : 0 ≤ u - ((idx x m : ℤ) : ℝ) := by
        have : ((idx x m : ℤ) : ℝ) ≤ (⌊u⌋ : ℝ) := Int.cast_le.2 h1
        have := Int.floor_le u
        linarith
      have hy1 : u - ((idx x m : ℤ) : ℝ) <
          ((conn (W x (m - 1)).finish (W x m).start).length : ℝ) + ((W x m).length : ℝ) := by
        have h3 : ((⌊u⌋ : ℤ) : ℝ) + 1 ≤ ((idx x (m + 1) : ℤ) : ℝ) := by exact_mod_cast h2
        have h4 : ((idx x (m + 1) : ℤ) : ℝ) = ((idx x m : ℤ) : ℝ) +
            ((conn (W x (m - 1)).finish (W x m).start).length : ℝ) + ((W x m).length : ℝ) := by
          rw [hx]; push_cast; ring
        have := Int.lt_floor_add_one u
        linarith
      split_ifs with hle
      · rw [show u + (k x : ℝ) = ((idx x m + k x : ℤ) : ℝ) + (u - ((idx x m : ℤ) : ℝ)) by
          push_cast; ring, hc1 x m _ hy0 hle, hT x m]
      · rw [show u + (k x : ℝ) = ((idx x m + ((conn (W x (m - 1)).finish (W x m).start).length : ℤ)
        +
            k x : ℤ) : ℝ) + (u - ((idx x m : ℤ) : ℝ) -
              ((conn (W x (m - 1)).finish (W x m).start).length : ℝ)) by push_cast; ring,
          hc2 x m _ (by linarith) (by linarith)]
  -- the normalization is measurable
  have hkm : Measurable k := by
    refine measurable_to_countable' fun κ => ?_
    have hset : k ⁻¹' {κ} = {x | (Rw x).1.2 ((-(κ : ℝ) - 1) + (k x : ℝ)) < 0} ∩
        {x | 0 ≤ (Rw x).1.2 (-(κ : ℝ) + (k x : ℝ))} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
      have hmon := (Rw x).2.2.1
      have hneg : (Rw x).1.2 (-1) < 0 := (Rw x).2.2.2.2.2.2.1
      have hnn : 0 ≤ (Rw x).1.2 0 := (Rw x).2.2.2.2.2.2.2
      constructor
      · intro h
        rw [h, show -(κ : ℝ) - 1 + κ = -1 by ring, show -(κ : ℝ) + κ = 0 by ring]
        exact ⟨hneg, hnn⟩
      · rintro ⟨hlt, hge⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have h1 : k x + 1 ≤ κ := hlt'
          have h2 : (k x : ℝ) + 1 ≤ κ := by exact_mod_cast h1
          have := hmon (show -(κ : ℝ) + (k x : ℝ) ≤ -1 by linarith)
          linarith
        · have h1 : κ + 1 ≤ k x := hgt'
          have h2 : (κ : ℝ) + 1 ≤ k x := by exact_mod_cast h1
          have := hmon (show (0 : ℝ) ≤ -(κ : ℝ) - 1 + (k x : ℝ) by linarith)
          linarith
    rw [hset]
    exact (measurableSet_lt (hF _) measurable_const).inter (measurableSet_le measurable_const (hF
      _))
  -- vertices and clock
  have hvert : ∀ j : ℤ, Measurable (fun x => (Rw x).1.1 j) := by
    intro j
    have h := copyMeasurable_select hkm (F := fun κ x => (Rw x).1.1 ((j - κ) + k x))
      (fun κ => hV (j - κ))
    simpa only [sub_add_cancel] using h
  have hclock : ∀ t : ℝ, Measurable (fun x => (Rw x).1.2 t) := by
    intro t
    have h := copyMeasurable_select hkm (F := fun κ x => (Rw x).1.2 ((t - (κ : ℝ)) + (k x : ℝ)))
      (fun κ => hF _)
    simpa only [sub_add_cancel] using h
  exact Measurable.prodMk (measurable_pi_iff.2 hvert) (ContinuousMap.measurable_iff_eval.2 hclock)

end AhlbergHoffman.Strict.Improvement.BlockRuleMeasurableAux
