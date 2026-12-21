/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.List.OfFn

/-! # Skorokhod binary code sampling -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace PathLaws

/-- Lean’s nested half-open interval construction for the Skorokhod representation
cited in DOV L:Sn-tight. -/
theorem exists_binary_prefix_interval_sampler (w : List Bool → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hroot : w [] = 1)
    (hchildren : ∀ p, w (p ++ [false]) + w (p ++ [true]) = w p) :
    ∃ (lo : List Bool → ℝ)
      (sample : Ico (0 : ℝ) 1 → ℕ → Bool),
      lo [] = 0 ∧ Measurable sample ∧
      (∀ p b, lo (p ++ [b]) =
        lo p + if b then w (p ++ [false]) else 0) ∧
      (∀ (p : List Bool) (u : Ico (0 : ℝ) 1),
        List.ofFn (fun i : Fin p.length => sample u i.val) = p ↔
          (u : ℝ) ∈ Ico (lo p) (lo p + w p)) ∧
      ∀ p, (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume)
        {u | List.ofFn (fun i : Fin p.length => sample u i.val) = p} = ENNReal.ofReal (w p) := by
  classical

  /- Recursive definition on snoc, implemented by recursion on the reversed list. -/
  let loAux : List Bool → ℝ :=
    List.rec 0 (fun b p ih =>
      ih + if b then w (p.reverse ++ [false]) else 0)
  let lo : List Bool → ℝ := fun p => loAux p.reverse

  have hlo_nil : lo [] = 0 := by
    simp [lo, loAux]

  have hlo_snoc (p : List Bool) (b : Bool) :
      lo (p ++ [b]) =
        lo p + if b then w (p ++ [false]) else 0 := by
    simp [lo, loAux]

  /- The list after n steps.  At each step, false is selected exactly below
     the left/right child boundary. -/
  let path : Ico (0 : ℝ) 1 → ℕ → List Bool := fun u n =>
    Nat.rec []
      (fun _ p =>
        p ++ [if (u : ℝ) < lo p + w (p ++ [false]) then false else true])
      n

  let sample : Ico (0 : ℝ) 1 → ℕ → Bool := fun u n =>
    if (u : ℝ) < lo (path u n) + w (path u n ++ [false])
    then false
    else true

  have hpath_zero (u : Ico (0 : ℝ) 1) : path u 0 = [] := by
    rfl

  have hpath_succ (u : Ico (0 : ℝ) 1) (n : ℕ) :
      path u (n + 1) = path u n ++ [sample u n] := by
    rfl

  have hpath_ofFn : ∀ (n : ℕ) (u : Ico (0 : ℝ) 1),
      List.ofFn (fun i : Fin n => sample u i.val) = path u n := by
    intro n
    induction n with
    | zero =>
        intro u
        simp [hpath_zero]
    | succ n ih =>
        intro u
        rw [List.ofFn_succ']
        simpa only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append] using congrArg (fun q
          => q ++ [sample u n]) (ih u) |>.trans (hpath_succ u n).symm

  /- Exact interval characterization for the recursively generated path. -/
  have hchar : ∀ (p : List Bool) (u : Ico (0 : ℝ) 1),
      path u p.length = p ↔
        (u : ℝ) ∈ Ico (lo p) (lo p + w p) := by
    intro p
    refine List.reverseRecOn p ?_ ?_
    · intro u
      simp [hpath_zero, hlo_nil, hroot]
    · intro p b ih u
      have hF : 0 ≤ w (p ++ [false]) := hw _
      have hT : 0 ≤ w (p ++ [true]) := hw _
      have hsum := hchildren p

      have hchild_parent (c : Bool)
          (hc : (u : ℝ) ∈ Ico (lo (p ++ [c]))
            (lo (p ++ [c]) + w (p ++ [c]))) :
          (u : ℝ) ∈ Ico (lo p) (lo p + w p) := by
        cases c <;>
          simp [hlo_snoc, Set.mem_Ico] at hc ⊢ <;>
          constructor <;> linarith [hc.1, hc.2]

      have hbit (hp : path u p.length = p)
          (hparent : (u : ℝ) ∈ Ico (lo p) (lo p + w p)) :
          sample u p.length = b ↔
            (u : ℝ) ∈ Ico (lo (p ++ [b]))
              (lo (p ++ [b]) + w (p ++ [b])) := by
        have hs : sample u p.length =
            (if (u : ℝ) < lo p + w (p ++ [false])
             then false else true) := by
          simp [sample, hp]
        rw [hs]
        cases b <;>
          by_cases hlt : (u : ℝ) < lo p + w (p ++ [false]) <;>
          simp [hlt, hlo_snoc, Set.mem_Ico] at hparent ⊢ <;>
          grind

      rw [show (p ++ [b]).length = p.length + 1 by simp,
        hpath_succ]
      conv_lhs => rw [← List.concat_eq_append, ← List.concat_eq_append, List.concat_inj]
      constructor
      · rintro ⟨hp, hb⟩
        exact (hbit hp ((ih u).mp hp)).mp hb
      · intro hc
        have hparent : (u : ℝ) ∈ Ico (lo p) (lo p + w p) :=
          hchild_parent b hc
        have hp : path u p.length = p := (ih u).mpr hparent
        exact ⟨hp, (hbit hp hparent).mpr hc⟩

  have hprefix : ∀ (p : List Bool) (u : Ico (0 : ℝ) 1),
      List.ofFn (fun i : Fin p.length => sample u i.val) = p ↔
        (u : ℝ) ∈ Ico (lo p) (lo p + w p) := by
    intro p u
    rw [hpath_ofFn]
    exact hchar p u

  /- Each bit fiber is a finite union of prefix intervals. -/
  have hfiber (n : ℕ) (b : Bool) :
      {u : Ico (0 : ℝ) 1 | sample u n = b} =
        ⋃ f : Fin n → Bool,
          (fun u : Ico (0 : ℝ) 1 => (u : ℝ)) ⁻¹'
            Ico (lo (List.ofFn f ++ [b]))
              (lo (List.ofFn f ++ [b]) + w (List.ofFn f ++ [b])) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro hb
      let f : Fin n → Bool := fun i => sample u i.val
      refine ⟨f, ?_⟩
      apply (hchar (List.ofFn f ++ [b]) u).mp
      simp only [List.length_append, List.length_ofFn,
        List.length_singleton]
      rw [hpath_succ, ← hpath_ofFn n u, hb]
    · rintro ⟨f, hu⟩
      have heq := (hchar (List.ofFn f ++ [b]) u).mpr hu
      simp only [List.length_append, List.length_ofFn,
        List.length_singleton] at heq
      rw [hpath_succ, ← hpath_ofFn n u] at heq
      exact ((List.concat_inj.mp (by simpa only [List.concat_eq_append] using heq))).2

  have hmeas_fiber (n : ℕ) (b : Bool) :
      MeasurableSet {u : Ico (0 : ℝ) 1 | sample u n = b} := by
    rw [hfiber n b]
    exact MeasurableSet.iUnion fun f =>
      measurable_subtype_coe measurableSet_Ico

  have hcoord (n : ℕ) :
      Measurable (fun u : Ico (0 : ℝ) 1 => sample u n) := by
    exact measurable_to_countable' (fun b => hmeas_fiber n b)

  /- Child intervals remain inside the root interval. -/
  have hbounds : ∀ p, 0 ≤ lo p ∧ lo p + w p ≤ 1 := by
    intro p
    refine List.reverseRecOn p ?_ ?_
    · simp [hlo_nil, hroot]
    · intro p b ih
      have hf := hw (p ++ [false])
      have ht := hw (p ++ [true])
      have hs := hchildren p
      cases b <;> simp only [hlo_snoc, Bool.false_eq_true,
        ite_false, ite_true, add_zero] <;> constructor <;> linarith

  have hprob (p : List Bool) :
      (Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume)
        {u | List.ofFn (fun i : Fin p.length => sample u i.val) = p} =
          ENNReal.ofReal (w p) := by
    rw [comap_subtype_coe_apply measurableSet_Ico]
    have himage : ((↑) : Ico (0 : ℝ) 1 → ℝ) '' (((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Ico (lo p) (lo p + w
      p)) = Ico (lo p) (lo p + w p) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hx
        have hxroot : x ∈ Ico (0 : ℝ) 1 := ⟨le_trans (hbounds p).1 hx.1, lt_of_lt_of_le hx.2
          (hbounds p).2⟩
        exact ⟨⟨x, hxroot⟩, hx, rfl⟩
    have hset : {u : Ico (0 : ℝ) 1 | List.ofFn (fun i : Fin p.length => sample u i.val) = p} =
        ((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Ico (lo p) (lo p + w p) := by
      ext u
      exact hprefix p u
    rw [hset, himage, Real.volume_Ico]
    congr 1
    ring

  exact ⟨lo, sample, hlo_nil, measurable_pi_iff.mpr hcoord,
    hlo_snoc, hprefix, hprob⟩

end PathLaws
