/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at fafdcd9bffcc3a0e0457168619d78bc5fb8c193c.
The MIT source notice is retained in LeanPool/C19StressEnergy.lean.
-/
module

public import LeanPool.C19StressEnergy.C19Speed

/-! # Path certificates for the C19 causal cone -/

@[expose] public section

namespace StressEnergy

open LeanDirac

noncomputable section

variable {Site : Type} [Fintype Site]

omit [Fintype Site] in
/-- The native one-hop halo commutes with its own iteration. This permits a
causal-cone proof from the observer outward or from the disturbed site inward. -/
theorem c19IteratedHalo_commute (g : C19Lattice Site) (n : ℕ)
    (region : Site → Prop) :
    c19IteratedHalo g n (c19Halo g region) =
      c19Halo g (c19IteratedHalo g n region) := by
  induction n generalizing region with
  | zero => rfl
  | succ n ih =>
      change c19IteratedHalo g n (c19Halo g (c19Halo g region)) =
        c19Halo g (c19IteratedHalo g n (c19Halo g region))
      exact ih (c19Halo g region)

omit [Fintype Site] in
theorem c19IteratedHalo_succ_outer (g : C19Lattice Site) (n : ℕ)
    (region : Site → Prop) :
    c19IteratedHalo g (n + 1) region =
      c19Halo g (c19IteratedHalo g n region) := by
  change c19IteratedHalo g n (c19Halo g region) = _
  exact c19IteratedHalo_commute g n region

/-- An inductive certificate that `n` native C19 ticks can link a site to a
region. A tick may stay put because the local state reads itself. -/
inductive C19Reach (g : C19Lattice Site) (region : Site → Prop) : ℕ → Site → Prop
  | start {i} : region i → C19Reach g region 0 i
  | stay {n i} : C19Reach g region n i → C19Reach g region (n + 1) i
  | hop {n i} (direction : C19Neighbor) :
      C19Reach g region n (g.neighbor i direction) → C19Reach g region (n + 1) i

omit [Fintype Site] in
/-- The recursive halo and the inductive native path relation are identical.
This connects the full Ψ–χ domain-of-dependence theorem to actual C19 hops. -/
theorem c19IteratedHalo_iff_reach (g : C19Lattice Site)
    (region : Site → Prop) (n : ℕ) (i : Site) :
    c19IteratedHalo g n region i ↔ C19Reach g region n i := by
  induction n generalizing i with
  | zero =>
      constructor
      · exact C19Reach.start
      · intro h
        cases h with
        | start hr => exact hr
  | succ n ih =>
      rw [c19IteratedHalo_succ_outer]
      constructor
      · intro h
        rcases h with hstay | ⟨direction, hhop⟩
        · exact C19Reach.stay ((ih i).mp hstay)
        · exact C19Reach.hop direction ((ih _).mp hhop)
      · intro h
        cases h with
        | stay hstay => exact Or.inl ((ih i).mpr hstay)
        | hop direction hhop => exact Or.inr ⟨direction, (ih _).mpr hhop⟩

/-- Follow a certificate of zero or one C19 hop at each native update. -/
def c19WalkOptions (g : C19Lattice Site) (i : Site) :
    List (Option C19Neighbor) → Site
  | [] => i
  | none :: tail => c19WalkOptions g i tail
  | some direction :: tail => c19WalkOptions g (g.neighbor i direction) tail

omit [Fintype Site] in
/-- A native reachability derivation can be exported as an explicit path with
exactly one option per synchronous update. -/
theorem reach_has_path (g : C19Lattice Site) (region : Site → Prop)
    {n : ℕ} {i : Site} (h : C19Reach g region n i) :
    ∃ path : List (Option C19Neighbor),
      path.length = n ∧ region (c19WalkOptions g i path) := by
  induction h with
  | start hr => exact ⟨[], rfl, hr⟩
  | stay _ ih =>
      obtain ⟨path, hlength, hregion⟩ := ih
      exact ⟨none :: path, by simp [hlength], by simpa [c19WalkOptions] using hregion⟩
  | hop direction _ ih =>
      obtain ⟨path, hlength, hregion⟩ := ih
      exact ⟨some direction :: path, by simp [hlength],
        by simpa [c19WalkOptions] using hregion⟩

omit [Fintype Site] in
/-- Conversely, every recorded series of permitted hops and stays is already
accepted by the native halo relation. -/
theorem path_has_reach (g : C19Lattice Site) (region : Site → Prop)
    (i : Site) (path : List (Option C19Neighbor))
    (h : region (c19WalkOptions g i path)) :
    C19Reach g region path.length i := by
  induction path generalizing i with
  | nil => exact C19Reach.start (by simpa [c19WalkOptions] using h)
  | cons step tail ih =>
      cases step with
      | none => exact C19Reach.stay (ih i (by simpa [c19WalkOptions] using h))
      | some direction =>
          exact C19Reach.hop direction
            (ih (g.neighbor i direction) (by simpa [c19WalkOptions] using h))

omit [Fintype Site] in
/-- An exact path witness for the C19 causal cone. This is a geometric
certificate and does not inspect any wave phase or fit a propagation speed. -/
theorem c19IteratedHalo_iff_path (g : C19Lattice Site)
    (region : Site → Prop) (n : ℕ) (i : Site) :
    c19IteratedHalo g n region i ↔
      ∃ path : List (Option C19Neighbor),
        path.length = n ∧ region (c19WalkOptions g i path) := by
  constructor
  · intro h
    exact reach_has_path g region ((c19IteratedHalo_iff_reach g region n i).mp h)
  · rintro ⟨path, hlength, hregion⟩
    have hr := path_has_reach g region i path hregion
    rw [hlength] at hr
    exact (c19IteratedHalo_iff_reach g region n i).mpr hr

/-- Remove the stay ticks from a native causal path. The remaining labels are
exactly the face and edge hops accounted for by the C19 stencil bounds. -/
def activeDirections (path : List (Option C19Neighbor)) : List C19Neighbor :=
  path.filterMap id

theorem activeDirections_length_le (path : List (Option C19Neighbor)) :
    (activeDirections path).length ≤ path.length := by
  induction path with
  | nil => simp [activeDirections]
  | cons step tail ih =>
      cases step with
      | none => simpa [activeDirections] using Nat.le_succ_of_le ih
      | some direction => simpa [activeDirections] using Nat.succ_le_succ ih

omit [Fintype Site] in
/-- Every site in the `n`-tick C19 influence cone has a native path
certificate whose literal hop labels obey both the axis and two-per-tick
Manhattan bounds. This statement makes no assumption about a physical ruler
on a periodic lattice. -/
theorem c19_cone_has_bounded_path (g : C19Lattice Site)
    (region : Site → Prop) (n : ℕ) (i : Site)
    (h : c19IteratedHalo g n region i) :
    ∃ path : List (Option C19Neighbor),
      path.length = n ∧ region (c19WalkOptions g i path) ∧
      (∀ axis : Fin 3,
        |pathCoord (activeDirections path) axis| ≤ (n : ℤ)) ∧
      pathL1 (activeDirections path) ≤ 2 * (n : ℤ) := by
  obtain ⟨path, hlength, hregion⟩ :=
    (c19IteratedHalo_iff_path g region n i).mp h
  refine ⟨path, hlength, hregion, ?_, ?_⟩
  · intro axis
    calc
      |pathCoord (activeDirections path) axis| ≤
          ((activeDirections path).length : ℤ) := path_axis_bound _ axis
      _ ≤ (path.length : ℤ) := by exact_mod_cast activeDirections_length_le path
      _ = (n : ℤ) := by rw [hlength]
  · calc
      pathL1 (activeDirections path) ≤
          2 * ((activeDirections path).length : ℤ) := path_l1_bound _
      _ ≤ 2 * (path.length : ℤ) := by
        gcongr
        exact_mod_cast activeDirections_length_le path
      _ = 2 * (n : ℤ) := by rw [hlength]

end
end StressEnergy
