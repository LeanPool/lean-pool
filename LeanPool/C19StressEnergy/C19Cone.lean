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

public import LeanPool.C19StressEnergy.EnergyCausality

/-! # C19 specialization of native causal halos -/

@[expose] public section

namespace StressEnergy

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type} [Fintype Site]

/-- The canonical C19 halo, described without an auxiliary edge register.
The center site and exactly the eighteen face/edge neighbors can affect the
next update. -/
def c19Halo (g : C19Lattice Site) (region : Site → Prop) (i : Site) : Prop :=
  region i ∨ ∃ n : C19Neighbor, region (g.neighbor i n)

omit [Fintype Site] in
/-- The directed-bond halo of the native action equals the geometric C19
halo. Incoming edges add no extra sites because every C19 direction has its
reverse already in the eighteen-neighbor stencil. -/
theorem bondHalo_c19_iff (g : C19Lattice Site)
    (region : Site → Prop) (i : Site) :
    bondHalo (c19Bond g) region i ↔ c19Halo g region i := by
  constructor
  · intro h
    rcases h with hi | ⟨⟨j, n⟩, h⟩
    · exact Or.inl hi
    · rcases h with ⟨hj, htarget⟩ | ⟨htarget, hsource⟩
      · change g.neighbor j n = i at htarget
        change region j at hj
        have hreverse : g.neighbor i (c19Reverse n) = j := by
          rw [← htarget]
          exact g.neighbor_reverse j n
        exact Or.inr ⟨c19Reverse n, by simpa [hreverse] using hj⟩
      · change j = i at hsource
        change region (g.neighbor j n) at htarget
        exact Or.inr ⟨n, by simpa [hsource] using htarget⟩
  · intro h
    rcases h with hi | ⟨n, hn⟩
    · exact Or.inl hi
    · exact Or.inr ⟨(i, n), Or.inr ⟨hn, rfl⟩⟩

omit [Fintype Site] in
theorem bondHalo_c19_eq (g : C19Lattice Site)
    (region : Site → Prop) :
    bondHalo (c19Bond g) region = c19Halo g region := by
  funext i
  exact propext (bondHalo_c19_iff g region i)

/-- Repeating the exact eighteen-neighbor halo, without a continuum metric. -/
def c19IteratedHalo (g : C19Lattice Site) :
    ℕ → (Site → Prop) → Site → Prop
  | 0, region => region
  | n + 1, region => c19IteratedHalo g n (c19Halo g region)

omit [Fintype Site] in
theorem iteratedBondHalo_c19_eq (g : C19Lattice Site)
    (n : ℕ) (region : Site → Prop) :
    iteratedBondHalo (c19Bond g) n region = c19IteratedHalo g n region := by
  induction n generalizing region with
  | zero => rfl
  | succ n ih =>
      change iteratedBondHalo (c19Bond g) n (bondHalo (c19Bond g) region) =
        c19IteratedHalo g n (c19Halo g region)
      rw [bondHalo_c19_eq, ih]

/-- Agreement on the iterated C19 stencil halo suffices for agreement on the target region. -/
theorem c19_pair_finite_domain (g : C19Lattice Site) (h : ℝ)
    (n : ℕ) (region : Site → Prop)
    {old now old' now' : State Site}
    (hold : agreesOn (c19IteratedHalo g n region) old old')
    (hnow : agreesOn (c19IteratedHalo g n region) now now') :
    agreesOn region (nativeRunPair h (c19Bond g) old now n).1
      (nativeRunPair h (c19Bond g) old' now' n).1 ∧
    agreesOn region (nativeRunPair h (c19Bond g) old now n).2
      (nativeRunPair h (c19Bond g) old' now' n).2 := by
  rw [← iteratedBondHalo_c19_eq] at hold hnow
  exact pair_finite_domain h (c19Bond g) n region hold hnow

/-- Energy in a C19 region remains unchanged by a perturbation outside its
one-bond energy halo enlarged by `n` further C19 update halos. -/
theorem c19_energy_finite_domain
    (g : C19Lattice Site) (h : ℝ) (region : Finset Site) (n : ℕ)
    {old now old' now' : State Site}
    (hold : agreesOn (c19IteratedHalo g n (c19Halo g (· ∈ region))) old old')
    (hnow : agreesOn (c19IteratedHalo g n (c19Halo g (· ∈ region))) now now') :
    measuredRegionEnergy h (c19Bond g) region
        (nativeRunPair h (c19Bond g) old now n) =
      measuredRegionEnergy h (c19Bond g) region
        (nativeRunPair h (c19Bond g) old' now' n) := by
  rw [← bondHalo_c19_eq, ← iteratedBondHalo_c19_eq] at hold hnow
  exact measured_energy_finite_domain h (c19Bond g) region n hold hnow

end
end StressEnergy
