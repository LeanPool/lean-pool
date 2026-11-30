/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage

/-!
# Smooth finite compositions on the exact admissible domain

Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2, item 5.
This is the finite-domain bookkeeping for the existing host passages. Geometric
first-hit and local crossing uniqueness remain explicit hypotheses when needed.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostCyclicPassage

open Set HostSourceFamily
open Hilbert16Target (Plane)
open scoped ContDiff

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
  {D : HostSectionGaps.Data d T} {N : Neighborhoods D}

/-- The exact admissible domain is open, and its one-turn map and total time are smooth.
Source: §2.4, finite composition of the actual corner/edge maps.
Proof: the domain for n+1 steps is the domain for n steps intersected with the
inverse image of the next open passage domain. Induction proves openness and
smoothness of the prefix on this domain. Restrict every earlier prefix to the
full admissible domain, compose with each smooth flight, and sum. This imposes
no condition on the final output and no bound on flight times near zero.
-/
theorem smoothAdmissiblePassages (R : TransitionMaps D N)
    (hsmooth : ∀ k,
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k))
    (p : Parameters s) :
    IsOpen {x | IsAdmissible R p x} ∧
      ContDiffOn ℝ ∞ (oneTurn R p) {x | IsAdmissible R p x} ∧
      ContDiffOn ℝ ∞
        (fun x ↦ chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val)))
        {x | IsAdmissible R p x} := by
  let A : ℕ → Set ℝ := fun n ↦
    {x | ∀ j < n, (p, prefixValue R p x j) ∈ R.domain (cornerIndex s j)}
  have hstep (n : ℕ) : A (n + 1) = A n ∩
      (fun x ↦ (p, prefixValue R p x n)) ⁻¹' R.domain (cornerIndex s n) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun j hj ↦ hx j (by omega), hx n (by omega)⟩
    · rintro ⟨hx, hn⟩ j hj
      by_cases h : j < n
      · exact hx j h
      · have : j = n := by omega
        subst j
        exact hn
  have hprefix (n : ℕ) : IsOpen (A n) ∧
      ContDiffOn ℝ ∞ (fun x ↦ prefixValue R p x n) (A n) := by
    induction n with
    | zero =>
      have hzero : A 0 = univ := by ext x; simp [A]
      exact ⟨hzero ▸ isOpen_univ, contDiffOn_id⟩
    | succ n ih =>
      have hpair := (contDiffOn_const (c := p)).prodMk ih.2
      rw [hstep]
      exact ⟨hpair.continuousOn.isOpen_inter_preimage ih.1 (R.domain_open _),
        (hsmooth _).1.comp_inter hpair⟩
  have hfull : A (ChebyshevGeometry.size s) = {x | IsAdmissible R p x} := by
    ext x
    constructor
    · intro hx k
      have hk : cornerIndex s k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      simpa only [hk] using hx k.val k.isLt
    · intro hx j hj
      simpa only [cornerIndex, Nat.mod_eq_of_lt hj] using hx ⟨j, hj⟩
  have hsub (k : Edge s) : {x | IsAdmissible R p x} ⊆ A k.val := by
    rw [← hfull]
    exact fun x hx j hj ↦ hx j (hj.trans k.isLt)
  refine ⟨hfull ▸ (hprefix _).1, hfull ▸ (hprefix _).2, ?_⟩
  unfold chainDuration
  apply ContDiffOn.sum
  intro k _
  exact (hsmooth k).2.comp
    (contDiffOn_const.prodMk ((hprefix k.val).2.mono (hsub k)))
    (fun x hx ↦ hx k)

end Hilbert16.HostCyclicPassage
