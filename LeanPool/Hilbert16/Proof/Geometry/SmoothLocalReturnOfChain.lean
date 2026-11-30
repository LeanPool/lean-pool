/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TransitionChainFirstHit
public import LeanPool.Hilbert16.Proof.Geometry.SmoothAdmissiblePassages
public import LeanPool.Hilbert16.Proof.Geometry.TransitionChainAdmissible
public import LeanPool.Hilbert16.Proof.Geometry.FirstReturnWitnesses
public import LeanPool.Hilbert16.Proof.Geometry.CenteredSectionGeometry
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFlightReconstructionOn

/-! # Smooth physical returns agreeing with arbitrary supported chains
Source: manuscript §2.4, lines 269–280. The supplied passage maps are kept throughout.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Local uniqueness and smooth passage maps give a smooth physical return that
agrees with every piece of an arbitrary supported chain.
Source: §2.4, lines 269–280; G11_SeparatedPassageDynamics, steps 4–6.
Proof: uniqueness identifies the arbitrary chain's coordinates and times with the
finite prefix recursion. Glue the selected paths at every admissible input using
transitionChainFirstHit. The exact admissible domain and flight sum are open and
smooth by smoothAdmissiblePassages. Smooth finite-time ODE reconstruction gives
one smooth solution on an open product around the reference flight, equal to
every chosen glued path throughout its closed flight. Restrict the map and flight
to the resulting input neighborhood and use this smooth solution as LocalReturn.path.
Its agreement with the original arbitrary chain follows from local uniqueness and
the closed-piece equality in the gluing theorem. Swap the two product factors for
the requested (time,input) smoothness domain. No final-input positivity is used.
-/
theorem smoothLocalReturnOfChain {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
    (ε : ℝ) (hdom : ∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε)
    (hsmooth : ∀ k,
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k))
    (hunique : ∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
      y = R.passage k p x ∧ duration = R.flight k p x ∧
        ∀ t ∈ Icc 0 duration, R.path k p x t = path t)
    (hout : ∀ k, k ≠ last s →
      Disjoint (N.outgoing k) (D.localData (last s)).crossSection.image)
    (havoid : ∀ p k x y duration path, IsTransition D N p k x y duration path →
      ∀ t ∈ Ioo 0 duration, path t ∉ (D.localData (last s)).crossSection.image)
    (p : Parameters s) (hp : p ∈ D.parameters)
    (c : ℕ → ℝ) (flight : Edge s → ℝ) (path : Edge s → ℝ → Plane)
    (hchain : IsTransitionChain D N p c flight path)
    (hstrip : ∀ k : Edge s, c k.val ∈ Ioo 0 ε) :
    ∃ (L : LocalReturn D p (last s) (c 0)) (Ω : Set (ℝ × ℝ)),
      L.map (c 0) = c (ChebyshevGeometry.size s) ∧
      L.flight (c 0) = chainDuration flight ∧
      (∀ k : Edge s, ∀ t ∈ Icc 0 (flight k),
        L.path (c 0) ((∑ j : Edge s, if j.val < k.val then flight j else 0) + t) =
          path k t) ∧
      (∀ x ∈ L.domain, IsAdmissible R p x ∧ L.map x = oneTurn R p x ∧
        L.flight x = chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) ∧
      ContDiffOn ℝ ∞ L.map L.domain ∧ ContDiffOn ℝ ∞ L.flight L.domain ∧
      IsOpen Ω ∧
      (∀ x ∈ L.domain, ∀ t ∈ Icc 0 (L.flight x), (t, x) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ L.path z.2 z.1) Ω ∧
      (∀ z ∈ Ω, HasDerivAt (L.path z.2)
        (parameterField d T p (L.path z.2 z.1)) z.1) := by
  classical
  have hlocal (k : Edge s) := hunique p hp k _ _ _ _ (hchain k) (hstrip k)
  have heq (i : ℕ) (hi : i ≤ ChebyshevGeometry.size s) :
      prefixValue R p (c 0) i = c i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < ChebyshevGeometry.size s := by omega
      let k : Edge s := ⟨i, hi'⟩
      have hk : cornerIndex s i = k := Fin.ext (Nat.mod_eq_of_lt hi')
      rw [prefixValue, hk, ih (by omega)]
      exact (hlocal k).1.symm
  have htimes : (fun k : Edge s ↦ R.flight k p (prefixValue R p (c 0) k.val)) = flight := by
    funext k
    rw [heq k.val k.isLt.le]
    exact (hlocal k).2.1.symm
  have hadm := transitionChain_admissible R ε hdom
    (fun p hp k x y duration path ht hx ↦ (hunique p hp k x y duration path ht hx).1)
    p hp c flight path hchain hstrip
  let A : Set ℝ := {x | IsAdmissible R p x}
  let τ := fun x ↦ chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))
  have hpaths (x : ℝ) (hx : x ∈ A) : ∃ γ : ℝ → Plane,
      IsFirstReturn D p (last s) x (oneTurn R p x) (τ x) γ ∧
      ∀ k : Edge s, ∀ t ∈ Icc 0 (R.flight k p (prefixValue R p x k.val)),
        γ ((∑ j : Edge s, if j.val < k.val then
          R.flight j p (prefixValue R p x j.val) else 0) + t) =
          R.path k p (prefixValue R p x k.val) t := by
    exact transitionChainFirstHit D N hout havoid p (prefixValue R p x) _ _
      (admissible_transitionChain R p x hx)
  let γ : ℝ → ℝ → Plane := fun x ↦ if hx : x ∈ A then (hpaths x hx).choose else fun _ ↦ 0
  have hγ (x : ℝ) (hx : x ∈ A) :
      IsFirstReturn D p (last s) x (oneTurn R p x) (τ x) (γ x) ∧
      ∀ k : Edge s, ∀ t ∈ Icc 0 (R.flight k p (prefixValue R p x k.val)),
        γ x ((∑ j : Edge s, if j.val < k.val then
          R.flight j p (prefixValue R p x j.val) else 0) + t) =
          R.path k p (prefixValue R p x k.val) t := by
    simpa only [γ, dite_eq_left hx] using (hpaths x hx).choose_spec
  obtain ⟨hA, hmap, hτ⟩ := smoothAdmissiblePassages R hsmooth p
  have hι : ContDiffOn ℝ ∞ (centeredParametrization D p (last s)) A :=
    (centeredSection_geometry D p hp (last s)).1.mono (fun x hx ↦ (hγ x hx).1.2.1)
  have hF : ContDiff ℝ ∞ (parameterField d T p) :=
    (parameterField_contDiff d T).comp (f := fun z : Plane ↦ (p, z))
      (contDiff_const.prodMk contDiff_id)
  have hγpos : ∀ x ∈ A, 0 < τ x := fun x hx ↦ (hγ x hx).1.2.2.2.1
  have hγode : ∀ x ∈ A,
      IsIntegralCurveOn (γ x) (fun _ ↦ parameterField d T p) (Icc 0 (τ x)) :=
    fun x hx ↦ (hγ x hx).1.2.2.2.2.1
  have hγstart : ∀ x ∈ A, γ x 0 = centeredParametrization D p (last s) x :=
    fun x hx ↦ (hγ x hx).1.2.2.2.2.2.1
  have hτcont : ContinuousOn τ A := hτ.continuousOn
  obtain ⟨W, J, P, hW, _, hcW, hWA, hJ, _, hstripJ, hP, hPode, hPγ⟩ :=
    smoothFlightReconstructionOn (E := Plane) univ isOpen_univ
      (parameterField d T p) hF.contDiffOn A hA
      (centeredParametrization D p (last s)) hι τ hτcont hγpos γ hγode
      (fun _ _ _ _ ↦ mem_univ _) hγstart (c 0) hadm
  let L : LocalReturn D p (last s) (c 0) :=
    { domain := W
      domain_open := hW
      initial_mem := hcW
      map := oneTurn R p
      flight := τ
      path := P
      realizes := by
        intro x hx
        have hr := (hγ x (hWA hx)).1
        refine ⟨hp, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_, ?_, ?_, ?_⟩
        · intro t ht
          exact (hPode x hx t (hstripJ x hx ht)).2.hasDerivWithinAt
        · rw [hPγ x hx 0 ⟨le_rfl, hr.2.2.2.1.le⟩]
          exact hr.2.2.2.2.2.1
        · rw [hPγ x hx (τ x) ⟨hr.2.2.2.1.le, le_rfl⟩]
          exact hr.2.2.2.2.2.2.1
        · intro t ht
          rw [hPγ x hx t ⟨ht.1.le, ht.2.le⟩]
          exact hr.2.2.2.2.2.2.2 t ht }
  have hτc : τ (c 0) = chainDuration flight := congrArg chainDuration htimes
  refine ⟨L, J ×ˢ W, heq _ le_rfl, hτc, ?_, (fun x hx ↦ ⟨hWA hx, rfl, rfl⟩),
    hmap.mono hWA, hτ.mono hWA, hJ.prod hW, ?_, ?_, ?_⟩
  · intro k t ht
    have hpos (j : Edge s) : 0 ≤ flight j := (hchain j).2.2.2.2.1.le
    have hclock : 0 ≤ ∑ j : Edge s, if j.val < k.val then flight j else 0 :=
      Finset.sum_nonneg (fun j _ ↦ by
        split_ifs
        · exact hpos j
        · exact le_rfl)
    have hbound : (∑ j : Edge s, if j.val < k.val then flight j else 0) + flight k ≤
        chainDuration flight := by
      calc
        _ = ∑ j : Edge s, ((if j.val < k.val then flight j else 0) +
            (if j = k then flight j else 0)) := by
          rw [Finset.sum_add_distrib]
          simp
        _ ≤ ∑ j : Edge s, flight j := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j = k
          · subst j; simp
          · by_cases hjk : j.val < k.val
            · simp [hj, hjk]
            · simpa [hj, hjk] using hpos j
    change P (c 0) _ = _
    rw [hPγ (c 0) hcW _ ⟨by linarith [ht.1], by rw [hτc]; linarith [ht.2]⟩]
    have hpiece := (hγ (c 0) hadm).2 k
    simp only [heq _ k.isLt.le] at hpiece
    have hsumEq : (∑ j : Edge s, if j.val < k.val then
        R.flight j p (prefixValue R p (c 0) j.val) else 0) =
        ∑ j : Edge s, if j.val < k.val then flight j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show R.flight j p (prefixValue R p (c 0) j.val) = flight j from congrFun htimes j]
    rw [hsumEq] at hpiece
    rw [hpiece t (by rwa [← (hlocal k).2.1] )]
    exact (hlocal k).2.2 t ht
  · intro x hx t ht
    exact ⟨hstripJ x hx ht, hx⟩
  · exact hP.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩)
  · intro z hz
    exact (hPode z.2 hz.2 z.1 hz.1).2

end Hilbert16.HostCyclicPassage
