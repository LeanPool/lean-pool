/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FinitePathRegularity.RepresentedInverseTube
public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # The finite inventory step for locally represented analytic inverse flows

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330–355.
This isolates finite composition and compactness from extension of chart representations
and from the exact local power-flow calculation.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity
open Set

/-- Local analytic inverse steps give a common legal tube for all prefixes and transitions.

Source: §3.3, lines 330–355; proof-route §3, item 3.

Proof: For a finite list, inductively intersect the first step's open domain with the
preimage of the remaining steps' domain under (η,x) ↦ (η,first η x). The step's
analyticity gives continuity on its open domain, hence this intersection is open.
At η=0 every step is identity on [a,b], so the intersection contains {0}×[a,b].
Compose the analytic germs, append the word legality proofs, and use the supplied
representation equalities to identify every word with its chart expression. The
reversed list cancels the final step first. Its inverse is legal at the moving image
by the supplied one-step inverse clause. Induction therefore proves the reverse-word
legality, representation equality, and inverse identity at the moving output.

Choose the open V supplied for χ. The outer coordinate change has domain χ(V),
which is open, and contains J. Its inverse is analytic there. Restrict each list domain
by pulling back through (η,z) ↦ (η,χ.symm z), and also require its output to lie in V.
This additional condition is open and holds at zero. The actual outer words are
Xinv ++ conjugateSequence ++ X; append legality proves their legality, and the
representations on V and χ(V) prove equality with the displayed E and Einv.
This also treats the empty list as the χ.symm/χ round trip.

Apply this construction to the finite inventory of all c.take j and their reversals,
for 0≤j≤length c. Compose the resulting maps in the orders used for every transition
E_j∘Einv_k and its reverse E_k∘Einv_j, pulling back the outer domain at each
composition. Include both orders of each round trip in the inventory. Every map is
identity at zero on J, so all these finitely many open domains still contain {0}×J.
On each resulting domain, successive one-step cancellations give both inverse
identities. The second half of each round trip supplies legality and representation
on the actual moving image; it does not require that image to lie in the final U.
Intersect with χ.target and with the inverse χ-preimages of all used B.source.
These are open conditions containing J, since only finitely many labels occur.

The compactness of J follows from continuity of χ on [a,b]. Its word representation
X is strictly increasing on its legal domain, so J is the nondegenerate closed
interval [χ(a),χ(b)]. The compact product neighborhood lemma now gives a common
positive parameter radius and an open spatial neighborhood of J. Shrink the latter
to a positive open interval U containing J, retaining all domain inclusions.
Joint analyticity follows by restriction. The legal word derivative is positive at
every point, by exists_open_legal_neighborhood. Representation equality on the open U
identifies it with the chart-expression derivative. Finally the mean-value theorem
on the convex interval U proves strict monotonicity for each map and its inverse.

The local atom hypotheses contain word legality and exact inversion and impose no
fixed-compact invariance. The implementation uses RepresentedInverse composition to
retain the moving-image clauses, then applies representedInverse_finite_tube to the
finite sum of the prefix indices and pairs of prefix indices.
-/
theorem finite_path_local_inverse_tube {ι : Type*} (m : ℕ) (c : List (ι × ℝ))
    (B : ι → OpenPartialHomeomorph ℝ ℝ) (χ : OpenPartialHomeomorph ℝ ℝ)
    (W G : ι → PositiveWord) (X Xinv : PositiveWord)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hB : ∀ s ∈ c,
      let f := fun η δ x ↦
        (B s.1).symm ((ExactPowerFlows.word m (-δ) η).eval (B s.1 x))
      Icc a b ⊆ (B s.1).source ∧
      (∀ δ x, x ∈ Icc a b → f 0 δ x = x) ∧
      ∀ δ : ℝ, ∃ S : Set (ℝ × ℝ), IsOpen S ∧
        (∀ x ∈ Icc a b, (0, x) ∈ S) ∧
        ∀ q ∈ S,
          AnalyticAt ℝ (fun r : ℝ × ℝ ↦ f r.1 δ r.2) q ∧
          (ExactPowerFlows.conjugateWord m (W s.1) (G s.1) δ q.1).LegalOn {q.2} ∧
          (ExactPowerFlows.conjugateWord m (W s.1) (G s.1) δ q.1).eval q.2 =
            f q.1 δ q.2 ∧
          (ExactPowerFlows.conjugateWord m (W s.1) (G s.1) (-δ) q.1).LegalOn
            {f q.1 δ q.2} ∧
          (ExactPowerFlows.conjugateWord m (W s.1) (G s.1) (-δ) q.1).eval
            (f q.1 δ q.2) = f q.1 (-δ) (f q.1 δ q.2) ∧
          f q.1 (-δ) (f q.1 δ q.2) = q.2)
    (hχ : Icc a b ⊆ χ.source ∧ χ.target ⊆ Ioi 0 ∧
      AnalyticOnNhd ℝ (fun x ↦ χ x) χ.source ∧
      AnalyticOnNhd ℝ (fun y ↦ χ.symm y) χ.target ∧
      ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧ V ⊆ χ.source ∧
        X.LegalOn V ∧ Xinv.LegalOn (χ '' V) ∧
        EqOn X.eval (fun x ↦ χ x) V ∧
        EqOn Xinv.eval (fun y ↦ χ.symm y) (χ '' V)) :
    let J : Set ℝ := χ '' Icc a b
    let step : ℝ → (ι × ℝ) → ℝ → ℝ := fun η s x ↦
      (B s.1).symm ((ExactPowerFlows.word m (-s.2) η).eval (B s.1 x))
    let run : ℝ → List (ι × ℝ) → ℝ → ℝ := fun η path x ↦
      path.foldl (fun y s ↦ step η s y) x
    let E : ℕ → ℝ → ℝ → ℝ := fun j η z ↦ χ (run η (c.take j) (χ.symm z))
    let Einv : ℕ → ℝ → ℝ → ℝ := fun j η z ↦
      χ (run η (ExactPowerFlows.reverseIncrements (c.take j)) (χ.symm z))
    let EW : ℕ → ℝ → PositiveWord := fun j η ↦
      Xinv ++ ExactPowerFlows.conjugateSequence m W G (c.take j) η ++ X
    let EWInv : ℕ → ℝ → PositiveWord := fun j η ↦
      Xinv ++ ExactPowerFlows.conjugateSequence m W G
        (ExactPowerFlows.reverseIncrements (c.take j)) η ++ X
    let Regular := fun (f g : ℝ → ℝ → ℝ) (W G : ℝ → PositiveWord)
      (ε : ℝ) (U : Set ℝ) ↦
        AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
        AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
        ∀ η : ℝ, |η| < ε →
          (W η).LegalOn U ∧ (G η).LegalOn U ∧
          EqOn (W η).eval (f η) U ∧ EqOn (G η).eval (g η) U ∧
          (W η).LegalOn (g η '' U) ∧ (G η).LegalOn (f η '' U) ∧
          EqOn (W η).eval (f η) (g η '' U) ∧ EqOn (G η).eval (g η) (f η '' U) ∧
          StrictMonoOn (f η) U ∧ StrictMonoOn (g η) U ∧
          (∀ z ∈ U, 0 < deriv (f η) z ∧ 0 < deriv (g η) z) ∧
          (∀ z ∈ U, g η (f η z) = z ∧ f η (g η z) = z)
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ,
      IsOpen U ∧ OrdConnected U ∧ J ⊆ U ∧ U ⊆ Ioi 0 ∧ U ⊆ χ.target ∧
      (∀ s ∈ c, χ.symm '' U ⊆ (B s.1).source) ∧
      (∀ j : ℕ, j ≤ c.length → Regular (E j) (Einv j) (EW j) (EWInv j) ε U) ∧
      (∀ j k : ℕ, j ≤ c.length → k ≤ c.length →
        Regular
          (fun η z ↦ E j η (Einv k η z)) (fun η z ↦ E k η (Einv j η z))
          (fun η ↦ EWInv k η ++ EW j η) (fun η ↦ EWInv j η ++ EW k η) ε U) := by
  classical
  intro J step run E Einv EW EWInv Regular
  obtain ⟨hIχ, hχpos, hχa, hχia, V, hVo, hIV, hVS, hXV, hXiV, heX, heXi⟩ := hχ
  let valid := fun path : List (ι × ℝ) ↦ ∀ s ∈ path, ∃ t ∈ c, t.1 = s.1
  have hrev (path : List (ι × ℝ)) (hp : valid path) :
      valid (ExactPowerFlows.reverseIncrements path) := by
    rintro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hp t (List.mem_reverse.mp ht)
  have hrr (path : List (ι × ℝ)) :
      ExactPowerFlows.reverseIncrements (ExactPowerFlows.reverseIncrements path) = path := by
    simp [ExactPowerFlows.reverseIncrements, List.map_map, Function.comp_def]
  have htake (j : ℕ) : valid (c.take j) := fun s hs ↦
    ⟨s, List.mem_of_mem_take hs, rfl⟩
  have hseq (path : List (ι × ℝ)) (hp : valid path) :
      RepresentedInverse (Icc a b) (fun η x ↦ run η path x)
        (fun η x ↦ run η (ExactPowerFlows.reverseIncrements path) x)
        (fun η ↦ ExactPowerFlows.conjugateSequence m W G path η)
        (fun η ↦ ExactPowerFlows.conjugateSequence m W G
          (ExactPowerFlows.reverseIncrements path) η) := by
    apply representedInverse_sequence (Icc a b) (fun x hx ↦ ha.trans_le hx.1)
      (fun s η x ↦ step η s x)
      (fun s η ↦ ExactPowerFlows.conjugateWord m (W s.1) (G s.1) s.2 η)
      (fun s ↦ (s.1, -s.2)) path
    intro s hs
    obtain ⟨t, ht, he⟩ := hp s hs
    obtain ⟨_, hzero, hlocal⟩ := hB t ht
    simpa only [he, RepresentedInverse, step] using (And.intro (hzero s.2) (hlocal s.2))
  have hpairs (j : ℕ) :
      RepresentedInverse J (E j) (Einv j) (EW j) (EWInv j) ∧
      RepresentedInverse J (Einv j) (E j) (EWInv j) (EW j) := by
    constructor
    · exact (hseq (c.take j) (htake j)).conjugate χ X Xinv V hVo hIV hVS
        hχa hχia hXV hXiV heX heXi
    · simpa only [hrr] using
        (hseq (ExactPowerFlows.reverseIncrements (c.take j)) (hrev _ (htake j))).conjugate
          χ X Xinv V hVo hIV hVS hχa hχia hXV hXiV heX heXi
  let C : Set ℝ := χ.target ∩ ⋂ s : {s // s ∈ c},
    χ.symm ⁻¹' (B s.val.1).source
  have hCo : IsOpen C := by
    have heq : C = ⋂ s : Option {s // s ∈ c},
        match s with
        | none => χ.target
        | some t => χ.target ∩ χ.symm ⁻¹' (B t.val.1).source := by
      ext x
      simp only [C, mem_inter_iff, mem_iInter]
      constructor
      · intro hx s
        cases s with
        | none => exact hx.1
        | some t => exact ⟨hx.1, hx.2 t⟩
      · intro hx
        exact ⟨hx none, fun t ↦ (hx (some t)).2⟩
    rw [heq]
    apply isOpen_iInter_of_finite
    intro s
    cases s with
    | none => exact χ.open_target
    | some s =>
      exact χ.continuousOn_symm.isOpen_inter_preimage χ.open_target (B s.val.1).open_source
  have hJC : J ⊆ C := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨χ.map_source (hIχ hx), mem_iInter.mpr ?_⟩
    intro s
    change χ.symm (χ x) ∈ (B s.val.1).source
    rw [χ.left_inv (hIχ hx)]
    exact (hB s.val s.property).1 hx
  have hCp : C ⊆ Ioi 0 := fun z hz ↦ hχpos hz.1
  have hXC : StrictMonoOn X.eval (Icc a b) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := PositiveWord.word_legal_domain X
    exact hm.mono (fun x hx ↦ hXV.mono (singleton_subset_iff.mpr (hIV hx)))
  have hχm : StrictMonoOn (fun x ↦ χ x) (Icc a b) := by
    intro x hx y hy hxy
    rw [← heX (hIV hx), ← heX (hIV hy)]
    exact hXC hx hy hxy
  have hJ : J = Icc (χ a) (χ b) :=
    (χ.continuousOn.mono hIχ).image_Icc_of_monotoneOn hab.le hχm.monotoneOn
  have habχ : χ a ≤ χ b := (hχm (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab).le
  let Index := Fin (c.length + 1) ⊕ (Fin (c.length + 1) × Fin (c.length + 1))
  let f : Index → ℝ → ℝ → ℝ := fun i ↦ match i with
    | .inl j => E j
    | .inr (j, k) => fun η z ↦ E j η (Einv k η z)
  let g : Index → ℝ → ℝ → ℝ := fun i ↦ match i with
    | .inl j => Einv j
    | .inr (j, k) => fun η z ↦ E k η (Einv j η z)
  let A : Index → ℝ → PositiveWord := fun i ↦ match i with
    | .inl j => EW j
    | .inr (j, k) => fun η ↦ EWInv k η ++ EW j η
  let D : Index → ℝ → PositiveWord := fun i ↦ match i with
    | .inl j => EWInv j
    | .inr (j, k) => fun η ↦ EWInv j η ++ EW k η
  have hfg : ∀ i, RepresentedInverse J (f i) (g i) (A i) (D i) ∧
      RepresentedInverse J (g i) (f i) (D i) (A i) := by
    intro i
    cases i with
    | inl j => exact hpairs j
    | inr jk => exact ⟨(hpairs jk.1).1.comp (hpairs jk.2).2,
        (hpairs jk.2).1.comp (hpairs jk.1).2⟩
  obtain ⟨ε, hε, U, hUo, hUc, hJU, hUC, hreg⟩ :=
    representedInverse_finite_tube (χ a) (χ b) habχ C hCo (hJ ▸ hJC)
      f g A D (fun i ↦ hJ ▸ (hfg i).1) (fun i ↦ hJ ▸ (hfg i).2)
  refine ⟨ε, hε, U, hUo, hUc, hJ ▸ hJU, hUC.trans hCp,
    fun x hx ↦ (hUC hx).1, ?_, ?_, ?_⟩
  · intro s hs
    rintro _ ⟨z, hz, rfl⟩
    exact mem_iInter.mp (hUC hz).2 ⟨s, hs⟩
  · intro j hj
    exact hreg (.inl ⟨j, by omega⟩)
  · intro j k hj hk
    exact hreg (.inr (⟨j, by omega⟩, ⟨k, by omega⟩))

end Hilbert16.FinitePathRegularity
