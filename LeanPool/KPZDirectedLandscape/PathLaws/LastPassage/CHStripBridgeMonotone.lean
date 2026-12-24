/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkStripInterpolantLimit

/-! # Ordered coupling of strip avoiding bridges -/

@[expose] public section
noncomputable section
namespace PathLaws.DL
open RandomWalk MeasureTheory ProbabilityTheory Filter BrownianBridgeGibbs
open PathLaws.AvoidingWalk PathLaws.LastPassage.AiryBridgeGraph
  PathLaws.LastPassage.AiryBridgeCellGluing
open scoped Topology

private theorem rounded_strip_limit
    (T : ℝ) (hT : 0 < T) (n : ℕ) (a c : ℝ) (ha : 0 ≤ a)
    (wall : ℝ → ℝ) (hw : ContinuousOn wall (Set.Icc 0 T))
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ i, wall 0 < x i) (hyb : ∀ i, wall T < y i) :
    let l := fun m (i : Fin (n + 1)) => endpointSite T m 0 (x i.rev)
    let r := fun m (i : Fin (n + 1)) => endpointSite T m (m + 1) (y i.rev)
    let p := fun (m : ℕ) (t : Fin (m + 2)) => (t.val : ℤ)
    let b := bridgeTimeChange hT
      (⟨fun t : Set.Icc (0 : ℝ) T => wall t.val, hw.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ))
    let A := {X : Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u ∈ stripGapSet a c, (∀ i, b u < X i u) ∧ StrictMono (fun i => X i u)}
    let P := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x i, y i))
    (∀ᶠ m in atTop, (avoidingWalkCarrier (stripMeshSet a c m)
      (fun t => barrierSite T m t.val wall) (l m) (r m) (p m)).Nonempty) ∧
    ∃ N : ℕ, ∃ (K : ℕ → ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)))
      (Klim : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))),
      (∀ k, (K k : Measure _) = Measure.map
        (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X i.rev))
        (avoidingWalkInterpolantLaw T hT (stripMeshSet a c (k + N))
          (fun t => barrierSite T (k + N) t.val wall)
          (l (k + N)) (r (k + N)) (p (k + N)))) ∧
      (Klim : Measure _) = cond P A ∧ Tendsto K atTop (𝓝 Klim) := by
  intro l r p b A P
  -- The rounded displacements enter the walk cone simultaneously in every row.
  have hc : ∀ᶠ m in atTop, ∀ i, |r m i - l m i| ≤ (m + 1 : ℤ) :=
    eventually_all.2 fun i => eventually_endpoint_cone T hT (x i.rev) (y i.rev)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hc
  let m := fun k : ℕ => k + M
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat M
  have hf (k : ℕ) (i : Fin (n + 1)) :
      (walkBridgeCarrier (m k + 1) (r (m k) i - l (m k) i)).Nonempty := by
    -- The terminal parity and the reach bound give positive endpoint mass.
    have he := endpoint_displacement_parity T (m k) (x i.rev) (y i.rev)
    have he' : Even (((m k + 1 : ℕ) : ℤ) + (r (m k) i - l (m k) i)) := by
      obtain ⟨j, hj⟩ := he
      refine ⟨j + (m k + 1 : ℤ), ?_⟩
      dsimp only [l, r]
      push_cast
      omega
    have hz := walkProbability_pos (by
      simpa only [Nat.cast_add, Nat.cast_one] using hM (m k) (Nat.le_add_left _ _) i) he'
    rw [walkProbability] at hz
    apply Finset.card_pos.mp
    change 0 < (Finset.univ.filter
      (fun e : Fin (m k + 1) → Bool => walkPosition e (m k + 1) = r (m k) i - l (m k) i)).card
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn] at hz
    simp at hz
  -- Initial sites are even. Adding the mesh index gives exactly the parity tag.
  have hp (k : ℕ) (i : Fin (n + 1)) (t : Fin (m k + 2)) :
      (l (m k) i + (t.val : ℤ)) % 2 = p (m k) t % 2 :=
    endpointSite_initial_mesh_parity T (m k) (n + 1) (fun i => x i.rev) i t
  -- Both rounded endpoints converge in the original spatial scale.
  have hl (i : Fin (n + 1)) :
      Tendsto (fun k => Real.sqrt (T / (m k + 1)) * (l (m k) i.rev : ℝ)) atTop (𝓝 (x i)) := by
    convert (tendsto_endpointSite T hT (fun _ => 0) (x i)).comp hm using 1
    funext k
    simp only [l, Fin.rev_rev, Function.comp_apply, mul_comm]
  have hr (i : Fin (n + 1)) :
      Tendsto (fun k => Real.sqrt (T / (m k + 1)) * (r (m k) i.rev : ℝ)) atTop (𝓝 (y i)) := by
    convert (tendsto_endpointSite T hT (fun j => j + 1) (y i)).comp hm using 1
    funext k
    simp only [r, Fin.rev_rev, Function.comp_apply, mul_comm]
  obtain ⟨hne, N, K, Klim, hK, hlim, ht⟩ :=
    avoidingWalkInterpolantLaw_selected_mesh_conditioned_weak_limit T hT n a c ha m hm wall hw
      (fun k => l (m k)) (fun k => r (m k)) (fun k => p (m k)) hp hf x y hx hy hl hr hxb hyb
  -- Put the discarded finite prefixes back into the original mesh indexing.
  refine ⟨?_, N + M, K, Klim, fun k => ?_, hlim, ht⟩
  · obtain ⟨J, hJ⟩ := eventually_atTop.mp hne
    apply eventually_atTop.mpr
    refine ⟨J + M, fun k hk => ?_⟩
    have he : m (k - M) = k := by dsimp [m]; omega
    have hs : J ≤ k - M := by omega
    let C := fun j : ℕ => (avoidingWalkCarrier (stripMeshSet a c j)
      (fun t => barrierSite T j t.val wall) (l j) (r j) (p j)).Nonempty
    change C k
    rw [← he]
    exact hJ (k - M) hs
  · let law := fun j : ℕ => Measure.map
      (fun X (i : Fin (n + 1)) => bridgeTimeChange hT (X i.rev))
      (avoidingWalkInterpolantLaw T hT (stripMeshSet a c j)
        (fun t => barrierSite T j t.val wall) (l j) (r j) (p j))
    change (K k : Measure _) = law (k + (N + M))
    rw [← Nat.add_assoc]
    exact hK k


private theorem rounded_strip_coupling_tail
    (T : ℝ) (hT : 0 < T) (n : ℕ) (a c : ℝ) (ha : 0 ≤ a)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, g 0 < X i) (hgY : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) :
    ∃ N : ℕ, ∀ k : ℕ,
      ∃ μ : Measure ((Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) ×
          (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ))),
        IsProbabilityMeasure μ ∧
        Measure.map Prod.fst μ = avoidingWalkInterpolantLaw (m := k + N) T hT (stripMeshSet a c (k +
          N))
          (fun t => barrierSite T (k + N) t.val f)
          (fun i => endpointSite T (k + N) 0 (x i.rev))
          (fun i => endpointSite T (k + N) (k + N + 1) (y i.rev))
          (fun t => (t.val : ℤ)) ∧
        Measure.map Prod.snd μ = avoidingWalkInterpolantLaw (m := k + N) T hT (stripMeshSet a c (k +
          N))
          (fun t => barrierSite T (k + N) t.val g)
          (fun i => endpointSite T (k + N) 0 (X i.rev))
          (fun i => endpointSite T (k + N) (k + N + 1) (Y i.rev))
          (fun t => (t.val : ℤ)) ∧
        μ {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  -- Both actual rounded carriers are nonempty after a common finite prefix.
  have hcarf := (rounded_strip_limit T hT n a c ha f hf
    x y hx hy hfx hfy).1
  have hcarg := (rounded_strip_limit T hT n a c ha g hg
    X Y hX hY hgX hgY).1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcarf.and hcarg)
  refine ⟨N, fun k => ?_⟩
  let m := k + N
  let l := fun i : Fin (n + 1) => endpointSite T m 0 (x i.rev)
  let r := fun i : Fin (n + 1) => endpointSite T m (m + 1) (y i.rev)
  let L := fun i : Fin (n + 1) => endpointSite T m 0 (X i.rev)
  let R := fun i : Fin (n + 1) => endpointSite T m (m + 1) (Y i.rev)
  let b := fun t : Fin (m + 2) => barrierSite T m t.val f
  let d := fun t : Fin (m + 2) => barrierSite T m t.val g
  let p := fun t : Fin (m + 2) => (t.val : ℤ)
  have hcar := hN m (by dsimp [m]; omega)
  have hA : ∃ z, Admissible (stripMeshSet a c m) b l r p z := by
    obtain ⟨e, he⟩ := hcar.1
    exact ⟨((admissibleEquivAvoidingWalkCarrier (stripMeshSet a c m) b l r p).symm ⟨e, he⟩).val,
      ((admissibleEquivAvoidingWalkCarrier (stripMeshSet a c m) b l r p).symm ⟨e, he⟩).property⟩
  have hB : ∃ z, Admissible (stripMeshSet a c m) d L R p z := by
    obtain ⟨e, he⟩ := hcar.2
    exact ⟨((admissibleEquivAvoidingWalkCarrier (stripMeshSet a c m) d L R p).symm ⟨e, he⟩).val,
      ((admissibleEquivAvoidingWalkCarrier (stripMeshSet a c m) d L R p).symm ⟨e, he⟩).property⟩
  -- Common parity rounding preserves endpoint and wall order at each grid node.
  have hl : ∀ i, l i ≤ L i := fun i => bridgeCellSite_mono 0 (by positivity) (hxx i.rev)
  have hr : ∀ i, r i ≤ R i := fun i => bridgeCellSite_mono (m + 1) (by positivity) (hyy i.rev)
  have hw : ∀ t ∈ (stripMeshSet a c m), b t ≤ d t := by
    intro t _
    apply barrierSite_mono T hT m t.val f g
    apply hfg
    have ht := meshTime_mem T hT (m + 1) (by omega) t
    simpa only [meshTime, Nat.cast_add, Nat.cast_one, mul_div_assoc] using ht
  -- Couple the physical interpolants with their full all-times order event.
  exact exists_avoidingWalkInterpolantLaw_ordered_coupling T hT (stripMeshSet a c m) b d l r L R p
    hA hB hl hr hw


/-- The two strip-conditioned bridge laws admit an ordered coupling, as in
Corwin–Hammond Lemma 2.7 and its applications in Lemmas 5.9 and 5.13.
This uses avoidingWalkInterpolantLaw_selected_mesh_conditioned_weak_limit
and exists_avoidingWalkInterpolantLaw_ordered_coupling. -/
theorem brownian_strip_avoiding_bridge_ordered_coupling
    (T : ℝ) (hT : 0 < T) (n : ℕ) (a c : ℝ) (ha : 0 ≤ a)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, g 0 < X i) (hgY : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) :
    let L := Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)
    let A := {Z : L | ∀ u ∈ stripGapSet a c,
      (∀ i, bridgeTimeChange hT (⟨fun t => f t.val, hf.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ)) u < Z i u) ∧ StrictMono (fun i => Z i u)}
    let B := {Z : L | ∀ u ∈ stripGapSet a c,
      (∀ i, bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ :
        C(Set.Icc (0 : ℝ) T, ℝ)) u < Z i u) ∧ StrictMono (fun i => Z i u)}
    ∃ Q : ProbabilityMeasure (L × L),
      (Q.map Prod.fst : Measure L) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))) A ∧
      (Q.map Prod.snd : Measure L) = cond (Measure.pi fun i =>
        unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (X i, Y i))) B ∧
      (Q : Measure (L × L)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro L A B
  -- Choose a common mesh tail for feasibility and both weak limits.
  obtain ⟨N, hN⟩ := rounded_strip_coupling_tail T hT n a c ha f g hf hg
    x y X Y hx hy hX hY hfx hfy hgX hgY hxx hyy hfg
  obtain ⟨Nf, Kf, Lf, hKf, hLf, hf_lim⟩ :=
    (rounded_strip_limit T hT n a c ha f hf
      x y hx hy hfx hfy).2
  obtain ⟨Ng, Kg, Lg, hKg, hLg, hg_lim⟩ :=
    (rounded_strip_limit T hT n a c ha g hg
      X Y hX hY hgX hgY).2
  choose μ hμ hμf hμg hμord using hN
  let (k : ℕ) : IsProbabilityMeasure (μ k) := hμ k
  let Q := fun k => Classical.choose (ordered_coupling_unit_time T hT n
    (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))
  have hQ (k : ℕ) := Classical.choose_spec (ordered_coupling_unit_time T hT n
    (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))
  have hfirst (k : ℕ) : (Q k).map Prod.fst = Kf (k + (N + Ng)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Classical.choose (ordered_coupling_unit_time T hT n
      (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))).map Prod.fst :
        Measure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))) = _
    rw [(hQ k).1, hμf, hKf]
    have he : k + (Nf + Ng) + N = k + (N + Ng) + Nf := by omega
    rw [he]
  have hsecond (k : ℕ) : (Q k).map Prod.snd = Kg (k + (N + Nf)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Classical.choose (ordered_coupling_unit_time T hT n
      (μ (k + (Nf + Ng))) (hμord (k + (Nf + Ng))))).map Prod.snd :
        Measure (Fin (n + 1) → C(Set.Icc (0 : ℝ) 1, ℝ))) = _
    rw [(hQ k).2.1, hμg, hKg]
    have he : k + (Nf + Ng) + N = k + (N + Nf) + Ng := by omega
    rw [he]
  -- Reindex both limits and retain the closed all-times order in a limiting coupling.
  have ht1 : Tendsto (fun k => (Q k).map Prod.fst) atTop (𝓝 Lf) := by
    convert hf_lim.comp (tendsto_add_atTop_nat (N + Ng)) using 1
    funext k
    exact hfirst k
  have ht2 : Tendsto (fun k => (Q k).map Prod.snd) atTop (𝓝 Lg) := by
    convert hg_lim.comp (tendsto_add_atTop_nat (N + Nf)) using 1
    funext k
    exact hsecond k
  obtain ⟨P, hp1, hp2, hpord⟩ := exists_closed_coupling_of_marginal_tendsto
    Q Lf Lg ht1 ht2 _ (isClosed_interpolated_order (n + 1) 1) (fun k => (hQ k).2.2)
  exact ⟨P, by rw [hp1, hLf], by rw [hp2, hLg], hpord⟩

end PathLaws.DL
