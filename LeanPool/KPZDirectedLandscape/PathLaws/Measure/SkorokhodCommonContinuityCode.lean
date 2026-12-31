/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodNestedContinuityPartitions
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodDominatingMixture
public import Mathlib.Data.List.OfFn

/-! # Skorokhod common continuity code -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
namespace PathLaws

/-- A common binary continuity code for the Skorokhod representation cited in
DOV L:Sn-tight. This coding construction is an ingredient of the Lean derivation;
it does not assert the representation itself. -/
theorem exists_common_binary_continuity_code
    {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (P : ProbabilityMeasure S) (Q : ℕ → ProbabilityMeasure S) :
    ∃ (encode : S → ℕ → Bool) (A : Set S),
      Measurable encode ∧ MeasurableSet A ∧ A.Nonempty ∧
      (∀ᵐ x ∂(P : Measure S), x ∈ A) ∧
      (∀ n, ∀ᵐ x ∂(Q n : Measure S), x ∈ A) ∧
      (∀ p : List Bool,
        (P : Measure S) (frontier
          {x | List.ofFn (fun i : Fin p.length => encode x i.val) = p}) = 0) ∧
      (∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ y : S,
        (∀ i < k, encode y i = encode x i) → dist x y < ε) ∧
      InjOn encode A := by
  classical
  -- Put `P` and all the `Q n` in one countable family.
  let μ : ℕ → ProbabilityMeasure S
    | 0 => P
    | n + 1 => Q n
  obtain ⟨ν, hν⟩ := exists_probability_dominating_sequence μ
  have hPν : (P : Measure S) ≪ (ν : Measure S) := by
    simpa [μ] using hν 0
  have hQν (n : ℕ) : (Q n : Measure S) ≪ (ν : Measure S) := by
    simpa [μ] using hν (n + 1)
  -- Common nested continuity labels for the constant sequence `ν, ν, ...`.
  obtain ⟨d, ℓ, hℓmeas, hℓfrontier, hℓshrink⟩ :=
    exists_nested_continuity_labels (P := ν) (Q := fun _ : ℕ => ν) tendsto_const_nhds
  let Sh : S → Prop := fun x =>
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ y : S,
      (∀ i : Fin (m+1), ℓ i.val y = ℓ i.val x) → dist x y < ε
  have hshrink : ∀ᵐ x ∂(ν : Measure S), Sh x := by
    filter_upwards [hℓshrink] with x hx
    intro ε hε
    have hp : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ)^m < ε :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (eventually_lt_nhds hε)
    obtain ⟨m, hm, hmε⟩ := (hx.and hp).exists
    exact ⟨m, fun y hy => lt_trans (hm y hy) hmε⟩
  -- Replace the reference-a.e. shrinking set by a measurable conull set.
  have hbad : (ν : Measure S) {x | ¬Sh x} = 0 := ae_iff.mp hshrink
  obtain ⟨N, hbadN, hNmeas, hNν⟩ :=
    exists_measurable_superset_of_null hbad
  let A : Set S := Nᶜ
  have hAmeas : MeasurableSet A := by
    simpa [A] using hNmeas.compl
  have hAν : ∀ᵐ x ∂(ν : Measure S), x ∈ A := by
    apply ae_iff.mpr
    simpa [A] using hNν
  have hshrinkA : ∀ x ∈ A, Sh x := by
    intro x hx
    by_contra hxs
    have hxN : x ∈ N := hbadN hxs
    exact (show x ∉ N from hx) hxN
  have hAne : A.Nonempty := by
    by_contra h
    have hAe : A = (∅ : Set S) := Set.not_nonempty_iff_eq_empty.mp h
    have hNc : Nᶜ = (∅ : Set S) := by
      simpa [A] using hAe
    have hNu : N = Set.univ := by
      ext x
      have := congrArg (fun T : Set S => x ∈ T) hNc
      simpa using this
    have hzero : (ν : Measure S) Set.univ = 0 := by
      rw [← hNu]
      exact hNν
    simp at hzero
  have hPA : ∀ᵐ x ∂(P : Measure S), x ∈ A :=
    ae_iff.mpr (hPν (ae_iff.mp hAν))
  have hQA : ∀ n, ∀ᵐ x ∂(Q n : Measure S), x ∈ A := by
    intro n
    exact ae_iff.mpr (hQν n (ae_iff.mp hAν))
  -- Put the coordinates `(k, j)` at their distinct `Encodable.encode` indices.
  let b : S → ℕ → Bool := fun x n =>
    match Encodable.decode (α := Σ k, Fin (d k)) n with
    | some q => ℓ q.1 x q.2
    | none => false
  have hbit_meas (k : ℕ) (j : Fin (d k)) :
      Measurable (fun x : S => ℓ k x j) :=
    (measurable_pi_apply j).comp (hℓmeas k)
  have hb_meas : Measurable b := by
    refine Measurable.of_eval (fun n => ?_)
    cases hdec : Encodable.decode (α := Σ k, Fin (d k)) n with
    | none =>
        simpa only [b, hdec] using
          (measurable_const : Measurable (fun _ : S => (false : Bool)))
    | some q =>
        simpa only [b, hdec] using hbit_meas q.1 q.2
  -- Every finite binary-prefix event is a finite union of full level-prefix atoms.
  have hPprefix (p : List Bool) :
      (P : Measure S) (frontier
        {x | List.ofFn (fun i : Fin p.length => b x i.val) = p}) = 0 := by
    -- Choose a level strictly beyond every coordinate occurring in this prefix.
    let f : Fin p.length → ℕ := fun i =>
      match Encodable.decode (α := Σ k, Fin (d k)) i.val with
      | some q => q.1 + 1
      | none => 0
    let K : ℕ := Finset.univ.sup f + 1
    have hK : ∀ i : Fin p.length, ∀ q : Σ k, Fin (d k),
        Encodable.decode (α := Σ k, Fin (d k)) i.val = some q → q.1 < K := by
      intro i q hq
      have hi : f i ≤ Finset.univ.sup f :=
        Finset.le_sup (f := f) (Finset.mem_univ i)
      have hfi : f i = q.1 + 1 := by
        simp only [f, hq]
      dsimp [K]
      omega
    let V : Type _ := (i : Fin K) → (Fin (d i) → Bool)
    let atom : V → Set S := fun v => {x | ∀ i : Fin K, ℓ i.val x = v i}
    have hatom (v : V) :
        (ν : Measure S) (frontier (atom v)) = 0 := by
      have h := (hℓfrontier (K - 1) (by simpa [K] using v)).1
      simpa [atom, V, K] using h
    have hnull : ∀ T : Finset V,
        (ν : Measure S) (frontier (⋃ v ∈ T, atom v)) = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          simp
      | @insert v T hv ih =>
          have hset : (⋃ w ∈ insert v T, atom w) =
              atom v ∪ (⋃ w ∈ T, atom w) := by
            ext x
            simp
          rw [hset]
          exact measure_mono_null ((frontier_union_subset _ _).trans (union_subset_union
            inter_subset_left inter_subset_right))
            (measure_union_null (hatom v) ih)
    -- The value of any tested bit is constant on a full atom.
    have hb_of_mem {v : V} {x y : S}
        (hx : x ∈ atom v) (hy : y ∈ atom v) (i : Fin p.length) :
        b x i.val = b y i.val := by
      cases hdec : Encodable.decode (α := Σ k, Fin (d k)) i.val with
      | none =>
          simp only [b, hdec]
      | some q =>
          have hqK : q.1 < K := hK i q hdec
          have hxq := hx (⟨q.1, hqK⟩ : Fin K)
          have hyq := hy (⟨q.1, hqK⟩ : Fin K)
          simp only [b, hdec, hxq, hyq]
    let good : V → Prop := fun v =>
      ∃ z, z ∈ atom v ∧
        List.ofFn (fun i : Fin p.length => b z i.val) = p
    let T : Finset V := Finset.univ.filter good
    have hE :
        {x | List.ofFn (fun i : Fin p.length => b x i.val) = p} =
          ⋃ v ∈ T, atom v := by
      ext x
      constructor
      · intro hx
        let v : V := fun i => ℓ i.val x
        have hxv : x ∈ atom v := by
          intro i
          rfl
        have hvg : good v := ⟨x, hxv, hx⟩
        have hvT : v ∈ T := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvg⟩
        exact Set.mem_iUnion.mpr
          ⟨v, Set.mem_iUnion.mpr ⟨hvT, hxv⟩⟩
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨v, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨hvT, hxv⟩
        have hvg : good v := (Finset.mem_filter.mp hvT).2
        rcases hvg with ⟨z, hzv, hz⟩
        have hfun : (fun i : Fin p.length => b x i.val) =
            (fun i : Fin p.length => b z i.val) := by
          funext i
          exact hb_of_mem hxv hzv i
        change List.ofFn (fun i : Fin p.length => b x i.val) = p
        rw [hfun]
        exact hz
    rw [hE]
    exact hPν (hnull T)
  -- At a point of `A`, sufficiently many binary coordinates determine any
  -- prescribed finite initial segment of the nested labels.
  have hb_shrink : ∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ y : S,
      (∀ i < k, b y i = b x i) → dist x y < ε := by
    intro x hx ε hε
    obtain ⟨m, hm⟩ := hshrinkA x hx ε hε
    let I := Σ i : Fin (m+1), Fin (d i.val)
    let f : I → ℕ := fun q => Encodable.encode (⟨q.1.val, q.2⟩ : Σ k, Fin (d k))
    refine ⟨Finset.univ.sup f + 1, ?_⟩
    intro y hy
    apply hm y
    intro i
    funext j
    let q : I := ⟨i, j⟩
    have hle : f q ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ q)
    have hbit := hy (f q) (by omega)
    simpa only [f, q, b, Encodable.encodek] using hbit
  refine ⟨b, A, hb_meas, hAmeas, hAne, hPA, hQA,
    hPprefix, hb_shrink, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hdist : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨k, hk⟩ := hb_shrink x hx (dist x y / 2) (by positivity)
  have hlt := hk y (by
    intro i hi
    rw [hxy])
  linarith

end PathLaws
