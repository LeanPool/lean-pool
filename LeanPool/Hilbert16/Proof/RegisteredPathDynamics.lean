/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Registered Path Dynamics -/

@[expose] public section

namespace Hilbert16.RegisteredPath

open Filter
open scoped BigOperators

private theorem local_flow_admissibility (m : ℕ) (hm : 1 ≤ m)
    (B : OpenPartialHomeomorph ℝ ℝ) (d x : ℝ) (hx : x ∈ B.source) (hpositive : 0 < B x) :
    let Ψ := fun κ η y ↦ (ExactPowerFlows.word m κ η).eval y
    ContinuousAt (fun q : ℝ × ℝ ↦ B.symm (Ψ (-d) q.1 (B q.2))) (0, x) ∧
    ∀ᶠ q : ℝ × ℝ in nhds (0, x), q.2 ∈ B.source ∧
      B q.2 ∈ ExactPowerFlows.domain m (-d) q.1 ∧
      Ψ (-d) q.1 (B q.2) ∈ B.target := by
  intro Ψ
  obtain ⟨_, hscalar, _, _⟩ := ExactPowerFlows.exact_power_flows m hm
  have hz : B x ∈ ExactPowerFlows.domain m (-d) 0 := by
    exact ⟨hpositive, by simpa [ExactPowerFlows.domain] using pow_pos (hpositive) (m + 1)⟩
  have hb : ContinuousAt (fun q : ℝ × ℝ ↦ B q.2) (0, x) :=
    ((B).continuousAt (hx)).comp continuousAt_snd
  have hp₀ : ContinuousAt (fun q : ℝ × ℝ ↦ Ψ (-d) q.1 q.2) (0, B x) :=
    ((hscalar (-d)).2.1 (0, B x) hz).continuousAt
  have hp : ContinuousAt (fun q : ℝ × ℝ ↦ Ψ (-d) q.1 (B q.2)) (0, x) :=
    hp₀.comp_of_eq (f := fun q : ℝ × ℝ ↦ (q.1, B q.2))
      (continuousAt_fst.prodMk hb) rfl
  have hin : Ψ (-d) 0 (B x) ∈ (B).target := by
    have hidentity : Ψ (-d) 0 (B x) = B x := ((hscalar (-d)).2.2.1 (B x) hpositive).1
    rw [hidentity]
    exact (B).map_source (hx)
  refine ⟨((B).symm.continuousAt hin).comp_of_eq
    (f := fun q : ℝ × ℝ ↦ Ψ (-d) q.1 (B q.2)) hp rfl, ?_⟩
  have hsrc : ∀ᶠ q : ℝ × ℝ in nhds (0, x), q.2 ∈ (B).source :=
    continuousAt_snd.preimage_mem_nhds ((B).open_source.mem_nhds (hx))
  have hdom : ∀ᶠ q : ℝ × ℝ in nhds (0, x),
      B q.2 ∈ ExactPowerFlows.domain m (-d) q.1 :=
    (continuousAt_fst.prodMk hb).preimage_mem_nhds ((hscalar (-d)).1.mem_nhds hz)
  have htgt := hp.preimage_mem_nhds ((B).open_target.mem_nhds hin)
  exact hsrc.and (hdom.and htgt)

private theorem same_label_flow_prefix (F : ℝ → ℝ → ℝ → ℝ)
    (Allowed : ℝ → ℝ → ℝ → Prop) (f : ℕ → ℝ) (j : ℕ) (x : ℝ)
    (hlocal : ∀ d, ∀ᶠ q : ℝ × ℝ in nhds (0, x), Allowed d q.1 q.2)
    (hzero : ∀ q : ℝ × ℝ, Allowed 0 q.1 q.2 → F 0 q.1 q.2 = q.2)
    (hcompose : ∀ d₁ d₂ η y, Allowed d₁ η y → Allowed (d₁ + d₂) η y →
      F d₂ η (F d₁ η y) = F (d₁ + d₂) η y) :
    let f₀ := fun i : ℕ ↦ if i = 0 then (0 : ℝ) else f i
    let run := fun η (a : List ℝ) y ↦ a.foldl (fun z d ↦ F d η z) y
    ∀ᶠ q : ℝ × ℝ in nhds (0, x), Allowed (f₀ j) q.1 q.2 ∧
      run q.1 ((List.range j).map (fun k ↦ f (k + 1) - f₀ k)) q.2 =
        F (f₀ j) q.1 q.2 := by
  intro f₀ run
  induction j with
  | zero =>
    filter_upwards [hlocal 0] with q hq
    simpa [f₀, run, hzero q hq] using hq
  | succ j ih =>
    filter_upwards [ih, hlocal (f (j + 1))] with q hq hj
    refine ⟨by simpa [f₀] using hj, ?_⟩
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change F (f (j + 1) - f₀ j) q.1
      (run q.1 ((List.range j).map (fun k ↦ f (k + 1) - f₀ k)) q.2) = _
    rw [hq.2]
    have hs : f₀ j + (f (j + 1) - f₀ j) = f (j + 1) := by ring
    have hh := hcompose (f₀ j) (f (j + 1) - f₀ j) q.1 q.2 hq.1
      (by simpa only [hs] using hj)
    simpa only [hs, f₀, Nat.succ_ne_zero, ite_false] using hh

private theorem group_velocity_coefficients
    (v : Fin 3 → ℝ → ℝ) (a : List (Fin 3 × ℝ)) (x : ℝ) :
        (a.map (fun t ↦ t.2 * v t.1 x)).sum =
          ∑ r : Fin 3, (a.map (fun t ↦ if t.1 = r then t.2 else 0)).sum * v r x := by
  induction a with
  | nil => simp
  | cons t a ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq]

private theorem conjugate_flow_derivative (m : ℕ) (hm : 1 ≤ m) (B : OpenPartialHomeomorph ℝ ℝ)
    (d a : ℝ) (y : ℝ → ℝ) (hy : y 0 ∈ B.source) (hpositive : 0 < B (y 0))
    (hder : 0 < deriv (fun z ↦ B z) (y 0))
    (hb : HasDerivAt (fun z ↦ B z) (deriv (fun z ↦ B z) (y 0)) (y 0)) (hd : HasDerivAt y a 0) :
    HasDerivAt (fun η ↦ B.symm ((ExactPowerFlows.word m (-d) η).eval (B (y η))))
      (a - d * (Real.rpow (B (y 0)) (-(m : ℝ)) / deriv (fun z ↦ B z) (y 0))) 0 := by
  obtain ⟨_, hscalar, _, _⟩ := ExactPowerFlows.exact_power_flows m hm
  have hi := B.hasDerivAt_symm (B.map_source hy) (ne_of_gt hder)
    (by simpa only [B.left_inv hy] using hb)
  have hp := (hscalar (-d)).2.2.2 (fun η ↦ B (y η))
    (deriv (fun z ↦ B z) (y 0) * a) hpositive (hb.comp 0 hd)
  have hpzero : (ExactPowerFlows.word m (-d) 0).eval (B (y 0)) = B (y 0) :=
    ((hscalar (-d)).2.2.1 _ hpositive).1
  have hi' : HasDerivAt (fun z ↦ B.symm z) (deriv (fun z ↦ B z) (y 0))⁻¹
      ((ExactPowerFlows.word m (-d) 0).eval (B (y 0))) := by
    rw [hpzero]; exact hi
  have h := hi'.comp 0 hp
  convert h using 1 <;> try rfl
  field_simp [ne_of_gt hder]
  ring

private theorem conjugate_flow_zero_coefficient (m : ℕ) (hm : 1 ≤ m)
    (B : OpenPartialHomeomorph ℝ ℝ) (η : ℝ) {x : ℝ} (hx : x ∈ B.source) (hpositive : 0 < B x) :
    B.symm ((ExactPowerFlows.word m 0 η).eval (B x)) = x := by
  obtain ⟨hformula, hscalar, _, _⟩ := ExactPowerFlows.exact_power_flows m hm
  have he₁ := (hformula 0 η).2.2.1 (B x)
  have he₂ := (hformula 0 0).2.2.1 (B x)
  have he : (ExactPowerFlows.word m 0 η).eval (B x) = B x :=
    (he₁.trans (by simpa using he₂.symm)).trans ((hscalar 0).2.2.1 _ hpositive).1
  rw [he, B.left_inv hx]

private theorem conjugate_flow_zero_time (m : ℕ) (hm : 1 ≤ m)
    (B : OpenPartialHomeomorph ℝ ℝ) (d : ℝ) {x : ℝ} (hx : x ∈ B.source) (hpositive : 0 < B x) :
    B.symm ((ExactPowerFlows.word m d 0).eval (B x)) = x := by
  obtain ⟨_, hscalar, _, _⟩ := ExactPowerFlows.exact_power_flows m hm
  have h : (ExactPowerFlows.word m d 0).eval (B x) = B x := ((hscalar d).2.2.1 _ hpositive).1
  rw [h, B.left_inv hx]

private theorem conjugate_flow_compose (m : ℕ) (hm : 1 ≤ m) (B : OpenPartialHomeomorph ℝ ℝ)
    {d₁ d₂ η x : ℝ} (h₁ : B x ∈ ExactPowerFlows.domain m (-d₁) η)
    (htarget : (ExactPowerFlows.word m (-d₁) η).eval (B x) ∈ B.target)
    (h₂ : B x ∈ ExactPowerFlows.domain m (-(d₁ + d₂)) η) :
    B.symm ((ExactPowerFlows.word m (-d₂) η).eval
        (B (B.symm ((ExactPowerFlows.word m (-d₁) η).eval (B x))))) =
      B.symm ((ExactPowerFlows.word m (-(d₁ + d₂)) η).eval (B x)) := by
  obtain ⟨_, _, hgroupLaw, _⟩ := ExactPowerFlows.exact_power_flows m hm
  have hsum : -d₁ + -d₂ = -(d₁ + d₂) := by ring
  have hh := (hgroupLaw (-d₁) (-d₂) η (B x) h₁ (by simpa only [hsum] using h₂)).2
  rw [B.right_inv htarget]
  exact congrArg (fun z ↦ B.symm z) (by simpa only [hsum] using hh)

private theorem fold_tendsto_at_zero {ι : Type*} (F : ι → ℝ → ℝ → ℝ → ℝ) (x : ℝ)
    (hzero : ∀ r d, F r d 0 x = x)
    (hcontinuous : ∀ r d, ContinuousAt (fun q : ℝ × ℝ ↦ F r d q.1 q.2) (0, x))
    (a : List (ι × ℝ)) :
    a.foldl (fun y step ↦ F step.1 step.2 0 y) x = x ∧
    ContinuousAt
      (fun q : ℝ × ℝ ↦ a.foldl (fun y step ↦ F step.1 step.2 q.1 y) q.2) (0, x) := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨rfl, continuousAt_snd⟩
  | append_singleton a t ih =>
    refine ⟨by simp [List.foldl_append, ih.1, hzero], ?_⟩
    have he := (hcontinuous t.1 t.2).comp_of_eq
      (f := fun q : ℝ × ℝ ↦ (q.1, a.foldl (fun y step ↦ F step.1 step.2 q.1 y) q.2))
      (continuousAt_fst.prodMk ih.2) (by rw [ih.1])
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil, Function.comp_def] using he

private theorem take_two_block_path {α : Type*} (N : ℕ) (f g : ℕ → α) (u w : α) :
    let s := (List.range N).map f ++ [u, w] ++ (List.range N).map g
    (∀ j ≤ N, s.take j = (List.range j).map f) ∧
    s.take (N + 1) = (List.range N).map f ++ [u] ∧
    ∀ k ≤ N, s.take (N + 2 + k) =
      (List.range N).map f ++ [u, w] ++ (List.range k).map g := by
  intro s
  refine ⟨fun j hj ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · simp [s, List.take_append, ← List.map_take, List.take_range,
      Nat.min_eq_left hj, Nat.sub_eq_zero_of_le hj]
  · simp [s, List.take_append, ← List.map_take, List.take_range]
  · dsimp [s]
    rw [List.take_append, List.take_of_length_le (by simp)]
    simp [← List.map_take, List.take_range, Nat.min_eq_left hk]

/-- Dynamics of the source's finite three-block path, including local folding.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330–348
and 375–378; the analytic portion of DAG node `C06_RegisteredPath`.

Proof: For each chart B r, its source U and target are open positive sets. At parameter
zero the exact power flow is identity and has radicand (B r x)^(m+1)>0. Continuity
therefore gives a neighborhood of (0,x) on which its output remains in the inverse
chart. Induct over the finitely many path prefixes, all identity at zero, and include
every folded partial-sum flow and its chart conditions. Intersect these neighborhoods
and choose a product (-ε,ε)×W, with x∈W⊆U. This proves the asserted simultaneous
legality and makes every cancellation below valid on the same neighborhood.

For a moving input y with y(0)=x and derivative a, B r ∘ y has derivative B r′(x)*a.
C05's moving-input power-flow rule with coefficient -d gives derivative
B r′(x)*a-d*(B r x)^(-m). Differentiate the local inverse identity to get derivative
1/B r′(x) for the inverse at B r x; positivity of B r′ justifies division. The scalar
chain rule gives derivative a-d*v r x for the conjugate. Induction over the list now
gives D j 0 x=x and parameter derivative -G j x. Grouping the finite scalar sum by
its three labels gives G j x=∑ r,C j r*v r x; this grouping can equally be proved by
list induction, adding the contribution of one label at a time.

At z=χ x, χ⁻¹ z is fixed while η varies. The scalar chain rule therefore gives the
parameter derivative -χ′(x)*G j x. The inverse identities identify this with -Gt j z
and give E j 0 z=z. Substitute z=χ x in Gt and divide by χ x>0 to obtain the two
transport identities. No derivative of χ⁻¹ with respect to η occurs.

Finally apply C05's coefficient-addition identity only between flows with the same
label. The first block telescopes from zero to b j, the return -b N cancels it
exactly, and the middle step leaves F 1 δ. The last block telescopes only within
label 2, leaving F 2 (c k) after F 1 δ. At k=0 this last factor is identity. These
identities hold on the already restricted domain, where all intermediate radicands
and inverse-chart inputs are valid. No cross-label commutativity, compact self-map,
or uniform C² estimate is assumed. The original scalar exponent, maps and all
increments remain fixed during parameter differentiation.
-/
theorem path_dynamics (N : ℕ) (hN : 1 ≤ N) (b c : ℕ → ℝ) (δ : ℝ) :
    let Q := 2 * N + 2
    let b₀ := fun i : ℕ ↦ if i = 0 then (0 : ℝ) else b i
    let c₀ := fun i : ℕ ↦ if i = 0 then (0 : ℝ) else c i
    let s : List (Fin 3 × ℝ) :=
      (List.range N).map (fun k ↦ (0, b (k + 1) - b₀ k)) ++
      [(0, -b N), (1, δ)] ++
      (List.range N).map (fun k ↦ (2, c (k + 1) - c₀ k))
    let C := fun (j : ℕ) (r : Fin 3) ↦
      ((s.take j).map (fun a ↦ if a.1 = r then a.2 else 0)).sum
    (∀ (m : ℕ), 1 ≤ m →
      ∀ (B : Fin 3 → OpenPartialHomeomorph ℝ ℝ) (χ : OpenPartialHomeomorph ℝ ℝ)
        (U : Set ℝ), U ⊆ Set.Ioi 0 →
        (∀ r, (B r).source = U ∧ (B r).target ⊆ Set.Ioi 0 ∧
          ContDiffOn ℝ 1 (fun x ↦ B r x) U ∧
          ContDiffOn ℝ 1 (fun y ↦ (B r).symm y) (B r).target ∧
          ∀ x ∈ U, 0 < deriv (fun y ↦ B r y) x) →
        χ.source = U → χ.target ⊆ Set.Ioi 0 →
        ContDiffOn ℝ 1 (fun x ↦ χ x) U →
        ContDiffOn ℝ 1 (fun z ↦ χ.symm z) χ.target →
        (∀ x ∈ U, 0 < deriv (fun y ↦ χ y) x) →
      let Ψ := fun κ η x ↦ (ExactPowerFlows.word m κ η).eval x
      let F := fun (r : Fin 3) d η x ↦ (B r).symm (Ψ (-d) η (B r x))
      let run := fun η (a : List (Fin 3 × ℝ)) x ↦
        a.foldl (fun y step ↦ F step.1 step.2 η y) x
      let D := fun j η x ↦ run η (s.take j) x
      let E := fun j η z ↦ χ (D j η (χ.symm z))
      let v := fun (r : Fin 3) x ↦
        Real.rpow (B r x) (-(m : ℝ)) / deriv (fun y ↦ B r y) x
      let G := fun j x ↦ ((s.take j).map (fun a ↦ a.2 * v a.1 x)).sum
      let Gt := fun j z ↦ deriv (fun y ↦ χ y) (χ.symm z) * G j (χ.symm z)
      let Allowed := fun (r : Fin 3) d η x ↦ x ∈ (B r).source ∧
        B r x ∈ ExactPowerFlows.domain m (-d) η ∧ Ψ (-d) η (B r x) ∈ (B r).target
      let Legal := fun η (a : List (Fin 3 × ℝ)) x ↦
        ∀ k : Fin a.length,
          Allowed (a.get k).1 (a.get k).2 η (run η (a.take k.val) x)
      (∀ j ≤ Q, ∀ x ∈ U,
        D j 0 x = x ∧ G j x = ∑ r : Fin 3, C j r * v r x ∧
        HasDerivAt (fun η ↦ D j η x) (-G j x) 0 ∧
        Gt j (χ x) = deriv (fun y ↦ χ y) x * G j x ∧
        Gt j (χ x) / χ x = (deriv (fun y ↦ χ y) x / χ x) * G j x) ∧
      (∀ j ≤ Q, ∀ z ∈ χ.target,
        E j 0 z = z ∧ HasDerivAt (fun η ↦ E j η z) (-Gt j z) 0) ∧
      (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ,
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ η : ℝ, |η| < ε → ∀ y ∈ W,
          Legal η s y ∧ (∀ j ≤ Q, D j η y ∈ U) ∧
          (∀ j ≤ N, Allowed 0 (b₀ j) η y ∧ D j η y = F 0 (b₀ j) η y) ∧
          D (N + 1) η y = y ∧
          (∀ k ≤ N, Allowed 1 δ η y ∧ Allowed 2 (c₀ k) η (F 1 δ η y) ∧
            D (N + 2 + k) η y = F 2 (c₀ k) η (F 1 δ η y)))) :=
  open Filter in
  by
    classical
    intro Q b₀ c₀ s C m hm B χ U hU hB hχU hχpos hχdiff hχinv hχder
      Ψ F run D E v G Gt Allowed Legal
    have hUopen : IsOpen U := (hB 0).1 ▸ (B 0).open_source
    have hsource (r : Fin 3) {x : ℝ} (hx : x ∈ U) : x ∈ (B r).source := by
      rwa [(hB r).1]
    have hBpos (r : Fin 3) {x : ℝ} (hx : x ∈ U) : 0 < B r x :=
      (hB r).2.1 ((B r).map_source (hsource r hx))
    have hBder (r : Fin 3) {x : ℝ} (hx : x ∈ U) :
        HasDerivAt (fun y ↦ B r y) (deriv (fun y ↦ B r y) x) x :=
      ((hB r).2.2.1.contDiffAt (hUopen.mem_nhds hx)).differentiableAt_one.hasDerivAt
    have hχd {x : ℝ} (hx : x ∈ U) : HasDerivAt (fun y ↦ χ y) (deriv (fun y ↦ χ y) x) x :=
      (hχdiff.contDiffAt (hUopen.mem_nhds hx)).differentiableAt_one.hasDerivAt
    have hzero (r : Fin 3) (d : ℝ) {x : ℝ} (hx : x ∈ U) : F r d 0 x = x :=
      conjugate_flow_zero_time m hm (B r) (-d) (hsource r hx) (hBpos r hx)
    have hmove (r : Fin 3) (d : ℝ) (y : ℝ → ℝ) (a : ℝ)
        (hy : y 0 ∈ U) (hd : HasDerivAt y a 0) :
        HasDerivAt (fun η ↦ F r d η (y η)) (a - d * v r (y 0)) 0 :=
      conjugate_flow_derivative m hm (B r) d a y (hsource r hy) (hBpos r hy)
        ((hB r).2.2.2.2 _ hy) (hBder r hy) hd
    have hrun (a : List (Fin 3 × ℝ)) {x : ℝ} (hx : x ∈ U) :
        run 0 a x = x ∧ HasDerivAt (fun η ↦ run η a x)
          (-((a.map (fun t ↦ t.2 * v t.1 x)).sum)) 0 := by
      induction a using List.reverseRecOn with
      | nil => simpa [run] using hasDerivAt_const (0 : ℝ) x
      | append_singleton a t ih =>
        have hz : run 0 (a ++ [t]) x = x := by
          simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change F t.1 t.2 0 (run 0 a x) = x
          rw [ih.1, hzero t.1 t.2 hx]
        refine ⟨hz, ?_⟩
        have hd := hmove t.1 t.2 (fun η ↦ run η a x)
          (-((a.map (fun t ↦ t.2 * v t.1 x)).sum)) (by simpa only [ih.1] using hx) ih.2
        simpa [run, List.foldl_append, ih.1, sub_eq_add_neg, neg_add, add_comm] using hd
    have hχleft {x : ℝ} (hx : x ∈ U) : χ.symm (χ x) = x :=
      χ.left_inv (hχU.symm ▸ hx)
    have hcoefzero (r : Fin 3) (η : ℝ) {x : ℝ} (hx : x ∈ U) : F r 0 η x = x := by
      simpa only [F, neg_zero] using
        conjugate_flow_zero_coefficient m hm (B r) η (hsource r hx) (hBpos r hx)
    have hcompose (r : Fin 3) (d₁ d₂ η x : ℝ)
        (h₁ : Allowed r d₁ η x) (h₂ : Allowed r (d₁ + d₂) η x) :
        F r d₂ η (F r d₁ η x) = F r (d₁ + d₂) η x :=
      conjugate_flow_compose m hm (B r) h₁.2.1 h₁.2.2 h₂.2.1
    have hlocal (r : Fin 3) (d : ℝ) {x : ℝ} (hx : x ∈ U) :
        ContinuousAt (fun q : ℝ × ℝ ↦ F r d q.1 q.2) (0, x) ∧
        ∀ᶠ q : ℝ × ℝ in nhds (0, x), Allowed r d q.1 q.2 :=
      local_flow_admissibility m hm (B r) d x (hsource r hx) (hBpos r hx)
    have hruncont (a : List (Fin 3 × ℝ)) {x : ℝ} (hx : x ∈ U) :
        ContinuousAt (fun q : ℝ × ℝ ↦ run q.1 a q.2) (0, x) :=
      (fold_tendsto_at_zero F x (fun r d ↦ hzero r d hx) (fun r d ↦ (hlocal r d hx).1) a).2
    have hfold (r : Fin 3) (f : ℕ → ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ U) :
        let f₀ := fun i : ℕ ↦ if i = 0 then (0 : ℝ) else f i
        ∀ᶠ q : ℝ × ℝ in nhds (0, x),
          Allowed r (f₀ j) q.1 q.2 ∧
          run q.1 ((List.range j).map (fun k ↦ (r, f (k + 1) - f₀ k))) q.2 =
            F r (f₀ j) q.1 q.2 := by
      have h :=
        same_label_flow_prefix (F r) (Allowed r) f j x (fun d ↦ (hlocal r d hx).2)
          (fun q hq ↦ hcoefzero r q.1 ((hB r).1 ▸ hq.1)) (hcompose r)
      simpa only [run, List.foldl_map] using h
    refine ⟨?_, ?_, ?_⟩
    · intro j hj x hx
      refine ⟨(hrun (s.take j) hx).1, group_velocity_coefficients v (s.take j) x,
        (hrun (s.take j) hx).2, ?_, ?_⟩
      · simp only [Gt, hχleft hx]
      · simp only [Gt, hχleft hx]; ring
    · intro j hj z hz
      have hx : χ.symm z ∈ U := hχU ▸ χ.map_target hz
      have h := hrun (s.take j) hx
      refine ⟨?_, ?_⟩
      · change χ (run 0 (s.take j) (χ.symm z)) = z
        rw [h.1, χ.right_inv hz]
      · have houter : HasDerivAt (fun y ↦ χ y) (deriv (fun y ↦ χ y) (χ.symm z))
            (run 0 (s.take j) (χ.symm z)) := by rw [h.1]; exact hχd hx
        have hd := houter.comp 0 h.2
        simpa only [E, D, Gt, G, mul_neg, Function.comp_def] using hd
    · intro x hx
      obtain ⟨hfirst, hreturn, hlast⟩ : (∀ j ≤ N, s.take j = _) ∧ s.take (N + 1) = _ ∧
          ∀ k ≤ N, s.take (N + 2 + k) = _ :=
        take_two_block_path N (fun k ↦ ((0 : Fin 3), b (k + 1) - b₀ k))
          (fun k ↦ (2, c (k + 1) - c₀ k)) (0, -b N) (1, δ)
      have hL : ∀ᶠ q : ℝ × ℝ in nhds (0, x), Legal q.1 s q.2 := by
        apply Filter.eventually_all.mpr
        intro k
        have hc := (continuousAt_fst.prodMk (hruncont (s.take k.val) hx))
        have ht : Tendsto (fun q : ℝ × ℝ ↦ (q.1, run q.1 (s.take k.val) q.2))
            (nhds (0, x)) (nhds (0, x)) := by
          simpa only [(hrun (s.take k.val) hx).1] using hc.tendsto
        exact ht.eventually (hlocal (s.get k).1 (s.get k).2 hx).2
      have hD : ∀ᶠ q : ℝ × ℝ in nhds (0, x), ∀ j : Fin (Q + 1), D j q.1 q.2 ∈ U := by
        apply Filter.eventually_all.mpr
        intro j
        have hh : U ∈ nhds (run 0 (s.take j.val) x) := by
          rw [(hrun (s.take j.val) hx).1]
          exact hUopen.mem_nhds hx
        exact (hruncont (s.take j.val) hx).preimage_mem_nhds hh
      have hfirstE : ∀ᶠ q : ℝ × ℝ in nhds (0, x), ∀ j : Fin (N + 1),
          Allowed 0 (b₀ j) q.1 q.2 ∧ D j q.1 q.2 = F 0 (b₀ j) q.1 q.2 := by
        apply Filter.eventually_all.mpr
        intro j
        simpa only [D, hfirst j (by omega)] using hfold 0 b j hx
      have hreturnE : ∀ᶠ q : ℝ × ℝ in nhds (0, x), D (N + 1) q.1 q.2 = q.2 := by
        filter_upwards [hfold 0 b N hx, (hlocal 0 0 hx).2] with q hb hz
        have hN0 : N ≠ 0 := by omega
        have hbN : b₀ N = b N := by simp [b₀, hN0]
        change Allowed 0 (b₀ N) q.1 q.2 ∧ _ at hb
        have hy : q.2 ∈ U := (hB 0).1 ▸ hz.1
        change run q.1 (s.take (N + 1)) q.2 = q.2
        rw [hreturn]
        simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change F 0 (-b N) q.1
          (run q.1 ((List.range N).map (fun k ↦ (0, b (k + 1) - b₀ k))) q.2) = q.2
        rw [hb.2]
        simp only [hN0, ite_false]
        have hh := hcompose 0 (b N) (-b N) q.1 q.2
          (by simpa only [hbN] using hb.1) (by simpa only [add_neg_cancel] using hz)
        simpa only [add_neg_cancel, hcoefzero 0 q.1 hy] using hh
      have hlastE : ∀ᶠ q : ℝ × ℝ in nhds (0, x), ∀ k : Fin (N + 1),
          Allowed 1 δ q.1 q.2 ∧ Allowed 2 (c₀ k) q.1 (F 1 δ q.1 q.2) ∧
          D (N + 2 + k) q.1 q.2 = F 2 (c₀ k) q.1 (F 1 δ q.1 q.2) := by
        apply Filter.eventually_all.mpr
        intro k
        have ht : Tendsto (fun q : ℝ × ℝ ↦ (q.1, F 1 δ q.1 q.2))
            (nhds (0, x)) (nhds (0, x)) := by
          simpa only [hzero 1 δ hx] using
            (continuousAt_fst.prodMk (hlocal 1 δ hx).1).tendsto
        filter_upwards [(hlocal 1 δ hx).2, ht.eventually (hfold 2 c k hx), hreturnE]
          with q hmid htail hret
        refine ⟨hmid, htail.1, ?_⟩
        have he : D (N + 2 + k) q.1 q.2 =
            run q.1 ((List.range k).map (fun i ↦ (2, c (i + 1) - c₀ i)))
              (F 1 δ q.1 (D (N + 1) q.1 q.2)) := by
          simp only [D, hlast k (by omega), hreturn, run, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
        rw [he, hret]
        exact htail.2
      have hall := hL.and (hD.and (hfirstE.and (hreturnE.and hlastE)))
      obtain ⟨A, W, hA, h0A, hW, hxW, hAW⟩ := mem_nhds_prod_iff'.mp hall
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds h0A)
      refine ⟨ε, hε, W ∩ U, hW.inter hUopen, ⟨hxW, hx⟩, Set.inter_subset_right, ?_⟩
      intro η hη y hy
      have hηA : η ∈ A := hεA (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hη)
      obtain ⟨hl, hd, hf, hr, ht⟩ := hAW (show (η, y) ∈ A ×ˢ W from ⟨hηA, hy.1⟩)
      exact ⟨hl, fun j hj ↦ hd ⟨j, by omega⟩, fun j hj ↦ hf ⟨j, by omega⟩,
        hr, fun k hk ↦ ht ⟨k, by omega⟩⟩

end Hilbert16.RegisteredPath
