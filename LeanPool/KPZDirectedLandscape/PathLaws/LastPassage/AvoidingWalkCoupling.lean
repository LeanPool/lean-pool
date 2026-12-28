/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConnectivity
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteStationaryCoupling

/-! Finite synchronous corner-flip coupling for Corwin–Hammond §6. -/

@[expose] public section

namespace PathLaws.AvoidingWalk

private abbrev Proposal (n m : ℕ) := Option (Fin n × Fin (m + 2) × Bool)

private def increment (s : Bool) : ℤ := if s then 2 else -2

private def reverseProposal {n m : ℕ} : Proposal n m → Proposal n m
  | none => none
  | some (i, t, s) => some (i, t, !s)

private theorem reverseProposal_involutive {n m : ℕ} :
    Function.Involutive (@reverseProposal n m) := by
  intro q
  cases q with
  | none => rfl
  | some q => rcases q with ⟨i, t, s⟩; cases s <;> rfl

private noncomputable def applyProposal {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (x : {x : Heights n m // Admissible S b l r p x}) (q : Proposal n m) :
    {x : Heights n m // Admissible S b l r p x} := by
  classical
  cases q with
  | none => exact x
  | some q =>
    rcases q with ⟨i, t, s⟩
    refine ⟨update S b l r p x.val i t (increment s), ?_⟩
    -- Accepted proposals are admissible; rejected proposals retain the old state.
    simp only [update]
    split <;> rename_i haccept
    · exact haccept.2.2
    · exact x.property

private theorem proposal_reverse_of_ne {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (x : {x : Heights n m // Admissible S b l r p x}) (q : Proposal n m)
    (h : applyProposal S b l r p x q ≠ x) :
    applyProposal S b l r p (applyProposal S b l r p x q) (reverseProposal q) = x := by
  classical
  cases q with
  | none => exact (h rfl).elim
  | some q =>
    rcases q with ⟨i, t, s⟩
    have ha : 0 < t.val ∧ t.val < m + 1 ∧
        Admissible S b l r p (propose x.val i t (increment s)) := by
      by_contra hn
      apply h
      apply Subtype.ext
      change update S b l r p x.val i t (increment s) = x.val
      simp only [update, ite_eq_right hn]
    -- The accepted signed move is reversed by the opposite signed move.
    apply Subtype.ext
    change update S b l r p (update S b l r p x.val i t (increment s)) i t
      (increment (!s)) = x.val
    have hs : increment (!s) = -increment s := by cases s <;> rfl
    rw [hs]
    exact update_reverse x.property i t (increment s) ⟨ha.1, ha.2.1⟩ ha.2.2

private noncomputable def proposalKernel {A Q : Type*} [Fintype Q] [DecidableEq A]
    (f : A → Q → A) (x y : A) : ℝ :=
  (∑ q, if f x q = y then (1 : ℝ) else 0) / Fintype.card Q

private theorem proposalKernel_stochastic {A Q : Type*} [Fintype A] [DecidableEq A]
    [Fintype Q] [Nonempty Q] (f : A → Q → A) :
    (proposalKernel f : Matrix A A ℝ) ∈ Matrix.rowStochastic ℝ A := by
  classical
  -- Sum each proposal over its unique resulting state.
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  constructor
  · intro x y
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  · intro x
    -- Interchange the sums and evaluate the unique projected result.
    simp only [proposalKernel, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [Fintype.card_ne_zero]

private theorem proposalKernel_compatible {A B Q : Type*} [Fintype A]
    [Fintype Q] [DecidableEq A] [DecidableEq B] (f : A → Q → A)
    (g : B → Q → B) (π : A → B) (h : ∀ x q, π (f x q) = g (π x) q)
    (x : A) (y : B) :
    ∑ z with π z = y, proposalKernel f x z = proposalKernel g (π x) y := by
  classical
  -- Interchange the sums and evaluate the unique projected result.
  simp only [proposalKernel, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : g (π x) q = y
  · have hp : π (f x q) = y := (h x q).trans hq
    simp [hq, hp]
  · have hp : π (f x q) ≠ y := by simpa [h x q] using hq
    simp [hq, hp]

private theorem proposalKernel_symmetric {A Q : Type*} [Fintype Q] [DecidableEq A]
    (f : A → Q → A) (rev : Q → Q) (hinv : Function.Involutive rev)
    (hrev : ∀ x q, f x q ≠ x → f (f x q) (rev q) = x)
    (x y : A) : proposalKernel f x y = proposalKernel f y x := by
  classical
  -- Reverse the sign to pair all off-diagonal moves.
  by_cases hxy : x = y
  · subst y; rfl
  · let e : Equiv.Perm Q := ⟨rev, rev, hinv, hinv⟩
    unfold proposalKernel
    congr 1
    rw [← Equiv.sum_comp e (fun q => if f y q = x then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro q _
    have heq : f x q = y ↔ f y (rev q) = x := by
      constructor
      · intro h
        have hn : f x q ≠ x := by rw [h]; exact Ne.symm hxy
        simpa [h] using hrev x q hn
      · intro h
        have hn : f y (rev q) ≠ y := by rw [h]; exact hxy
        have hr := hrev y (rev q) hn
        simpa [h, hinv q] using hr
    change (if f x q = y then (1 : ℝ) else 0) =
      (if f y (rev q) = x then 1 else 0)
    simp only [heq]

private theorem proposalKernel_pos {A Q : Type*} [Fintype Q] [Nonempty Q]
    [DecidableEq A] (f : A → Q → A) (x y : A) (q : Q) (h : f x q = y) :
    0 < proposalKernel f x y := by
  classical
  -- The selected proposal contributes one to the numerator.
  apply div_pos _ (by positivity)
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun q => if f x q = y then (1 : ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (Finset.mem_univ q)
  simp only [h, ↓reduceIte] at hle
  linarith

private theorem cornerStep_positive {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (x y : {x : Heights n m // Admissible S b l r p x})
    (h : CornerStep S b l r p x.val y.val) :
    0 < proposalKernel (applyProposal S b l r p) x y := by
  classical
  -- Choose the sign matching the accepted corner flip.
  obtain ⟨i, t, d, hd, _, _, _, _, hy⟩ := h
  rcases hd with rfl | rfl
  · apply proposalKernel_pos _ _ _ (some (i, t, true))
    apply Subtype.ext
    exact hy.symm
  · apply proposalKernel_pos _ _ _ (some (i, t, false))
    apply Subtype.ext
    exact hy.symm

private theorem proposalKernel_connected {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (x y : {x : Heights n m // Admissible S b l r p x}) :
    Relation.ReflTransGen (fun x y => 0 < proposalKernel (applyProposal S b l r p) x y) x y := by
  classical
  -- Lift the height path to the admissible subtype, preserving each edge.
  have path := admissible_connected x.property y.property
  have lift : ∀ {u v : Heights n m}, Relation.ReflTransGen (CornerStep S b l r p) u v →
      ∀ (hu : Admissible S b l r p u) (hv : Admissible S b l r p v),
      Relation.ReflTransGen (fun x y => 0 < proposalKernel (applyProposal S b l r p) x y)
        ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v hp
    induction hp with
    | refl => intro hu hv; exact Relation.ReflTransGen.refl
    | @tail a z hp hs ih =>
      intro hu hv
      have ha : Admissible S b l r p a := by
        obtain ⟨_, _, _, _, _, _, ha, _, _⟩ := hs
        exact ha
      exact (ih hu ha).tail (cornerStep_positive S b l r p ⟨a, ha⟩ ⟨z, hv⟩ hs)
  exact lift path x.property y.property

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: the uniform laws on two
finite admissible bridge ensembles with ordered data admit an ordered coupling. -/
theorem exists_uniform_ordered_coupling {n m : ℕ} (S : Set (Fin (m + 2)))
    (b c : Fin (m + 2) → ℤ) (l r L R : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (hx : ∃ x, Admissible S b l r p x) (hy : ∃ y, Admissible S c L R p y)
    (hl : ∀ i, l i ≤ L i) (hr : ∀ i, r i ≤ R i)
    (hb : ∀ t ∈ S, b t ≤ c t) :
    let A := {x : Heights n m // Admissible S b l r p x}
    let B := {y : Heights n m // Admissible S c L R p y}
    letI : Finite A := finite_admissible S b l r p
    letI : Finite B := finite_admissible S c L R p
    letI : Fintype A := Fintype.ofFinite A
    letI : Fintype B := Fintype.ofFinite B
    let T : Set (A × B) := {z | ∀ i t, z.1.val i t ≤ z.2.val i t}
    letI : Fintype T := Fintype.ofFinite T
    ∃ mass : T → ℝ, (∀ z, 0 ≤ mass z) ∧ (∑ z, mass z = 1) ∧
      (∀ x : A, ∑ z with z.val.1 = x, mass z = (Fintype.card A : ℝ)⁻¹) ∧
      (∀ y : B, ∑ z with z.val.2 = y, mass z = (Fintype.card B : ℝ)⁻¹) := by
  classical
  let A := {x : Heights n m // Admissible S b l r p x}
  let B := {y : Heights n m // Admissible S c L R p y}
  let : Finite A := finite_admissible S b l r p
  let : Finite B := finite_admissible S c L R p
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let T : Set (A × B) := {z | ∀ i t, z.1.val i t ≤ z.2.val i t}
  let : Fintype T := Fintype.ofFinite T
  let : Nonempty A := ⟨⟨hx.choose, hx.choose_spec⟩⟩
  let : Nonempty B := ⟨⟨hy.choose, hy.choose_spec⟩⟩
  -- The least lower bridge is ordered below any upper bridge.
  obtain ⟨x, hxa, hleast⟩ := exists_least_admissible hx
  obtain ⟨y, hya⟩ := hy
  let : Nonempty T := ⟨⟨(⟨x, hxa⟩, ⟨y, hya⟩),
    least_admissible_ordered hxa hya hleast hl hr hb⟩⟩
  let f := applyProposal S b l r p
  let g := applyProposal S c L R p
  -- Apply the same proposal to both bridges; order is preserved.
  let F : T → Proposal n m → T := fun z q =>
    ⟨(f z.val.1 q, g z.val.2 q), by
      cases q with
      | none => exact z.property
      | some q =>
        rcases q with ⟨i, t, s⟩
        exact update_preserves_order S b c l r L R p z.val.1.val z.val.2.val
          z.val.1.property z.val.2.property z.property hb i t (increment s)
          (by cases s <;> simp [increment])⟩
  -- Stationarity and connected symmetric marginals give uniform laws.
  obtain ⟨mass, hm, hsum, _, hfirst, hsecond⟩ :=
    PathLaws.exists_stationary_coupling T (proposalKernel F) (proposalKernel f)
      (proposalKernel g) (proposalKernel_stochastic F) (proposalKernel_stochastic f)
      (proposalKernel_stochastic g)
      (proposalKernel_symmetric f reverseProposal reverseProposal_involutive
        (proposal_reverse_of_ne S b l r p))
      (proposalKernel_symmetric g reverseProposal reverseProposal_involutive
        (proposal_reverse_of_ne S c L R p))
      (proposalKernel_connected S b l r p) (proposalKernel_connected S c L R p)
      (proposalKernel_compatible F f (fun z => z.val.1) (fun _ _ => rfl))
      (proposalKernel_compatible F g (fun z => z.val.2) (fun _ _ => rfl))
  exact ⟨mass, hm, hsum, hfirst, hsecond⟩

private abbrev CappedState {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) :=
  {x : Heights 1 m // Admissible Set.univ b l r p x ∧ ∀ t, x 0 t < g t}

private noncomputable def cappedProposal {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x : CappedState b g p l r) (q : Proposal 1 m) :
    CappedState b g p l r := by
  classical
  let y := applyProposal Set.univ b l r p ⟨x.val, x.property.1⟩ q
  exact if h : ∀ t, y.val 0 t < g t then ⟨y.val, y.property, h⟩ else x

private theorem cappedProposal_reverse_of_ne {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x : CappedState b g p l r) (q : Proposal 1 m)
    (h : cappedProposal b g p l r x q ≠ x) :
    cappedProposal b g p l r (cappedProposal b g p l r x q) (reverseProposal q) = x := by
  classical
  -- A changed capped proposal was accepted by the underlying chain and by the cap.
  let a : {x : Heights 1 m // Admissible Set.univ b l r p x} := ⟨x.val, x.property.1⟩
  let y := applyProposal Set.univ b l r p a q
  have hc : ∀ t, y.val 0 t < g t := by
    by_contra hn
    apply h
    simp [cappedProposal, a, y, hn]
  have hn : y ≠ a := by
    intro he
    apply h
    apply Subtype.ext
    simpa [cappedProposal, a, y, hc] using congrArg Subtype.val he
  have hr := proposal_reverse_of_ne Set.univ b l r p a q hn
  apply Subtype.ext
  simp only [cappedProposal, a, y, dite_eq_left hc]
  have hc' : ∀ t, (applyProposal Set.univ b l r p
      (applyProposal Set.univ b l r p ⟨x.val, x.property.1⟩ q)
      (reverseProposal q)).val 0 t < g t := by
    rw [hr]
    exact x.property.2
  simp only [dite_eq_left hc']
  exact congrArg Subtype.val hr

private theorem downStep_le {m : ℕ} (b p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) {x y : Heights 1 m} (h : DownStep Set.univ b l r p x y) :
    ∀ t, y 0 t ≤ x 0 t := by
  classical
  obtain ⟨i, t, ht0, htlast, _, ha, rfl⟩ := h
  intro s
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [update, ht0, htlast, ha, and_self, ↓reduceIte]
  by_cases hst : s = t
  · subst s; simp [propose]
  · simp [propose, hst]

private theorem downPath_le {m : ℕ} (b p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) {x y : Heights 1 m}
    (h : Relation.ReflTransGen (DownStep Set.univ b l r p) x y) :
    ∀ t, y 0 t ≤ x 0 t := by
  induction h with
  | refl => intro t; exact le_rfl
  | tail _ hs ih => intro t; exact le_trans (downStep_le b p l r hs t) (ih t)

private theorem capped_min_admissible {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x y : CappedState b g p l r) :
    Admissible Set.univ b l r p (fun i t => min (x.val i t) (y.val i t)) ∧
      ∀ t, min (x.val 0 t) (y.val 0 t) < g t := by
  exact ⟨admissible_min x.property.1 y.property.1,
    fun t => lt_of_le_of_lt (min_le_left _ _) (x.property.2 t)⟩

private theorem capped_reaches_lower {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x z : CappedState b g p l r)
    (hord : ∀ i t, z.val i t ≤ x.val i t) :
    Relation.ReflTransGen (fun x y : CappedState b g p l r =>
      DownStep Set.univ b l r p x.val y.val) x z := by
  have hp := reaches_lower x.property.1 z.property.1 hord
  have lift : ∀ {v : Heights 1 m},
      (h : Relation.ReflTransGen (DownStep Set.univ b l r p) x.val v) →
      ∀ (hv : Admissible Set.univ b l r p v) (hc : ∀ t, v 0 t < g t),
      Relation.ReflTransGen (fun x y : CappedState b g p l r =>
        DownStep Set.univ b l r p x.val y.val) x ⟨v, hv, hc⟩ := by
    intro v h
    induction h with
    | refl => intro hv hc; exact Relation.ReflTransGen.refl
    | @tail u v hp hs ih =>
      intro hv hc
      have hu : Admissible Set.univ b l r p u := by
        obtain ⟨_, _, _, _, hu, _, _⟩ := hs
        exact hu
      have huc : ∀ t, u 0 t < g t := fun t =>
        lt_of_le_of_lt (downPath_le b p l r hp t) (x.property.2 t)
      exact (ih hu huc).tail hs
  exact lift hp z.property.1 z.property.2

private theorem capped_downStep_positive {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x y : CappedState b g p l r)
    (h : DownStep Set.univ b l r p x.val y.val) :
    0 < proposalKernel (cappedProposal b g p l r) x y := by
  classical
  obtain ⟨i, t, ht0, htlast, _, ha, hy⟩ := h
  apply proposalKernel_pos _ _ _ (some (i, t, false))
  apply Subtype.ext
  have hc : ∀ s, (update Set.univ b l r p x.val i t (-2)) 0 s < g s := by
    rw [← hy]
    exact y.property.2
  simp only [cappedProposal, applyProposal, increment, Bool.false_eq_true, ↓reduceIte]
  simp only [hc, forall_const, dite_true]
  exact hy.symm

private theorem cappedKernel_connected {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x y : CappedState b g p l r) :
    Relation.ReflTransGen (fun x y => 0 < proposalKernel (cappedProposal b g p l r) x y) x y := by
  classical
  -- Descend each bridge to its common pointwise minimum, which stays capped.
  let z : CappedState b g p l r :=
    ⟨fun i t => min (x.val i t) (y.val i t), capped_min_admissible b g p l r x y⟩
  have hx := capped_reaches_lower b g p l r x z (fun i t => min_le_left _ _)
  have hy := capped_reaches_lower b g p l r y z (fun i t => min_le_right _ _)
  have hd : (fun x y : CappedState b g p l r => DownStep Set.univ b l r p x.val y.val) ≤
      (fun x y => 0 < proposalKernel (cappedProposal b g p l r) x y) := by
    intro u v h
    exact capped_downStep_positive b g p l r u v h
  have hxz := (Relation.ReflTransGen.mono hd) x z hx
  have hyz := (Relation.ReflTransGen.mono hd) y z hy
  -- Reverse the second path using symmetry of capped proposals.
  have hs := proposalKernel_symmetric (cappedProposal b g p l r) reverseProposal
    reverseProposal_involutive (cappedProposal_reverse_of_ne b g p l r)
  have hrev : ∀ {u v : CappedState b g p l r},
      Relation.ReflTransGen (fun x y => 0 < proposalKernel (cappedProposal b g p l r) x y) u v →
      Relation.ReflTransGen (fun x y => 0 < proposalKernel (cappedProposal b g p l r) x y) v u := by
    intro u v hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact Relation.ReflTransGen.head (by rwa [hs]) ih
  exact hxz.trans (hrev hyz)

private theorem proposal_shape {m : ℕ} (b p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (g : Fin (m + 2) → ℤ) (x : CappedState b g p l r)
    (t : Fin (m + 2)) (s : Bool) :
    let v := applyProposal Set.univ b l r p ⟨x.val, x.property.1⟩ (some (0, t, s))
    (∀ u, u ≠ t → v.val 0 u = x.val 0 u) ∧
      (v.val 0 t = x.val 0 t ∨ v.val 0 t = x.val 0 t + increment s) := by
  classical
  simp only [applyProposal]
  simp only [update]
  split
  · constructor
    · intro u hu; simp [propose, hu]
    · simp [propose]
  · simp


private theorem cappedProposal_value {m : ℕ} (b g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (x : CappedState b g p l r) (q : Proposal 1 m)
    (u : Fin (m + 2)) :
    (cappedProposal b g p l r x q).val 0 u =
      if ∀ t, (applyProposal Set.univ b l r p ⟨x.val, x.property.1⟩ q).val 0 t < g t then
        (applyProposal Set.univ b l r p ⟨x.val, x.property.1⟩ q).val 0 u else x.val 0 u := by
  classical
  simp only [cappedProposal]
  split <;> rfl

private theorem cappedProposal_order {m : ℕ} (b c g p : Fin (m + 2) → ℤ)
    (l r : Fin 1 → ℤ) (hbc : ∀ t, b t ≤ c t)
    (x : CappedState b g p l r) (y : CappedState c g p l r)
    (hxy : ∀ t, x.val 0 t ≤ y.val 0 t) (q : Proposal 1 m) :
    ∀ t, (cappedProposal b g p l r x q).val 0 t ≤
      (cappedProposal c g p l r y q).val 0 t := by
  classical
  cases q with
  | none => simpa [cappedProposal, applyProposal] using hxy
  | some q =>
    rcases q with ⟨i, t, s⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let a := applyProposal Set.univ b l r p ⟨x.val, x.property.1⟩ (some (0, t, s))
    let v := applyProposal Set.univ c l r p ⟨y.val, y.property.1⟩ (some (0, t, s))
    have ha := proposal_shape b p l r g x t s
    have hv := proposal_shape c p l r g y t s
    change (∀ u, u ≠ t → a.val 0 u = x.val 0 u) ∧
      (a.val 0 t = x.val 0 t ∨ a.val 0 t = x.val 0 t + increment s) at ha
    change (∀ u, u ≠ t → v.val 0 u = y.val 0 u) ∧
      (v.val 0 t = y.val 0 t ∨ v.val 0 t = y.val 0 t + increment s) at hv
    -- The underlying one-wall synchronous updates are ordered.
    have ho : ∀ u, a.val 0 u ≤ v.val 0 u := by
      intro u
      exact update_preserves_order Set.univ b c l r l r p x.val y.val x.property.1 y.property.1
        (fun j u => by have hj : j = 0 := Subsingleton.elim _ _; simpa [hj] using hxy u)
        (fun u _ => hbc u) 0 t (increment s) (by cases s <;> simp [increment]) 0 u
    -- Only the selected coordinate can change, so it determines each cap check.
    have hac : (∀ u, a.val 0 u < g u) ↔ a.val 0 t < g t := by
      constructor
      · intro h; exact h t
      · intro h u
        by_cases hu : u = t
        · subst u; exact h
        · rw [ha.1 u hu]; exact x.property.2 u
    have hvc : (∀ u, v.val 0 u < g u) ↔ v.val 0 t < g t := by
      constructor
      · intro h; exact h t
      · intro h u
        by_cases hu : u = t
        · subst u; exact h
        · rw [hv.1 u hu]; exact y.property.2 u
    intro u
    rw [cappedProposal_value, cappedProposal_value]
    change (if ∀ u, a.val 0 u < g u then a.val 0 u else x.val 0 u) ≤
      (if ∀ u, v.val 0 u < g u then v.val 0 u else y.val 0 u)
    simp only [hac, hvc]
    by_cases hu : u = t
    · subst u
      -- In the equal-height upward case, the lower one-wall move's rise forces
      -- the upper one-wall move to rise to that same height by `ho`; hence the
      -- common ceiling accepts both moves or suppresses both together.
      have hp := x.property.1.2.2.2.1 0 t
      have hq := y.property.1.2.2.2.1 0 t
      have hx := x.property.2 t
      have hy := y.property.2 t
      have h := hxy t
      have h' := ho t
      have hsx := ha.2
      have hsy := hv.2
      cases s <;> simp only [increment, Bool.false_eq_true, ↓reduceIte] at * <;>
        split <;> split <;> omega
    · rw [ha.1 u hu, hv.1 u hu]
      split <;> split <;> exact hxy u

private theorem finite_capped {m : ℕ} (b g p : Fin (m + 2) → ℤ) (l r : Fin 1 → ℤ) :
    Finite (CappedState b g p l r) := by
  let : Finite {x : Heights 1 m // Admissible Set.univ b l r p x} :=
    finite_admissible Set.univ b l r p
  exact Finite.of_injective (fun x : CappedState b g p l r =>
    (⟨x.val, x.property.1⟩ : {x : Heights 1 m // Admissible Set.univ b l r p x}))
    (fun x y h => by
      apply Subtype.ext
      exact congrArg (fun z : {x : Heights 1 m // Admissible Set.univ b l r p x} => z.val) h)

/-- Finiteness of the literal capped admissible-state subtype, obtained from
`finite_admissible` by forgetting the cap and using the injective inclusion. -/
theorem finite_capped_state {m : ℕ} (b g p : Fin (m + 2) → ℤ) (l r : Fin 1 → ℤ) :
    Finite {x : Heights 1 m // Admissible Set.univ b l r p x ∧ ∀ t, x 0 t < g t} := by
  exact finite_capped b g p l r

private theorem capped_mass {m : ℕ} (b c g p : Fin (m + 2) → ℤ) (l r : Fin 1 → ℤ)
    (hbc : ∀ t, b t ≤ c t) (hy : Nonempty (CappedState c g p l r)) :
    let A := CappedState b g p l r
    let B := CappedState c g p l r
    letI : Finite A := finite_capped b g p l r
    letI : Finite B := finite_capped c g p l r
    letI : Fintype A := Fintype.ofFinite A
    letI : Fintype B := Fintype.ofFinite B
    let T : Set (A × B) := {z | ∀ t, z.1.val 0 t ≤ z.2.val 0 t}
    letI : Fintype T := Fintype.ofFinite T
    ∃ mass : T → ℝ, (∀ z, 0 ≤ mass z) ∧ (∑ z, mass z = 1) ∧
      (∀ x : A, ∑ z with z.val.1 = x, mass z = (Fintype.card A : ℝ)⁻¹) ∧
      (∀ y : B, ∑ z with z.val.2 = y, mass z = (Fintype.card B : ℝ)⁻¹) := by
  classical
  let A := CappedState b g p l r
  let B := CappedState c g p l r
  let : Finite A := finite_capped b g p l r
  let : Finite B := finite_capped c g p l r
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let T : Set (A × B) := {z | ∀ t, z.1.val 0 t ≤ z.2.val 0 t}
  let : Fintype T := Fintype.ofFinite T
  -- The upper feasible state is also feasible for the lower barrier.
  let y : B := Classical.choice hy
  have hyb : Admissible Set.univ b l r p y.val := by
    obtain ⟨hl, hr, hs, hp, hrow, hb⟩ := y.property.1
    exact ⟨hl, hr, hs, hp, hrow, fun i t ht => lt_of_le_of_lt (hbc t) (hb i t ht)⟩
  -- The least lower state lies below that state and therefore obeys the cap.
  obtain ⟨z, hz, hleast⟩ := exists_least_admissible ⟨y.val, hyb⟩
  have hzle : ∀ t, z 0 t ≤ y.val 0 t := fun t => hleast y.val hyb 0 t
  let x : A := ⟨z, hz, fun t => lt_of_le_of_lt (hzle t) (y.property.2 t)⟩
  let : Nonempty A := ⟨x⟩
  let : Nonempty B := hy
  let : Nonempty T := ⟨⟨(x, y), hzle⟩⟩
  let f := cappedProposal b g p l r
  let h := cappedProposal c g p l r
  -- Drive both marginals by the same proposal.
  let F : T → Proposal 1 m → T := fun z q =>
    ⟨(f z.val.1 q, h z.val.2 q), cappedProposal_order b c g p l r hbc z.val.1 z.val.2 z.property q⟩
  obtain ⟨mass, hm, hs, _, hfirst, hsecond⟩ :=
    PathLaws.exists_stationary_coupling T (proposalKernel F) (proposalKernel f)
      (proposalKernel h) (proposalKernel_stochastic F) (proposalKernel_stochastic f)
      (proposalKernel_stochastic h)
      (proposalKernel_symmetric f reverseProposal reverseProposal_involutive
        (cappedProposal_reverse_of_ne b g p l r))
      (proposalKernel_symmetric h reverseProposal reverseProposal_involutive
        (cappedProposal_reverse_of_ne c g p l r))
      (cappedKernel_connected b g p l r) (cappedKernel_connected c g p l r)
      (proposalKernel_compatible F f (fun z => z.val.1) (fun _ _ => rfl))
      (proposalKernel_compatible F h (fun z => z.val.2) (fun _ _ => rfl))
  exact ⟨mass, hm, hs, hfirst, hsecond⟩


/-- A capped finite extension of the synchronous coupling in Corwin–Hammond
§6, Lemmas 2.6–2.7: ordered weights have uniform marginals. -/
theorem exists_uniform_ordered_capped_mass {m : ℕ}
    (b c g p : Fin (m + 2) → ℤ) (l r : Fin 1 → ℤ) (hbc : ∀ t, b t ≤ c t)
    (hy : Nonempty {z : Heights 1 m //
      Admissible Set.univ c l r p z ∧ ∀ t, z 0 t < g t}) :
    let A := {z : Heights 1 m // Admissible Set.univ b l r p z ∧ ∀ t, z 0 t < g t}
    let B := {z : Heights 1 m // Admissible Set.univ c l r p z ∧ ∀ t, z 0 t < g t}
    ∀ [Finite A] [Finite B],
    letI : Fintype A := Fintype.ofFinite A
    letI : Fintype B := Fintype.ofFinite B
    let T : Set (A × B) := {z | ∀ t, z.1.val 0 t ≤ z.2.val 0 t}
    letI : Fintype T := Fintype.ofFinite T
    ∃ mass : T → ℝ, (∀ z, 0 ≤ mass z) ∧ (∑ z, mass z = 1) ∧
      (∀ x : A, ∑ z with z.val.1 = x, mass z = (Fintype.card A : ℝ)⁻¹) ∧
      (∀ y : B, ∑ z with z.val.2 = y, mass z = (Fintype.card B : ℝ)⁻¹) := by
  intro _ _
  exact capped_mass b c g p l r hbc hy

end PathLaws.AvoidingWalk
