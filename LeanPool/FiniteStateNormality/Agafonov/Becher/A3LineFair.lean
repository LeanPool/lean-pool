/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Line

/-!
# Universal fairness through line schedules

Álvarez, Becher and Carton, JCSS 103 (2019), Proposition 8. Edge
frequencies of a run are read off the frequencies of its line schedule,
and state fairness for every relabelling of a driver yields edge fairness.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

namespace CompleteDriver

variable {a b : ℕ} {Q R : Type}

open Classical in
private def cursorMap (f : Q → R) (s : Cursors Q) : Cursors R :=
  ⟨f s.state,s.left,s.right⟩

open Classical in
private theorem line_next_project (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (s : Cursors (Option M.LegalEdge)) :
    cursorMap M.lineControl (M.line.next x y s) =
      M.next x y (cursorMap M.lineControl s) := by
  cases h : M.table (M.lineControl s.state) with
  | inl f =>
    simp only [cursorMap, next, M.line_table_left s.state f h, h,
      lineControl_some, edgeDestination, target, Option.getD_some]
  | inr f =>
    simp only [cursorMap, next, M.line_table_right s.state f h, h,
      lineControl_some, edgeDestination, target, Option.getD_some]

open Classical in
private theorem line_run_project (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    cursorMap M.lineControl (M.line.run x y t) = M.run x y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change cursorMap M.lineControl (M.line.next x y (M.line.run x y t)) =
      M.next x y (M.run x y t)
    rw [M.line_next_project, ih]

open Classical in
private theorem target_run_step (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    M.target (M.run x y t).state (M.readLabel x y (M.run x y t)) =
      some (M.run x y (t+1)).state := by
  change M.target (M.run x y t).state (M.readLabel x y (M.run x y t)) =
    some (M.next x y (M.run x y t)).state
  cases h : M.table (M.run x y t).state <;> simp [target, readLabel, next, h]

open Classical in
/-- Lemma 6: the line run at time t+1 records the original edge at t. -/
theorem line_run_edge_iff (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (e : M.LegalEdge) (t : ℕ) :
    (M.line.run x y (t+1)).state = some e ↔
      (M.run x y t).state = e.val.1 ∧ M.readLabel x y (M.run x y t) = e.val.2 := by
  let s := M.line.run x y t
  let r := M.run x y t
  have hp : cursorMap M.lineControl s = r := M.line_run_project x y t
  have hs : M.lineControl s.state = r.state := congrArg Cursors.state hp
  have hl : s.left = r.left := congrArg Cursors.left hp
  have hr : s.right = r.right := congrArg Cursors.right hp
  have hread : M.line.readLabel x y s = M.readLabel x y r := by
    cases h : M.table (M.lineControl s.state) with
    | inl f =>
      have h' : M.table r.state = .inl f := by rw [← hs]; exact h
      simp only [readLabel, M.line_table_left s.state f h, h', hl]
    | inr f =>
      have h' : M.table r.state = .inr f := by rw [← hs]; exact h
      simp only [readLabel, M.line_table_right s.state f h, h', hr]
  calc
    _ ↔ M.line.target s.state (M.line.readLabel x y s) = some (some e) := by
      change (M.line.run x y (t+1)).state = some e ↔
        M.line.target (M.line.run x y t).state
          (M.line.readLabel x y (M.line.run x y t)) = some (some e)
      rw [M.line.target_run_step]
      simp
    _ ↔ _ := by
      rw [M.line_target_edge_iff, Prod.mk.injEq, hs, hread]

open Classical in
private theorem line_edge_frequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (e : M.LegalEdge) (t : ℕ) :
    M.edgeFrequency x y e.val.1 e.val.2 t =
      Algthermo.frequency (fun i => (M.line.run x y (i+1)).state = some e) t := by
  classical
  unfold edgeFrequency Algthermo.frequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (t : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, M.line_run_edge_iff]

open Classical in
private theorem edge_limit_of_line (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (e : M.LegalEdge) (L : ℝ)
    (h : Tendsto (M.line.stateFrequency x y (some e)) atTop (𝓝 L)) :
    Tendsto (M.edgeFrequency x y e.val.1 e.val.2) atTop (𝓝 L) := by
  have hshift := M.line.successor_sub_state_tendsto x y (some e)
  change Tendsto (fun t =>
    Algthermo.frequency (fun i => (M.line.run x y (i+1)).state = some e) t -
      M.line.stateFrequency x y (some e) t) atTop (𝓝 0) at hshift
  have hh := hshift.add h
  rw [zero_add] at hh
  refine hh.congr (fun t => ?_)
  exact (sub_add_cancel
    (Algthermo.frequency (fun i => (M.line.run x y (i+1)).state = some e) t)
    (M.line.stateFrequency x y (some e) t)).trans
    (M.line_edge_frequency x y e t).symm

open Classical in
/-- Finite-control relabeling preserves a complete driver's schedule. -/
def relabel (M : CompleteDriver a b Q) (e : Q ≃ R) : CompleteDriver a b R where
  start := e M.start
  table r := match M.table (e.symm r) with
    | .inl f => .inl (fun c => e (f c))
    | .inr f => .inr (fun c => e (f c))

open Classical in
private theorem relabel_target (M : CompleteDriver a b Q) (e : Q ≃ R)
    (p : Q) (c : Fin a ⊕ Fin b) :
    (M.relabel e).target (e p) c = (M.target p c).map e := by
  cases h : M.table p <;> cases c <;> simp [relabel, target, h]

open Classical in
private theorem relabel_kernel (M : CompleteDriver a b Q) (e : Q ≃ R)
    (p q : Q) : (M.relabel e).kernel (e p) (e q) = M.kernel p q := by
  classical
  cases h : M.table p <;> simp [relabel, kernel, h]

open Classical in
private theorem relabel_adj_iff (M : CompleteDriver a b Q) (e : Q ≃ R)
    (p q : Q) : (M.relabel e).Adj (e p) (e q) ↔ M.Adj p q := by
  simp only [Adj, M.relabel_target]
  constructor
  · rintro ⟨c,hc⟩
    cases ht : M.target p c with
    | none => simp [ht] at hc
    | some r =>
      have hr : r = q := by simpa [ht] using hc
      exact ⟨c,by simp [*]⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,by rw [hc]; rfl⟩

open Classical in
private theorem relabel_reaches_iff (M : CompleteDriver a b Q) (e : Q ≃ R)
    (p q : Q) : (M.relabel e).Reaches (e p) (e q) ↔ M.Reaches p q := by
  constructor
  · intro h
    have hstep (r s : R) (hrs : (M.relabel e).Adj r s) :
        M.Adj (e.symm r) (e.symm s) := by
      apply (M.relabel_adj_iff e (e.symm r) (e.symm s)).mp
      simpa using hrs
    have hh := Relation.ReflTransGen.lift e.symm hstep _ _ h
    change Relation.ReflTransGen M.Adj (e.symm (e p)) (e.symm (e q)) at hh
    change Relation.ReflTransGen M.Adj p q
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact Relation.ReflTransGen.lift e
      (fun r s hrs => (M.relabel_adj_iff e r s).mpr hrs) _ _ h

open Classical in
private theorem relabel_closed_iff (M : CompleteDriver a b Q) (e : Q ≃ R)
    (D : Set R) : (M.relabel e).ClosedClass D ↔ M.ClosedClass (e ⁻¹' D) := by
  constructor
  · intro hD
    obtain ⟨r,hr⟩ := hD.1
    refine ⟨⟨e.symm r, ?_⟩, ?_, ?_⟩
    · change e (e.symm r) ∈ D
      simpa using hr
    · intro p hp q hq
      exact (M.relabel_reaches_iff e p q).mp (hD.2.1 (e p) hp (e q) hq)
    · intro p hp q hq
      exact hD.2.2 (e p) hp (e q) ((M.relabel_adj_iff e p q).mpr hq)
  · intro hC
    obtain ⟨p,hp⟩ := hC.1
    refine ⟨⟨e p,hp⟩, ?_, ?_⟩
    · intro r hr s hs
      have hr' : e.symm r ∈ e ⁻¹' D := by
        change e (e.symm r) ∈ D
        simpa using hr
      have hs' : e.symm s ∈ e ⁻¹' D := by
        change e (e.symm s) ∈ D
        simpa using hs
      have hh := (M.relabel_reaches_iff e (e.symm r) (e.symm s)).mpr
        (hC.2.1 _ hr' _ hs')
      simpa using hh
    · intro r hr s hs
      have hr' : e.symm r ∈ e ⁻¹' D := by
        change e (e.symm r) ∈ D
        simpa using hr
      have hs' : M.Adj (e.symm r) (e.symm s) := by
        apply (M.relabel_adj_iff e (e.symm r) (e.symm s)).mp
        simpa using hs
      have hh := hC.2.2 _ hr' _ hs'
      change e (e.symm s) ∈ D at hh
      simpa using hh

open Classical in
private theorem relabel_pull_weight (M : CompleteDriver a b Q)
    [Fintype Q] [Fintype R] (e : Q ≃ R) (W : R → ℝ)
    (hW : (M.relabel e).ComponentWeight W) :
    M.ComponentWeight (fun p => W (e p)) := by
  classical
  constructor
  · intro C hC
    let D : Set R := {r | e.symm r ∈ C}
    have heC : e ⁻¹' D = C := by
      ext p
      simp [D]
    have hD : (M.relabel e).ClosedClass D := by
      apply (M.relabel_closed_iff e D).mpr
      rw [heC]
      exact hC
    let w : R → ℝ := fun r => if r ∈ D then W r else 0
    have hw : (M.relabel e).ComponentLaw D w := hW.1 D hD
    have he : (fun p => if p ∈ C then W (e p) else 0) = fun p => w (e p) := by
      funext p
      simp [w,D]
    rw [he]
    refine ⟨⟨⟨fun p => hw.1.1.1 (e p), ?_⟩, ?_⟩, ?_, ?_⟩
    · change (∑ p : Q, w (e p)) = 1
      rw [e.sum_comp w]
      exact hw.1.1.2
    · funext p
      change (∑ s : Q, w (e s) * M.kernel s p) = w (e p)
      calc
        _ = ∑ r : R, w r * (M.relabel e).kernel r (e p) :=
          Fintype.sum_equiv e _ _ (fun s => by rw [M.relabel_kernel e s p])
        _ = _ := congrFun hw.1.2 (e p)
    · intro p hp
      apply hw.2.1
      change e.symm (e p) ∈ C
      simpa using hp
    · intro p hp
      apply hw.2.2
      change ¬ e.symm (e p) ∈ C
      simpa using hp
  · intro p hp
    apply hW.2 (e p)
    rintro ⟨D,hD,hd⟩
    exact hp ⟨e ⁻¹' D,(M.relabel_closed_iff e D).mp hD,hd⟩

open Classical in
private theorem relabel_run (M : CompleteDriver a b Q) (e : Q ≃ R)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    (M.relabel e).run x y t = cursorMap e (M.run x y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (M.relabel e).next x y ((M.relabel e).run x y t) =
      cursorMap e (M.next x y (M.run x y t))
    rw [ih]
    cases h : M.table (M.run x y t).state <;>
      simp [relabel, next, cursorMap, h]

open Classical in
private theorem relabel_frequency (M : CompleteDriver a b Q) (e : Q ≃ R)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (t : ℕ) :
    (M.relabel e).stateFrequency x y (e p) t = M.stateFrequency x y p t := by
  classical
  unfold stateFrequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (t : ℝ))
  apply congrArg Finset.card
  ext i
  simp [M.relabel_run e x y i, cursorMap]

open Classical in
private theorem stateFair_of_universal (M : CompleteDriver a b Q)
    [Fintype Q] (x : ℕ → Fin a) (y : ℕ → Fin b) (h : UniversalStateFair x y) :
    M.StateFair x y := by
  classical
  let e := Fintype.equivFin Q
  obtain ⟨W,hW,hfreq⟩ := h _ (M.relabel e)
  refine ⟨fun p => W (e p), M.relabel_pull_weight e W hW, ?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := hp
  have hv : ∃ t, ((M.relabel e).run x y t).state = e p := by
    exact ⟨t,by rw [M.relabel_run]; simp [cursorMap,ht]⟩
  exact (hfreq (e p) hv).congr (fun n => M.relabel_frequency e x y p n)

open Classical in
private theorem edge_unseen_frequency (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (c : Fin a ⊕ Fin b)
    (h : ¬ ∃ t, (M.run x y t).state = p ∧ M.readLabel x y (M.run x y t) = c)
    (t : ℕ) : M.edgeFrequency x y p c t = 0 := by
  classical
  unfold edgeFrequency
  have he : ((Finset.range t).filter (fun i =>
      (M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = c)) = ∅ := by
    ext i
    have hn : ¬ ((M.run x y i).state = p ∧ M.readLabel x y (M.run x y i) = c) :=
      fun hi => h ⟨i,hi⟩
    simp [hn]
  rw [he]
  simp

open Classical in
private theorem seen_edge_allowed (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (c : Fin a ⊕ Fin b)
    (h : ∃ t, (M.run x y t).state = p ∧ M.readLabel x y (M.run x y t) = c) :
    M.allowed p c := by
  obtain ⟨t,hp,hc⟩ := h
  rw [← hp, ← hc]
  cases ht : M.table (M.run x y t).state <;> simp [allowed, readLabel, ht]

open Classical in
private theorem componentWeight_nonneg (M : CompleteDriver a b Q)
    [Fintype Q] (π : Q → ℝ) (hπ : M.ComponentWeight π) (p : Q) : 0 ≤ π p := by
  classical
  by_cases h : ∃ C, M.ClosedClass C ∧ p ∈ C
  · obtain ⟨C,hC,hp⟩ := h
    have hh := (hπ.1 C hC).2.1 p hp
    change 0 < (if p ∈ C then π p else 0) at hh
    rw [ite_eq_left hp] at hh
    exact hh.le
  · rw [hπ.2 p h]

end CompleteDriver

open Classical in
/-- Proposition 8: test line schedules in addition to the original
schedule. The marginal identity handles legal edges not visited. -/
private theorem universalEdgeFair_of_positive_stateFair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (h : UniversalStateFair x y) :
    UniversalEdgeFair x y := by
  classical
  intro q M
  let : Fintype M.LegalEdge := Fintype.ofFinite _
  obtain ⟨π,hπ,hbase⟩ := h q M
  obtain ⟨le,hle,hline⟩ := M.line.stateFair_of_universal x y h
  have hw := (positiveAlphabetLineWeight_holds a b ha hb q M π le hπ hle).2
  intro p
  let seen : (Fin a ⊕ Fin b) → Prop := fun c =>
    ∃ t, (M.run x y t).state = p ∧ M.readLabel x y (M.run x y t) = c
  by_cases hp : ∃ t, (M.run x y t).state = p
  · let L : ℝ := π p / (M.degree p : ℝ)
    have hL : 0 ≤ L := div_nonneg (M.componentWeight_nonneg π hπ p) (by positivity)
    have hallowed (c : Fin a ⊕ Fin b) (hc : seen c) : M.allowed p c :=
      M.seen_edge_allowed x y p c hc
    have hlim (c : Fin a ⊕ Fin b) :
        Tendsto (M.edgeFrequency x y p c) atTop (𝓝 (if seen c then L else 0)) := by
      by_cases hc : seen c
      · rw [ite_eq_left hc]
        let e : M.LegalEdge := ⟨(p,c),hallowed c hc⟩
        have hvisit : ∃ t, (M.line.run x y t).state = some e := by
          obtain ⟨t,ht⟩ := hc
          exact ⟨t+1,(M.line_run_edge_iff x y e t).mpr ht⟩
        have hh := M.edge_limit_of_line x y e (le (some e)) (hline _ hvisit)
        have he : le (some e) = L := hw e
        rw [he] at hh
        exact hh
      · rw [ite_eq_right hc]
        exact tendsto_const_nhds.congr (fun t => (M.edge_unseen_frequency x y p c hc t).symm)
    have hsum := tendsto_finsetSum Finset.univ (fun c _ => hlim c)
    have hs : Tendsto (M.stateFrequency x y p) atTop
        (𝓝 (∑ c : Fin a ⊕ Fin b, if seen c then L else 0)) :=
      hsum.congr (fun t => M.stateFrequency_eq_sum_edges x y p t)
    have hsval := tendsto_nhds_unique hs (hbase p hp)
    have hd : (M.degree p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (M.degree_pos ha hb p))
    have hall : (∑ c : Fin a ⊕ Fin b, if M.allowed p c then L else 0) = π p := by
      calc
        _ = (M.degree p : ℝ) * L := by
          cases ht : M.table p <;>
            simp [CompleteDriver.allowed, CompleteDriver.degree, ht, nsmul_eq_mul]
        _ = π p * ((M.degree p : ℝ) / (M.degree p : ℝ)) := by
          change (M.degree p : ℝ) * (π p / (M.degree p : ℝ)) = _
          ring
        _ = _ := by rw [div_self hd, mul_one]
    have hdiff (c : Fin a ⊕ Fin b) :
        0 ≤ (if M.allowed p c then L else 0) - (if seen c then L else 0) := by
      by_cases hc : seen c
      · rw [ite_eq_left hc, ite_eq_left (hallowed c hc), sub_self]
      · rw [ite_eq_right hc, sub_zero]
        split
        · exact hL
        · exact le_rfl
    have hz : (∑ c : Fin a ⊕ Fin b,
        ((if M.allowed p c then L else 0) - (if seen c then L else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, hall, hsval, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hdiff c)).mp hz
    refine ⟨L, ?_⟩
    intro c hc
    have hh := hzero c (Finset.mem_univ c)
    rw [ite_eq_left hc] at hh
    have he : (if seen c then L else 0) = L := (sub_eq_zero.mp hh).symm
    have hf := hlim c
    rwa [he] at hf
  · refine ⟨0, ?_⟩
    intro c _
    have hn : ¬ seen c := fun ⟨t,ht,_⟩ => hp ⟨t,ht⟩
    exact tendsto_const_nhds.congr (fun t => (M.edge_unseen_frequency x y p c hn t).symm)

open Classical in
/-- Proposition 8 for arbitrary nonempty finite alphabets. -/
def positiveAlphabetStateEdgeFairStatement : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ (x : ℕ → Fin a) (y : ℕ → Fin b),
    UniversalStateFair x y ↔ UniversalEdgeFair x y

open Classical in
/-- Proposition 8 at nonempty alphabet sizes. Testing the line driver
gives one implication and local balance gives the other. -/
theorem positiveAlphabetStateEdgeFair_holds : positiveAlphabetStateEdgeFairStatement := by
  intro a b ha hb x y
  refine ⟨universalEdgeFair_of_positive_stateFair ha hb x y, ?_⟩
  intro h q M
  obtain ⟨_, _, _, hs, _⟩ :=
    M.localBalanced_fair ha hb x y (M.edgeFair_localBalanced ha hb x y (h q M))
  exact hs

open Classical in
/-- Universal state fairness implies universal edge fairness for bases at least two. -/
theorem universalEdgeFair_of_stateFair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (h : UniversalStateFair x y) :
    UniversalEdgeFair x y :=
  universalEdgeFair_of_positive_stateFair (by omega) (by omega) x y h

open Classical in
/-- Proposition 8: universal state fairness, edge fairness and local
balance are equivalent on complete schedules. -/
theorem stateEdgeFairStatement_holds : stateEdgeFairStatement := by
  intro a b ha hb x y
  exact ⟨⟨universalEdgeFair_of_stateFair ha hb x y,
    universalStateFair_of_edgeFair ha hb x y⟩,
    universalEdgeFair_iff_localBalance ha hb x y⟩

end
end Agafonov.Becher.A3
