/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeComponents
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeRepresentationLaw

/-! The backwards endpoint envelope in DV Lemma 7.3, Step 2. Paper row
`i` is represented by the zero-based index `i - 1`. -/

@[expose] public section

open MeasureTheory

namespace PathLaws.LastPassage.AiryBridgeSeparatedEndpoints

open AiryBridgeGraph AiryBridgeComponents AiryBridgeRepresentationLaw

/-- The backwards maximum recursion of DV Lemma 7.3, Step 2. The argument
`r` counts steps upward from the terminal row. -/
noncomputable def envelopeSteps {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) : (r : ℕ) → r ≤ n → ℝ
  | 0, _ => terminal
  | r + 1, hr => max (x ⟨n - (r + 1), by omega⟩ node)
      (envelopeSteps x node s terminal r (by omega) + s)

/-- The zero-based endpoint envelope of DV Lemma 7.3, Step 2. -/
noncomputable def envelope {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (i : Fin n) : ℝ :=
  envelopeSteps x node s terminal (n - i.val) (by omega)

/-- Each step of the envelope in DV Lemma 7.3 dominates its observed height. -/
theorem envelopeSteps_dominates {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (r : ℕ) (hr : r + 1 ≤ n) :
    x ⟨n - (r + 1), by omega⟩ node ≤ envelopeSteps x node s terminal (r + 1) hr := by
  -- The observed height is the first argument of the maximum.
  exact le_max_left _ _

/-- Each step of the envelope in DV Lemma 7.3 is spaced by at least `s`. -/
theorem envelopeSteps_spacing {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (r : ℕ) (hr : r + 1 ≤ n) :
    envelopeSteps x node s terminal r (by omega) + s ≤
      envelopeSteps x node s terminal (r + 1) hr := by
  -- The previous envelope plus the spacing is the other argument.
  exact le_max_right _ _

/-- With no contacts in the first `r` backwards steps, the envelope in DV
Lemma 7.3, Step 2 is the terminal height plus `r` spacings. -/
theorem envelopeSteps_no_contact {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (r : ℕ) (hr : r ≤ n)
    (h : ∀ (q : ℕ) (hq : q + 1 ≤ r),
      envelopeSteps x node s terminal (q + 1) (by omega) ≠
        x ⟨n - (q + 1), by omega⟩ node) :
    envelopeSteps x node s terminal r hr = terminal + (r : ℝ) * s := by
  induction r with
  | zero => simp [envelopeSteps]
  | succ r ih =>
    -- No contact selects the spacing branch of the maximum.
    have hne := h r (by omega)
    have hbranch : envelopeSteps x node s terminal (r + 1) hr =
        envelopeSteps x node s terminal r (by omega) + s := by
      simp only [envelopeSteps] at hne ⊢
      exact max_eq_right (le_of_not_ge (fun hh => hne (max_eq_left hh)))
    rw [hbranch, ih (by omega) (fun q hq => h q (by omega))]
    push_cast
    ring

/-- Between two backwards steps with no contact, the envelope unfolds by
the number of intervening spacings (DV Lemma 7.3, Step 2). -/
theorem envelopeSteps_no_contact_between {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n)
    (h : ∀ (q : ℕ) (_ha : a ≤ q) (_hb : q + 1 ≤ b),
      envelopeSteps x node s terminal (q + 1) (by omega) ≠
        x ⟨n - (q + 1), by omega⟩ node) :
    envelopeSteps x node s terminal b hb =
      envelopeSteps x node s terminal a (by omega) + ((b - a : ℕ) : ℝ) * s := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    -- The last no-contact step selects the spacing branch of the maximum.
    have hne := h b (by omega) (by omega)
    have hbranch : envelopeSteps x node s terminal (b + 1) hb =
        envelopeSteps x node s terminal b (by omega) + s := by
      simp only [envelopeSteps] at hne ⊢
      exact max_eq_right (le_of_not_ge (fun hh => hne (max_eq_left hh)))
    rw [hbranch, ih (by omega) (fun q ha hq => h q ha (by omega))]
    have hd : b + 1 - a = (b - a) + 1 := by omega
    rw [hd, Nat.cast_add, Nat.cast_one]
    ring

/-- An interval of present edges has at most as many rows as its component,
by `walk_iff_all_cuts` and `mem_componentRows_iff_walk` (DV Lemma 7.3,
Step 2). -/
theorem interval_card_le_component {n : ℕ} {δ : ℝ}
    (a : Vertex n 1 → Vertex n 1 → Bool) (x : LegalFiber δ a)
    (c : Fin 1) (i j : Fin n)
    (hedges : ∀ (k : ℕ) (_ : i.val ≤ k) (hk : k < j.val),
      adjacency δ x.val (⟨k, by omega⟩, c) (⟨k + 1, by omega⟩, c) = true) :
    j.val + 1 - i.val ≤ (componentRows a (i, c)).card := by
  classical
  -- Every row in the interval is reached by restricting the edge chain.
  have hsub : Finset.Icc i j ⊆ componentRows a (i, c) := by
    intro r hr
    have hr' := Finset.mem_Icc.mp hr
    apply (mem_componentRows_iff_walk a (i, c) x r).2
    apply (walk_iff_all_cuts δ x.val c hr'.1).2
    intro k hik hkr
    exact hedges k hik (lt_of_lt_of_le hkr hr'.2)
  -- Count the inclusive interval and compare it with the component.
  have hc := Finset.card_le_card hsub
  simpa [Fin.card_Icc] using hc

/-- A bound on the total endpoint drop supplies all adjacent graph edges,
using either endpoint in DOV Definition D:bridge-graph (DV Lemma 7.3,
Step 2). -/
theorem edges_of_endpoint_drop {n : ℕ} (δ : ℝ)
    (x : Fin n → Fin 2 → ℝ) (node : Fin 2) (i j : Fin n)
    (horder : StrictAnti (fun r => x r node))
    (hdrop : x i node - x j node ≤ δ) :
    ∀ (k : ℕ) (_ : i.val ≤ k) (hk : k < j.val),
      adjacency δ x (⟨k, by omega⟩, 0) (⟨k + 1, by omega⟩, 0) = true := by
  intro k hik hkj
  let u : Fin n := ⟨k, by omega⟩
  let v : Fin n := ⟨k + 1, by omega⟩
  -- Monotonicity bounds this adjacent drop by the total drop.
  have hi : x u node ≤ x i node := horder.antitone (by
    exact Fin.le_iff_val_le_val.mpr hik)
  have hj : x j node ≤ x v node := horder.antitone (by
    exact Fin.le_iff_val_le_val.mpr (by dsimp [v]; omega))
  have huv : x v node ≤ x u node := horder.antitone (by
    exact Fin.le_iff_val_le_val.mpr (by dsimp [u, v]; omega))
  have hgap : |x u node - x v node| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith
  -- The edge definition accepts a gap at either of the two nodes.
  fin_cases node <;> simp_all [adjacency, u, v]

/-- A contact cannot be preceded by `m` contact-free steps when every graph
component has at most `m` rows (DV Lemma 7.3, Step 2). -/
theorem contact_distance_lt {n m : ℕ} {Δ s terminal : ℝ}
    (aGraph : Vertex n 1 → Vertex n 1 → Bool)
    (x : LegalFiber (5 * Δ) aGraph) (node : Fin 2)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ n)
    (hs : 0 < s) (hm : (m : ℝ) * s ≤ Δ)
    (hcap : ∀ v, (componentRows aGraph v).card ≤ m)
    (hcontact : envelopeSteps x.val node s terminal a (by omega) =
      x.val ⟨n - a, by omega⟩ node)
    (hfree : ∀ (q : ℕ) (_ : a ≤ q) (_ : q + 1 ≤ b),
      envelopeSteps x.val node s terminal (q + 1) (by omega) ≠
        x.val ⟨n - (q + 1), by omega⟩ node) : b - a < m := by
  by_contra hn
  have hmpos : 0 < m := by
    let v : Vertex n 1 := (⟨n - a, by omega⟩, 0)
    have hv : v.1 ∈ componentRows aGraph v :=
      (mem_componentRows_iff_walk aGraph v x v.1).2 Relation.ReflTransGen.refl
    have hc : 0 < (componentRows aGraph v).card := Finset.card_pos.mpr ⟨v.1, hv⟩
    exact lt_of_lt_of_le hc (hcap v)
  have ham : a + m ≤ b := by omega
  let i : Fin n := ⟨n - (a + m), by omega⟩
  let j : Fin n := ⟨n - a, by omega⟩
  -- Unfold the final m steps immediately above the contact.
  have hunfold := envelopeSteps_no_contact_between x.val node s terminal a (a + m)
    (by omega) (by omega) (fun q hq hq' => hfree q hq (by omega))
  have heq : envelopeSteps x.val node s terminal (a + m) (by omega) =
      x.val j node + (m : ℝ) * s := by
    simpa [hcontact, j] using hunfold
  have hpred : a + m - 1 + 1 = a + m := by omega
  have hdom : x.val i node ≤ envelopeSteps x.val node s terminal (a + m) (by omega) := by
    simpa [i, hpred] using envelopeSteps_dominates x.val node s terminal (a + m - 1) (by omega)
  have hne : envelopeSteps x.val node s terminal (a + m) (by omega) ≠ x.val i node := by
    simpa [i, hpred] using hfree (a + m - 1) (by omega) (by omega)
  have hstrict : x.val i node < envelopeSteps x.val node s terminal (a + m) (by omega) :=
    lt_of_le_of_ne hdom (Ne.symm hne)
  have hdrop : x.val i node - x.val j node < (m : ℝ) * s := by linarith
  have hΔ : 0 ≤ Δ := by
    have : 0 ≤ (m : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs)
    linarith
  -- Every edge in this interval is present, so its m+1 rows lie in one component.
  have hedges := edges_of_endpoint_drop (5 * Δ) x.val node i j (x.property.2 node) (by linarith)
  have hc := interval_card_le_component aGraph x 0 i j hedges
  have hsize : j.val + 1 - i.val = m + 1 := by dsimp [i, j]; omega
  rw [hsize] at hc
  have := le_trans hc (hcap (i, 0))
  omega

/-- A contact at or below the cut bounds the excess envelope height at the
cut by `Δ` (DV Lemma 7.3, Step 2). -/
theorem envelope_excess_lt_of_contact {n m : ℕ} {Δ s terminal : ℝ}
    (aGraph : Vertex n 1 → Vertex n 1 → Bool)
    (x : LegalFiber (5 * Δ) aGraph) (node : Fin 2)
    (b : ℕ) (hbpos : 0 < b) (hb : b ≤ n)
    (hs : 0 < s) (hm : (m : ℝ) * s ≤ Δ)
    (hcap : ∀ v, (componentRows aGraph v).card ≤ m)
    (hexists : ∃ (a : ℕ) (ha : 0 < a) (_ : a ≤ b),
      envelopeSteps x.val node s terminal a (by omega) =
        x.val ⟨n - a, by omega⟩ node) :
    envelopeSteps x.val node s terminal b hb - x.val ⟨n - b, by omega⟩ node < Δ := by
  classical
  -- Choose the nearest contact below the cut by minimizing its step distance.
  have hex : ∃ d : ℕ, ∃ (a : ℕ) (_ : 0 < a) (_ : a ≤ b),
      b - a = d ∧ envelopeSteps x.val node s terminal a (by omega) =
        x.val ⟨n - a, by omega⟩ node := by
    obtain ⟨a, ha, hab, hc⟩ := hexists
    exact ⟨b - a, a, ha, hab, rfl, hc⟩
  let d := Nat.find hex
  obtain ⟨a, ha, hab, hd, hc⟩ := Nat.find_spec hex
  have hfree : ∀ (q : ℕ) (_ : a ≤ q) (_ : q + 1 ≤ b),
      envelopeSteps x.val node s terminal (q + 1) (by omega) ≠
        x.val ⟨n - (q + 1), by omega⟩ node := by
    intro q haq hqb hq
    have hmin := Nat.find_min' hex (show ∃ (r : ℕ) (_ : 0 < r) (_ : r ≤ b),
        b - r = b - (q + 1) ∧ envelopeSteps x.val node s terminal r (by omega) =
          x.val ⟨n - r, by omega⟩ node from ⟨q + 1, by omega, hqb, rfl, hq⟩)
    dsimp [d] at hd
    omega
  -- The component cap bounds the distance to that contact.
  have hdist := contact_distance_lt aGraph x node a b ha hab hb hs hm hcap hc hfree
  have hunfold := envelopeSteps_no_contact_between x.val node s terminal a b hab hb hfree
  have horder : x.val ⟨n - a, by omega⟩ node ≤ x.val ⟨n - b, by omega⟩ node :=
    (x.property.2 node).antitone (Fin.le_iff_val_le_val.mpr (by change n - b ≤ n - a; omega))
  have hcast : ((b - a : ℕ) : ℝ) < m := by exact_mod_cast hdist
  have hmul := mul_lt_mul_of_pos_right hcast hs
  rw [hc] at hunfold
  linarith

/-- The backwards envelope in DV Lemma 7.3, Step 2 is measurable in the
observed endpoint heights. -/
theorem measurable_envelopeSteps {n : ℕ} (node : Fin 2) (s terminal : ℝ)
    (r : ℕ) (hr : r ≤ n) :
    Measurable (fun x : Fin n → Fin 2 → ℝ => envelopeSteps x node s terminal r hr) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    -- A coordinate evaluation and the preceding step are measurable.
    exact ((measurable_pi_apply node).comp (measurable_pi_apply _)).max
      ((ih (by omega)).add measurable_const)

/-- The row-indexed envelope in DV Lemma 7.3, Step 2 is measurable. -/
theorem measurable_envelope {n : ℕ} (node : Fin 2) (s terminal : ℝ) (i : Fin n) :
    Measurable (fun x : Fin n → Fin 2 → ℝ => envelope x node s terminal i) := by
  -- The row-indexed envelope is a fixed backwards step.
  exact measurable_envelopeSteps node s terminal _ _

/-- A strict lower bound above the unfolded value forces a contact, as in
DV Lemma 7.3, equations (58)–(59). -/
theorem contact_of_terminal_bound {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (r : ℕ) (hr : r ≤ n)
    (hbound : terminal + (r : ℝ) * s < envelopeSteps x node s terminal r hr) :
    ∃ (q : ℕ) (hq : q + 1 ≤ r),
      envelopeSteps x node s terminal (q + 1) (by omega) =
        x ⟨n - (q + 1), by omega⟩ node := by
  -- If there were no contact, the backwards recursion would unfold to the
  -- terminal value plus exactly `r` spacings.
  by_contra h
  push Not at h
  have heq := envelopeSteps_no_contact x node s terminal r hr h
  linarith

/-- The raised endpoints clear the row above a `4Δ` cut by `3Δ` at both
nodes, using the terminal comparison in DV Lemma 7.3, (58)–(59), and the
component bound in Step 2. The backwards count `b` puts the cut at the
zero-based row `n - b`. -/
theorem separated_endpoints {n m : ℕ} {Δ s C : ℝ}
    (aGraph : Vertex n 1 → Vertex n 1 → Bool)
    (x : LegalFiber (5 * Δ) aGraph) (terminal : Fin 2 → ℝ)
    (b r : ℕ) (hbpos : 0 < b) (hb : b < n) (hrpos : 0 < r) (hr : r ≤ b)
    (hs : 0 < s) (hm : (m : ℝ) * s ≤ Δ)
    (hcap : ∀ v, (componentRows aGraph v).card ≤ m)
    (hgap : ∀ node : Fin 2,
      4 * Δ ≤ x.val ⟨n - b - 1, by omega⟩ node - x.val ⟨n - b, by omega⟩ node)
    (hsteps : (r : ℝ) * s ≤ C)
    (hreference : ∀ node : Fin 2,
      terminal node + C < x.val ⟨n - r, by omega⟩ node) :
    ∀ node : Fin 2, envelope x.val node s (terminal node) ⟨n - b, by omega⟩ ≤
      x.val ⟨n - b - 1, by omega⟩ node - 3 * Δ := by
  intro node
  -- The terminal comparison forces a contact at or below the cut.
  have hdom : x.val ⟨n - r, by omega⟩ node ≤
      envelopeSteps x.val node s (terminal node) r (by omega) := by
    have heq : r - 1 + 1 = r := by omega
    simpa [heq] using envelopeSteps_dominates x.val node s (terminal node) (r - 1) (by omega)
  have hbound : terminal node + (r : ℝ) * s <
      envelopeSteps x.val node s (terminal node) r (by omega) := by
    linarith [hreference node]
  obtain ⟨q, hq, hcontact⟩ := contact_of_terminal_bound x.val node s (terminal node)
    r (by omega) hbound
  have hexists : ∃ (a : ℕ) (ha : 0 < a) (_ : a ≤ b),
      envelopeSteps x.val node s (terminal node) a (by omega) =
        x.val ⟨n - a, by omega⟩ node := ⟨q + 1, by omega, by omega, hcontact⟩
  -- The component cap controls the excess, and the cut supplies the clearance.
  have hexcess := envelope_excess_lt_of_contact aGraph x node b hbpos (by omega)
    hs hm hcap hexists
  have hrow : envelope x.val node s (terminal node) ⟨n - b, by omega⟩ =
      envelopeSteps x.val node s (terminal node) b (by omega) := by
    simp only [envelope]
    congr 1
    omega
  rw [hrow]
  linarith [hgap node]

end PathLaws.LastPassage.AiryBridgeSeparatedEndpoints
