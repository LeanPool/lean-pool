/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Mantel

/-!
# Independent neighborhoods and local incidence bounds

For a triangle-free relation on S choose an actual maximizer in S when
S is inhabited. Its neighborhood X is independent. Summing degrees on
X counts edges incident with X once, whereas the sum on S counts each
undirected edge twice. These different conventions are kept explicit.
-/

namespace MaxInd

variable {V : Type}

/-- Ordered edges with their first endpoint in X and second in S.
When X is contained in S this is the sum over X of degrees inside S. -/
@[expose] public noncomputable def cutArcs (L : List V) (H : V → V → Prop)
    (X S : V → Prop) : Nat :=
  tot L (fun x => gate (X x) (sz L (fun y => S y ∧ H x y)))

/-- A uniform bound for degrees on a prescribed set of first endpoints. -/
public theorem cutArcs_le_of_degree (L : List V) (H : V → V → Prop)
    (X S : V → Prop) (d : Nat)
    (hd : ∀ x, X x → sz L (fun y => S y ∧ H x y) ≤ d) :
    cutArcs L H X S ≤ sz L X * d := by
  unfold cutArcs
  rw [← tot_gate L X d]
  apply tot_mono
  intro x
  by_cases hx : X x
  · exact gate_mono (fun h => h) (hd x hx)
  · simp only [gate_no hx, Nat.le_refl]

/-- The maximizer belongs to S even when all its degrees vanish.
Clipping arguments outside S to the given seed ensures this property. -/
public theorem localCutAt (L : List V) (hc : ∀ x, x ∈ L)
    (H : V → V → Prop) (ht : ∀ x y z, H x y → H x z → ¬ H y z)
    (S : V → Prop) (seed : V) (hseed : S seed) :
    ∃ v, S v ∧
      (∀ x, S x → sz L (fun y => S y ∧ H x y) ≤ sz L (fun y => S y ∧ H v y)) ∧
      independent H (fun y => S y ∧ H v y) ∧
      arcs L H S ≤ sz L S * sz L (fun y => S y ∧ H v y) := by
  classical
  let clip := fun x => if S x then x else seed
  let f := fun x => sz L (fun y => S y ∧ H x y)
  obtain ⟨u, hu⟩ := exists_max L hc seed (fun x => f (clip x))
  have hv : S (clip u) := by
    by_cases h : S u
    · simpa only [clip, ite_eq_left h] using h
    · simpa only [clip, ite_eq_right h] using hseed
  have hmax : ∀ x, S x → f x ≤ f (clip u) := by
    intro x hx
    have h : f (clip x) ≤ f (clip u) := hu x
    have he : clip x = x := ite_eq_left hx
    rw [he] at h
    exact h
  refine ⟨clip u, hv, hmax, ?_, ?_⟩
  · intro x y hx hy
    exact ht (clip u) x y hx.2 hy.2
  · exact cutArcs_le_of_degree L H S S (f (clip u)) hmax

/-- An independent subset at least as large as the average degree on
S, stated without division. For empty S take the empty subset itself. -/
public theorem localCut (L : List V) (hc : ∀ x, x ∈ L)
    (H : V → V → Prop) (ht : ∀ x y z, H x y → H x z → ¬ H y z)
    (S : V → Prop) :
    ∃ X : V → Prop, (∀ x, X x → S x) ∧ independent H X ∧
      arcs L H S ≤ sz L S * sz L X := by
  by_cases h : ∃ x, S x
  · obtain ⟨seed, hs⟩ := h
    obtain ⟨v, _, _, hi, ha⟩ := localCutAt L hc H ht S seed hs
    exact ⟨fun y => S y ∧ H v y, fun _ hy => hy.1, hi, ha⟩
  · refine ⟨S, fun _ hx => hx, ?_, ?_⟩
    · intro x y hx
      exact (h ⟨x, hx⟩).elim
    · change cutArcs L H S S ≤ sz L S * sz L S
      apply cutArcs_le_of_degree L H S S (sz L S)
      intro x hx
      exact (h ⟨x, hx⟩).elim

/-- Every S-neighbor of a vertex in X lies outside X. This needs only
independence, and does not assume that the cross graph is complete. -/
public theorem independentCut (L : List V) (H : V → V → Prop)
    (X S : V → Prop) (hsub : ∀ x, X x → S x) (hi : independent H X) :
    cutArcs L H X S ≤ sz L X * (sz L S - sz L X) := by
  have hpart := sz_split L S X
  have he : sz L (fun y => S y ∧ X y) = sz L X := by
    apply sz_congr
    intro y
    exact ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
  rw [he] at hpart
  have hrest : sz L S - sz L X = sz L (fun y => S y ∧ ¬ X y) := by omega
  rw [hrest]
  apply cutArcs_le_of_degree
  intro x hx
  apply sz_mono
  intro y hy
  exact ⟨hy.1, fun h => hi x y hx h hy.2⟩

private theorem quarterProduct (a b : Nat) : a*b ≤ (a+b)*(a+b)/4 := by
  have h : 2 * (a*b + b*a) ≤ (a+b)*(a+b) := by
    rcases Nat.le_total a b with hab | hba
    · have e : b = a + (b-a) := by omega
      rw [e]
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    · have e : a = b + (a-b) := by omega
      rw [e]
      simp only [Nat.mul_add, Nat.add_mul]
      omega
  rw [Nat.mul_comm b a] at h
  omega

/-- One covering block C pays for its edges incident with X, together
with q times its incidences with X. Writing a = |C ∩ X|, the intermediate
bound is a * (|C| - a + q). The final division is on natural numbers. -/
public theorem blockCut (L : List V) (H : V → V → Prop)
    (X C : V → Prop) (hi : independent H X) (q : Nat) :
    cutArcs L H (fun x => C x ∧ X x) C + q * sz L (fun x => C x ∧ X x) ≤
      (sz L C + q) * (sz L C + q) / 4 := by
  let D := fun x => C x ∧ X x
  have hsub : ∀ x, D x → C x := fun _ h => h.1
  have hD : independent H D := fun x y hx hy => hi x y hx.2 hy.2
  have hcut := independentCut L H D C hsub hD
  have hle := sz_mono L hsub
  have hadd : sz L D + (sz L C - sz L D + q) = sz L C + q := by omega
  calc
    cutArcs L H D C + q * sz L D ≤
        sz L D * (sz L C - sz L D) + q * sz L D :=
      Nat.add_le_add hcut (Nat.le_refl _)
    _ = sz L D * (sz L C - sz L D + q) := by
      rw [Nat.mul_comm q (sz L D), Nat.mul_add]
    _ ≤ (sz L D + (sz L C - sz L D + q)) *
        (sz L D + (sz L C - sz L D + q)) / 4 :=
      quarterProduct (sz L D) (sz L C - sz L D + q)
    _ = (sz L C + q) * (sz L C + q) / 4 := by rw [hadd]

/-- A row-by-row form for switching from edge counts to covering blocks. -/
public theorem cutArcs_weighted (L : List V) (H : V → V → Prop)
    (X S : V → Prop) (q : Nat) :
    cutArcs L H X S * q =
      tot L (fun x => tot L (fun y => gate (X x ∧ S y ∧ H x y) q)) := by
  unfold cutArcs
  rw [← tot_mul_right]
  apply tot_congr
  intro x
  rw [← gate_mul_right, ← tot_gate L (fun y => S y ∧ H x y) q, ← tot_gate_const]
  apply tot_congr
  intro y
  exact (gate_and (X x) (S y ∧ H x y) q).symm

/-- Count memberships of points of X in the blocks C p, first by
point and then by block. The block intersection order matches blockCut. -/
public theorem cutIncidenceSwap (L : List V) (X M : V → Prop)
    (C : V → V → Prop) :
    tot L (fun x => gate (X x) (sz L (fun p => M p ∧ C p x))) =
      tot L (fun p => gate (M p) (sz L (fun x => C p x ∧ X x))) := by
  calc
    _ = tot L (fun x => tot L (fun p =>
          gate (X x) (gate (M p ∧ C p x) 1))) := by
      apply tot_congr
      intro x
      exact (tot_gate_const L (X x) (fun p => gate (M p ∧ C p x) 1)).symm
    _ = tot L (fun p => tot L (fun x =>
          gate (X x) (gate (M p ∧ C p x) 1))) :=
      tot_swap L L (fun x p => gate (X x) (gate (M p ∧ C p x) 1))
    _ = _ := by
      apply tot_congr
      intro p
      unfold sz
      rw [← tot_gate_const]
      apply tot_congr
      intro x
      have he : (X x ∧ M p ∧ C p x) ↔ (M p ∧ C p x ∧ X x) :=
        ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
      rw [← gate_and, ← gate_and, propext he]

/-- Sum a lower bound on degree plus incidence count over X. The
coverage multiplicity q multiplies both terms in this lower bound. -/
public theorem cutPressure (L : List V) (H : V → V → Prop)
    (X S : V → Prop) (k : V → Nat) (d q : Nat)
    (hp : ∀ x, X x → d ≤ sz L (fun y => S y ∧ H x y) + k x) :
    q * d * sz L X ≤ cutArcs L H X S * q +
      q * tot L (fun x => gate (X x) (k x)) := by
  have h : sz L X * d ≤ cutArcs L H X S + tot L (fun x => gate (X x) (k x)) := by
    unfold cutArcs
    rw [← tot_gate L X d, ← tot_add]
    apply tot_mono
    intro x
    rw [← gate_add]
    by_cases hx : X x
    · exact gate_mono (fun h => h) (hp x hx)
    · simp only [gate_no hx, Nat.le_refl]
  calc
    q * d * sz L X = q * (sz L X * d) := by
      rw [Nat.mul_assoc, Nat.mul_comm d (sz L X)]
    _ ≤ q * (cutArcs L H X S + tot L (fun x => gate (X x) (k x))) :=
      Nat.mul_le_mul_left q h
    _ = _ := by rw [Nat.mul_add, Nat.mul_comm q (cutArcs L H X S)]

end MaxInd
