/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleRateDilation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteReversal
import Mathlib.Tactic

/-! Deterministic short-exit geometry for `eq:BDPstatcoupling`, Brownian tail
route Step 4, and the single-path reversal underlying DOV `L:rev-wm-fact`. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The actual full forward bulk in `eq:BDPstatcoupling`, with rows 1 through n. -/
noncomputable def shortExitBulkProfiles (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : RowProfiles (n.val - 1) :=
  rateOneVerticalProfiles n g ⟨n.val - 1, by have := n.pos; omega⟩

/-- Local bulk row i is original row i+1 at every nonnegative time
(`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem shortExitBulkProfiles_apply (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) (i : Fin (n.val - 1 + 1)) (t : ℝ≥0) :
    shortExitBulkProfiles n g i t = g ⟨i.val + 1, by have := n.pos; omega⟩ t := by
  have hi : n.val - (n.val - 1) + i.val = i.val + 1 := by have := n.pos; omega
  simp only [shortExitBulkProfiles, rateOneVerticalProfiles, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Real.toNNReal_coe, hi]

/-- The ordered bulk interval in Brownian tail route Step 4. -/
def shortExitInterval (u T : ℝ≥0) (hu : u ≤ T) : TimeInterval :=
  ⟨((u : ℝ), (T : ℝ)), hu⟩

/-- The actual forward bulk on ordered nonnegative times (tail route Step 4). -/
noncomputable def shortExitBulkValue (n : ℕ+) (u T : ℝ≥0) (hu : u ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : ℝ :=
  lastPassage (shortExitBulkProfiles n g) (shortExitInterval u T hu)

/-- At zero the bulk is exactly the readout of `brownian_bulk_upper_tail`
(`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem shortExitBulkValue_zero (n : ℕ+) (T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    shortExitBulkValue n 0 T (zero_le) g =
      lastPassage (rateOneVerticalProfiles n g ⟨n.val - 1, by have := n.pos; omega⟩)
        (horizontalInterval T T.val_nonneg) := rfl

/-- Accepted horizontal weak tuples whose first jump is at most p
(`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
def shortExitTuples (n : ℕ+) (p T : ℝ≥0) :=
  {γ : jumpSimplex n.val (horizontalInterval T T.val_nonneg) // γ.val ⟨0, n.pos⟩ ≤ p}

/-- The literal restricted horizontal supremum in Brownian tail route Step 4. -/
noncomputable def Hshort (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : ℝ :=
  sSup (Set.range (fun γ : shortExitTuples n p T =>
    pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
      (horizontalInterval T T.val_nonneg) γ.val))

/-- The subtype presentation is exactly the image of the accepted tuples
with first jump at most p (`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem Hshort_eq_restricted_image (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    Hshort n a p T g = sSup
      ((pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T T.val_nonneg)) '' {γ | γ.val ⟨0, n.pos⟩ ≤ p}) := by
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.val, γ.property, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨γ, hγ⟩, rfl⟩

/-- The zero tuple is a short-exit tuple, including at T=0 and p=0
(`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem shortExitTuples_nonempty (n : ℕ+) (p T : ℝ≥0) :
    Nonempty (shortExitTuples n p T) := by
  refine ⟨⟨⟨fun _ => 0, ⟨⟨fun _ => le_rfl, fun _ => T.val_nonneg⟩, fun _ _ _ => le_rfl⟩⟩,
    p.val_nonneg⟩⟩

/-- The zero tuple makes the restricted length image nonempty
(`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem shortExit_range_nonempty (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    (Set.range (fun γ : shortExitTuples n p T =>
      pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T T.val_nonneg) γ.val)).Nonempty := by
  have := shortExitTuples_nonempty n p T
  exact Set.range_nonempty _

/-- The full compact simplex bounds all restricted lengths
(`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem shortExit_range_bddAbove (n : ℕ+) (a : ℝ) (p T : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    BddAbove (Set.range (fun γ : shortExitTuples n p T =>
      pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T T.val_nonneg) γ.val)) := by
  apply (pathLength_range_compact_bounded_ordinary
    (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
    (horizontalInterval T T.val_nonneg)).2.2.1.mono
  rintro _ ⟨γ, rfl⟩
  exact Set.mem_range_self γ.val

/-- The restricted horizontal readout is measurable in the actual continuous
inputs, without selecting optimizers (`eq:BDPstatcoupling`, tail route Step 4). -/
theorem measurable_Hshort (n : ℕ+) (a : ℝ) (p T : ℝ≥0) :
    Measurable (Hshort n a p T) := by
  have hd : Continuous (rectangleDriftInputs n a) :=
    continuous_pi fun i => (continuous_apply i).add continuous_const
  have hh : Continuous (rateOneHorizontalProfiles n) := by
    apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply i)).add
        continuous_const
  -- Each fixed tuple is a finite sum of continuous evaluations.
  have hc (γ : shortExitTuples n p T) : Continuous (fun g =>
      pathLength (rateOneHorizontalProfiles n (rectangleDriftInputs n a g))
        (horizontalInterval T T.val_nonneg) γ.val) := by
    apply continuous_finsetSum
    intro j _
    exact (((continuous_eval_const _).comp (continuous_apply j)).comp (hh.comp hd)).sub
      (((continuous_eval_const _).comp (continuous_apply j)).comp (hh.comp hd))
  -- The accepted lower-semicontinuous supremum pattern uses compact full-range bounds.
  exact (lowerSemicontinuous_ciSup (shortExit_range_bddAbove n a p T)
    (fun γ => (hc γ).lowerSemicontinuous)).measurable

private def prependTuple {k : ℕ} (u T : ℝ≥0) (hu : u ≤ T)
    (δ : jumpSimplex k (shortExitInterval u T hu)) :
    jumpSimplex (k + 1) (horizontalInterval T T.val_nonneg) :=
  ⟨Fin.cons (u : ℝ) δ.val, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; refine Fin.cases u.val_nonneg (fun j => ?_) i
      exact u.val_nonneg.trans (δ.property.1.1 j)
    · intro i; refine Fin.cases hu (fun j => δ.property.1.2 j) i
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j; refine Fin.cases (fun _ => le_rfl) (fun j' _ => δ.property.1.1 j') j
      · intro j
        refine Fin.cases ?_ (fun j' hij => δ.property.2 (Fin.succ_le_succ_iff.mp hij)) j
        intro hij
        exact False.elim (Nat.not_succ_le_zero i'.val hij)⟩

private theorem endpoints_prepend {k : ℕ} (u T : ℝ≥0) (hu : u ≤ T)
    (δ : jumpSimplex k (shortExitInterval u T hu)) (j : Fin (k + 2)) :
    Simplex.withEndpoints (k + 1) 0 (T : ℝ) (prependTuple u T hu δ).val j.succ =
      Simplex.withEndpoints k (u : ℝ) (T : ℝ) δ.val j := by
  simp only [Simplex.withEndpoints, prependTuple, Fin.cons_succ]
  rw [← Fin.cons_snoc_eq_snoc_cons]

private theorem pathLength_prepend {k : ℕ} (f : RowProfiles (k + 1))
    (u T : ℝ≥0) (hu : u ≤ T) (δ : jumpSimplex k (shortExitInterval u T hu)) :
    pathLength f (horizontalInterval T T.val_nonneg) (prependTuple u T hu δ) =
      f 0 u - f 0 0 + pathLength (fun j => f j.succ) (shortExitInterval u T hu) δ := by
  unfold pathLength
  rw [Fin.sum_univ_succ]
  change _ + (∑ j : Fin (k + 1), (
    f j.succ (Simplex.withEndpoints (k + 1) 0 (T : ℝ)
      (prependTuple u T hu δ).val j.succ.succ) -
    f j.succ (Simplex.withEndpoints (k + 1) 0 (T : ℝ)
      (prependTuple u T hu δ).val j.succ.castSucc))) = _
  simp_rw [show ∀ j : Fin (k + 1), j.succ.castSucc = j.castSucc.succ from fun _ => rfl,
    endpoints_prepend]
  rfl

private theorem restricted_sSup_split {k : ℕ} (f : RowProfiles (k + 1))
    (p T : ℝ≥0) (hp : p ≤ T) :
    sSup (Set.range (fun γ :
      {γ : jumpSimplex (k + 1) (horizontalInterval T T.val_nonneg) // γ.val 0 ≤ p} =>
        pathLength f (horizontalInterval T T.val_nonneg) γ.val)) =
    sSup (Set.range (fun u : {u : ℝ≥0 // u ≤ p} =>
      f 0 u.val - f 0 0 + lastPassage (fun j => f j.succ)
        (shortExitInterval u.val T (u.property.trans hp)))) := by
  let A := {γ : jumpSimplex (k + 1) (horizontalInterval T T.val_nonneg) // γ.val 0 ≤ p}
  let v := fun γ : A => pathLength f (horizontalInterval T T.val_nonneg) γ.val
  let w := fun u : {u : ℝ≥0 // u ≤ p} => f 0 u.val - f 0 0 +
    lastPassage (fun j => f j.succ) (shortExitInterval u.val T (u.property.trans hp))
  have hA : Nonempty A :=
    ⟨⟨⟨fun _ => 0, ⟨⟨fun _ => le_rfl, fun _ => T.val_nonneg⟩, fun _ _ _ => le_rfl⟩⟩, p.val_nonneg⟩⟩
  have hU : Nonempty {u : ℝ≥0 // u ≤ p} := ⟨⟨0, zero_le⟩⟩
  have hb : BddAbove (Set.range v) := by
    apply (pathLength_range_compact_bounded_ordinary f
      (horizontalInterval T T.val_nonneg)).2.2.1.mono
    rintro _ ⟨γ, rfl⟩
    exact Set.mem_range_self γ.val
  -- At each fixed first jump the compact suffix attains its maximum.
  have hcover : Set.range w ⊆ Set.range v := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨δ, hδ, _⟩ := lastPassage_attained_ordinary (fun j => f j.succ)
      (shortExitInterval u.val T (u.property.trans hp))
    refine ⟨⟨prependTuple u.val T (u.property.trans hp) δ, u.property⟩, ?_⟩
    dsimp only [v, w]
    rw [pathLength_prepend, hδ]
  -- Every horizontal tuple restricts to the suffix beginning at its first jump.
  have hbound (γ : A) : ∃ u, v γ ≤ w u := by
    let u : ℝ≥0 := ⟨γ.val.val 0, γ.val.property.1.1 0⟩
    have hu : u ≤ T := γ.val.property.1.2 0
    let δ : jumpSimplex k (shortExitInterval u T hu) := ⟨Fin.tail γ.val.val, by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i; exact γ.val.property.2 (Fin.zero_le i.succ)
      · intro i; exact γ.val.property.1.2 i.succ
      · intro i j hij; exact γ.val.property.2 (Fin.succ_le_succ_iff.mpr hij)⟩
    have hγ : prependTuple u T hu δ = γ.val := by
      apply Subtype.ext
      exact Fin.cons_self_tail γ.val.val
    refine ⟨⟨u, γ.property⟩, ?_⟩
    dsimp only [v, w]
    rw [← hγ, pathLength_prepend]
    exact add_le_add le_rfl (le_csSup
      (pathLength_range_compact_bounded_ordinary (fun j => f j.succ)
        (shortExitInterval u T hu)).2.2.1 (Set.mem_range_self δ))
  -- Cofinality in both directions identifies the literal real suprema.
  change sSup (Set.range v) = sSup (Set.range w)
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty v)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨u, hu⟩ := hbound γ
    exact hu.trans (le_csSup (hb.mono hcover) (Set.mem_range_self u))
  · apply csSup_le (Set.range_nonempty w)
    intro x hx
    exact le_csSup hb (hcover hx)

/-- The reverse bulk keeps exactly the forward profiles and subtracts the
reflected value from its terminal value (DOV `L:rev-wm-fact`, tail route Step 4). -/
def shortExitReverseProfiles {k : ℕ} (T : ℝ≥0) (f : RowProfiles k) : RowProfiles k :=
  fun j => ContinuousMap.const ℝ (f j.rev T) + RZ (T : ℝ) f j

/-- Evaluation of the reverse increment, including its sign and row order
(DOV `L:rev-wm-fact`, Brownian tail route Step 4). -/
theorem shortExitReverseProfiles_apply {k : ℕ} (T : ℝ≥0) (f : RowProfiles k)
    (j : Fin (k + 1)) (t : ℝ) :
    shortExitReverseProfiles T f j t = f j.rev T - f j.rev ((T : ℝ) - t) := rfl

/-- Rowwise terminal constants cancel in each accepted path length
(DOV `L:rev-wm-fact`, Brownian tail route Step 4). -/
theorem pathLength_shortExitReverseProfiles {k : ℕ} (T : ℝ≥0)
    (f : RowProfiles k) (xy : TimeInterval) (γ : jumpSimplex k xy) :
    pathLength (shortExitReverseProfiles T f) xy γ = pathLength (RZ T f) xy γ := by
  apply Finset.sum_congr rfl
  intro j _
  change (f j.rev T + RZ T f j _) - (f j.rev T + RZ T f j _) = _
  ring

/-- Cancellation passes through the literal last-passage supremum
(DOV `L:rev-wm-fact`, Brownian tail route Step 4). -/
theorem lastPassage_shortExitReverseProfiles {k : ℕ} (T : ℝ≥0)
    (f : RowProfiles k) (xy : TimeInterval) :
    lastPassage (shortExitReverseProfiles T f) xy = lastPassage (RZ T f) xy := by
  unfold lastPassage
  congr 1
  exact congrArg Set.range (funext (pathLength_shortExitReverseProfiles T f xy))

/-- The actual forward bulk equals the reverse bulk from zero to T-u on the
same input (DOV `L:rev-wm-fact`, Brownian tail route Step 4). -/
theorem shortExitBulkValue_reverse (n : ℕ+) (u T : ℝ≥0) (hu : u ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    shortExitBulkValue n u T hu g =
      lastPassage (shortExitReverseProfiles T (shortExitBulkProfiles n g))
        ⟨(0, (T : ℝ) - u), sub_nonneg.mpr hu⟩ := by
  -- Reflect [u,T] to [0,T-u], then cancel terminal constants.
  rw [lastPassage_shortExitReverseProfiles]
  have hxy : (⟨(0, (T : ℝ) - u), sub_nonneg.mpr hu⟩ : TimeInterval) =
      reverseTimeInterval T (shortExitInterval u T hu) := by
    apply Subtype.ext
    simp only [reverseTimeInterval, shortExitInterval, sub_self]
  rw [hxy, lastPassage_reverse]
  rfl

private theorem horizontal_zero_apply (n : ℕ+) (a : ℝ)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    rateOneHorizontalProfiles n (rectangleDriftInputs n a g) 0 t =
      g 0 t + a * (t : ℝ) := by
  simp only [rateOneHorizontalProfiles, rectangleDriftInputs, ite_true,
    add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Real.toNNReal_coe, ContinuousMap.id_apply]
  ring

private theorem horizontal_tail_profiles (k : ℕ) (a : ℝ)
    (g : Fin (k + 1 + 1) → C(ℝ≥0, ℝ)) :
    (fun j : Fin (k + 1) =>
      rateOneHorizontalProfiles ⟨k + 1, Nat.succ_pos k⟩
        (rectangleDriftInputs ⟨k + 1, Nat.succ_pos k⟩ a g) j.succ) =
      shortExitBulkProfiles ⟨k + 1, Nat.succ_pos k⟩ g := by
  funext j
  apply ContinuousMap.ext
  intro s
  have hind : (⟨(k + 1) - ((k + 1) - 1) + j.val, by omega⟩ : Fin (k + 1 + 1)) =
      j.succ := by apply Fin.ext; dsimp; omega
  change (g j.succ (Real.toNNReal s) +
    (if j.succ = 0 then
      (⟨fun t : ℝ≥0 => (a - 1) * (t : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ)) else 0)
        (Real.toNNReal s)) +
    (if j.succ = 0 then ContinuousMap.id ℝ else 0) s =
      g ⟨(k + 1) - ((k + 1) - 1) + j.val, by omega⟩ (Real.toNNReal s)
  rw [ite_eq_right (Fin.succ_ne_zero j), ite_eq_right (Fin.succ_ne_zero j), hind]
  simp only [zero_apply, add_zero]

/-- The literal restricted horizontal supremum is the supremum over first
jumps of the boundary increment plus the actual forward bulk; the time-zero
term is retained (`eq:BDPstatcoupling`, Brownian tail route Step 4). -/
theorem Hshort_eq_sSup_bulk (n : ℕ+) (a : ℝ) (p T : ℝ≥0) (hp : p ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    Hshort n a p T g =
      sSup (Set.range (fun u : {u : ℝ≥0 // u ≤ p} =>
        g 0 u.val - g 0 0 + a * (u.val : ℝ) +
          shortExitBulkValue n u.val T (u.property.trans hp) g)) := by
  -- Positivity leaves a suffix with n-1 jumps, also when n=1.
  rcases n with ⟨m, hm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let f := rateOneHorizontalProfiles ⟨k + 1, hm⟩ (rectangleDriftInputs ⟨k + 1, hm⟩ a g)
  trans sSup (Set.range (fun u : {u : ℝ≥0 // u ≤ p} =>
    f 0 u.val - f 0 0 + lastPassage (fun j => f j.succ)
      (shortExitInterval u.val T (u.property.trans hp))))
  · exact restricted_sSup_split (k := k) f p T hp
  apply congrArg sSup
  apply congrArg Set.range
  funext u
  have htail : lastPassage (fun j => f j.succ)
      (shortExitInterval u.val T (u.property.trans hp)) =
      shortExitBulkValue ⟨k + 1, hm⟩ u.val T (u.property.trans hp) g :=
    congrArg (fun rows => lastPassage rows
      (shortExitInterval u.val T (u.property.trans hp))) (horizontal_tail_profiles k a g)
  have hz : f 0 u.val = g 0 u.val + a * (u.val : ℝ) :=
    horizontal_zero_apply ⟨k + 1, hm⟩ a g u.val
  have hz0 : f 0 0 = g 0 0 + a * ((0 : ℝ≥0) : ℝ) :=
    horizontal_zero_apply ⟨k + 1, hm⟩ a g 0
  rw [htail, hz, hz0]
  simp only [NNReal.coe_zero, mul_zero, add_zero]
  ring

/-- The same short-exit supremum uses the reverse bulk on [0,T-u], on the
same continuous input (DOV `L:rev-wm-fact`, Brownian tail route Step 4). -/
theorem Hshort_eq_sSup_reverseBulk (n : ℕ+) (a : ℝ) (p T : ℝ≥0) (hp : p ≤ T)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    Hshort n a p T g =
      sSup (Set.range (fun u : {u : ℝ≥0 // u ≤ p} =>
        g 0 u.val - g 0 0 + a * (u.val : ℝ) +
          lastPassage (shortExitReverseProfiles T (shortExitBulkProfiles n g))
            ⟨(0, (T : ℝ) - u.val), sub_nonneg.mpr (u.property.trans hp)⟩)) := by
  rw [Hshort_eq_sSup_bulk n a p T hp g]
  simp_rw [shortExitBulkValue_reverse]

end PathLaws.DL

end
