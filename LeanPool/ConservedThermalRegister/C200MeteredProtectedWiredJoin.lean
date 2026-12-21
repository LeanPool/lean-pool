/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ComputedOuterPath
public import LeanPool.ConservedThermalRegister.C200MathlibOuterBudget

/-! # Same original protected stream with the actual fused outer receiver fully charged -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Jump Filter Finset Polynomial
open scoped NNReal ENNReal Topology
open C200.Protected.Gates C200.Protected.Tape
open C200.Protected.ArrayCore C200.Protected.ArrayCore.FormalBudget

/-- The exact v33 compact experiment and same finite-word writer, with the
    byte/word-addressed v37 actual receiver substituted on every input and its
    additional budget paid by a bundled polynomial in the original depth. -/
def MeteredProtectedStreamAt {u T : ℝ} (U0 : C200.Protected.Tape.Name u)
    (Temp0 : C200.Protected.Tape.Name T) (tp : 0 < T) (k : ℕ) (target c : ℝ) (ri ro : ℚ)
    (M prec num den A E D : ℕ) : Prop :=
  let U := nativeName U0;
  let Temp := nativeName Temp0
  let name := Parameter.Dyadic.box U.fn Temp.fn
  let L := geom M D;
  let n := D / L;
  let b := D % L;
  let d := n * L + b;
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n;
  let z := (n - q) / 2;
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let dp := paidSource L p (A * (p + 1) ^ E) (fun j => names j p) 0 Fin.succ
  let post :=
    postWire w (jointWidth p L (k + 2)) num den d dp.1 (weightAt L L) (weightAt L (L - 1))
  let row := rowCircuit (Parameter.boxCells (name p) p (A * (p + 1) ^ E))
  d = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        (∀ i, value (row.rows.get i) = coldTicks names p 0 i) ∧
          (∀ (z : ℤ) (h : ℕ) (hot : Bool) (j : PKey),
              Parameter.Dyadic.pinWord (Parameter.Dyadic.frame U p)
                  (Parameter.Dyadic.frame Temp p) hot z h j =
                word h
                  (Parameter.inputs (name p) z
                    (Parameter.Dyadic.pick hot (name p).cold (name p).hot) j)) ∧
            ∃ hw : 0 < w,
              (∀ msg : Fin q → Word w,
                  ∀ y : Fin (k + 1) → List Bool,
                    (k + 2) * row.pay + post.cost + dp.2 + (Maps.wordLabels w).2 +
                              (paidMappedWriter (n := n) (b := b) hw post.table post.flags
                                  msg).2 +
                            (computedMappedReader (n := n) (m := q) (b := b) hw post.table
                                post.flags z y).2 +
                          (Parameter.Dyadic.frame U p).fee +
                        (Parameter.Dyadic.frame Temp p).fee ≤
                      (totalWirePolynomial k M prec A E num den +
                                routedNativePolynomial M prec k (k + 2) +
                              fixedNamePoly U Temp M prec +
                            outerBudgetPolynomial M).eval
                        D) ∧
                let enc := fun msg : Fin q → Word w =>
                  (paidMappedWriter (n := n) (b := b) hw post.table post.flags msg).1
                let dec := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
                  (computedMappedReader (n := n) (m := q) (b := b) hw post.table post.flags z
                        (readBits y)).1[j]
                ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ)
                  (hp : 0 < η) (h₁ : η ≤ 1),
                  let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                  ∀ t : ℝ≥0,
                    streamExperiment u T t P (k + 1) (enc msg)
                        (fun os => if dec os ≠ msg then 1 else 0) ≤
                      (ee (-(D : ℝ)) + ee (-c * D)) +
                        2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- Each rational scheduling factor in [0,1] rounds to at most its input. -/
private theorem scheduleFloor_le_input {r : ℚ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (n : ℕ) :
    scheduleFloor r n ≤ n := by
  rw [scheduleFloor_eq h₀]
  have hR : (r : ℝ) ≤ 1 := by exact_mod_cast h₁
  have hN : (r : ℝ) * n ≤ (n : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg n)
  exact (Nat.floor_mono hN).trans_eq (Nat.floor_natCast n)

/-- Forward transfer of the same witness: every raw decision is unchanged
    and the actual total bill grows by at most the original-depth polynomial.
    No premises about correctable words or new geometric margin are imposed. -/
theorem meteredProtectedStreamAt_of_protected {u T : ℝ} (U0 : C200.Protected.Tape.Name u)
    (Temp0 : C200.Protected.Tape.Name T) (tp : 0 < T) (k : ℕ) (target c : ℝ) (ri ro : ℚ)
    (M prec num den A E D : ℕ) (hi₀ : 0 ≤ ri) (hi₁ : ri ≤ 1) (ho₀ : 0 ≤ ro) (ho₁ : ro ≤ 1)
    (h : ProtectedStreamAt U0 Temp0 tp k target c ri ro M prec num den A E D) :
    MeteredProtectedStreamAt U0 Temp0 tp k target c ri ro M prec num den A E D :=
  by
  let L := geom M D
  let n := D / L
  let b := D % L
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n
  let z := (n - q) / 2
  have hwN : w ≤ publicBlockWidth M D :=
    by
    change scheduleFloor ri L ≤ L
    exact scheduleFloor_le_input hi₀ hi₁ L
  have hnn : n ≤ D := Nat.div_le_self D L
  have hqn : q ≤ n := scheduleFloor_le_input ho₀ ho₁ n
  have hzn : z ≤ n := (Nat.div_le_self (n - q) 2).trans (Nat.sub_le n q)
  unfold ProtectedStreamAt at h
  unfold MeteredProtectedStreamAt
  obtain ⟨hd, hcard, hr, htick, hpin, hw, hbill, herror⟩ := h
  refine ⟨hd, hcard, hr, htick, hpin, hw, ?_, ?_⟩
  · intro msg y
    have old := hbill msg y
    rw [Polynomial.eval_add, outerBudgetPolynomial_eval]
      -- Materialize the shared postprocessor's exact table and flags in the
          -- local fact before treating the already checked natural-number bills atomically.
    let U := nativeName U0
    let Temp := nativeName Temp0
    let name := Parameter.Dyadic.box U.fn Temp.fn
    let p := 2 * (prec * L)
    let names := fun _ : Fin (k + 2) => name
    let dp := paidSource L p (A * (p + 1) ^ E) (fun j => names j p) 0 Fin.succ
    let post :=
      postWire w (jointWidth p L (k + 2)) num den (n * L + b) dp.1 (weightAt L L)
        (weightAt L (L - 1))
    have more' :=
      computedMappedReader_depth (n := n) (m := q) (b := b) (M := M) (D := D) hw post.table
        post.flags z y hwN hnn hqn hzn
    dsimp only [L, n, b, w, q, z, U, Temp, name, p, names, dp, post] at more'
    dsimp only at old ⊢
    omega
  · simpa only [computedMappedReader_data] using herror

/-- All positive rates below the same printed storage capacity, with one
    native computed writer and fully metered fused reader, finite-time error
    on every physical operating case, and both original comparison bounds. -/
theorem metered_protected_three_tasks {u T : ℝ} (U : C200.Protected.Tape.Name u)
    (Temp : C200.Protected.Tape.Name T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (rc : r < integerCapacity (thermalSite u T)) :
    let k := logExtra (integerCapacity (thermalSite u T)) r
    ∃ A : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              MeteredProtectedStreamAt U Temp tp k r c ri ro M prec num den A
                                  1 D ∧
                                OperatingAt (k + 1) D u T ∧
                                  PrintedOriginBounds D u T ∧ PrintedCommandBounds D u T :=
  by
  let k := logExtra (integerCapacity (thermalSite u T)) r
  obtain ⟨A, ri, ro, hip, hop, hiu, hou, M, prec, num, den, hm, hprec, hden, c, hc, ok⟩ :=
    protected_three_tasks U Temp tp rp rc
  refine ⟨A, ri, ro, hip, hop, hiu, hou, M, prec, num, den, hm, hprec, hden, c, hc, ?_⟩
  filter_upwards [ok] with D hD
  exact
    ⟨meteredProtectedStreamAt_of_protected U Temp tp k r c ri ro M prec num den A 1 D hip.le
        hiu.le hop.le hou.le hD.1,
      hD.2⟩

end C200.Physical.Patch.Array
