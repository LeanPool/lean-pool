/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DyadicSource

/-! # End-to-end physical code driven by conventional dyadic names of u and T -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Filter Finset Polynomial
open scoped NNReal ENNReal Topology
/-- The single fixed-rate physical transmitter/receiver and all its metered parts, with the
DP connected by actual wires to the Gaussian integer rows emitted from the physical names. -/
def SourcePhysicalAt (fu fT : ℕ → ℤ) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target c : ℝ)
    (ri ro : ℚ) (M prec num den A E D : ℕ) : Prop :=
  let name := Parameter.Dyadic.box fu fT
  let L := geom M D;
  let n := D / L;
  let b := D % L;
  let d := n * L + b;
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n;
  let z := (n - q) / 2;
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let dp := Parameter.sourceDP L p (A * (p + 1) ^ E) (fun j => names j p) 0 Fin.succ
  let post :=
    postWire w (jointWidth p L (k + 2)) num den d dp.1 (weightAt L L) (weightAt L (L - 1))
  let row := rowCircuit (Parameter.boxCells (name p) p (A * (p + 1) ^ E))
  d = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        (∀ i, value (row.rows.get i) = coldTicks names p 0 i) ∧
          ∃ hw : 0 < w,
            (∀ msg : Fin q → Word w,
                ∀ y : Fin (k + 1) → List Bool,
                  (k + 2) * row.pay + post.cost + dp.2 + (Maps.wordLabels w).2 +
                        (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).2 +
                      (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                          y).2 ≤
                    (totalWirePolynomial k M prec A E num den).eval D) ∧
              let enc := fun msg : Fin q → Word w =>
                (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).1
              let dec := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
                (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                      (readBits y)).1[j]
              ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ) (hp : 0 < η)
                (h₁ : η ≤ 1),
                let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                  (∀ x, ∑' a, H x a = 1) →
                    (∀ a, (∑' x, gibbsProduct u T x * H x a) = gibbsProduct u T a) →
                      holdReadTest (gibbsProduct u T) (firstRead H P (U3.addr (enc msg))) P k
                          (reject enc dec msg) ≤
                        (ee (-(D : ℝ)) + ee (-c * D)) +
                          2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))
/-- Use this exact previously chosen report count and numerical code, without reselection. -/
theorem source_of_mapped {fu fT : ℕ → ℤ} {u T : ℝ} (tp : 0 < T) {k M prec num den A E D : ℕ}
    {ri ro : ℚ} {r c : ℝ} (fit : ∀ p, (Parameter.Dyadic.box fu fT p).Fits (A * (p + 1) ^ E))
    (a : MappedPhysicalAt (Parameter.Dyadic.box fu fT) u tp k r c ri ro M prec num den A E D)
    (h :
      ∀ _j : Fin (k + 2),
        let b := Parameter.Dyadic.box fu fT (2 * (prec * geom M D));
        0 < b.cold ∧ 0 < b.hot) :
    SourcePhysicalAt fu fT u tp k r c ri ro M prec num den A E D :=
  by
  let names := fun _ : Fin (k + 2) => Parameter.Dyadic.box fu fT
  let L := geom M D; let p := 2 * (prec * L)
  have same :=
    Parameter.sourceDP_eq L p (A * (p + 1) ^ E) names (fun _ => fit p) (fun j => (h j).1)
      (fun j => (h j).2) 0 Fin.succ
  dsimp only [SourcePhysicalAt]
  rw [same]
  exact a

/-- The two scalar names are the only numerical inputs. Their bit heights and all four
reduced rational box endpoints follow from the specified signed dyadic error tolerance. -/
theorem source_physical_all_rates {fu fT : ℕ → ℤ} {u T : ℝ} (hu : Parameter.Dyadic.Names fu u)
    (ht : Parameter.Dyadic.Names fT T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (low : r < integerCapacity (thermalSite u T)) :
    ∃ A k : ℕ,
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
                              SourcePhysicalAt fu fT u tp k r c ri ro M prec num den A 1 D :=
  by
  let name := Parameter.Dyadic.box fu fT
  have valid := Parameter.Dyadic.valid hu ht
  obtain ⟨A, fit⟩ := Parameter.Dyadic.box_height hu ht
  obtain ⟨k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, ok⟩ :=
    mapped_physical_all_rates name u tp valid A 1 fit rp low
  let names := fun _ : Fin (k + 2) => name
  refine ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, ?_⟩
  filter_upwards [ok,
    memo_eventual names (fun _ => u) (fun _ => T) (fun _ => tp) (fun _ => valid) mp pp] with D
    a h
  exact source_of_mapped tp fit a h

end C200.Physical.Patch.Array
