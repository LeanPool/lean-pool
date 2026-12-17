/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200SpatialWidth
public import LeanPool.ConservedThermalRegister.C200TopFibers

/-! # Original first absolute report and all side-difference coordinates -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Physical U3
open scoped Topology ENNReal
noncomputable section

/-- A reindexing of output labels does not alter any countable pushforward mass. -/
theorem epush_equiv {X Y Z : Type*} (w : X → ℝ≥0∞) (b : X → Y) (e : Y ≃ Z) (z : Z) :
    Physical.epush w (e ∘ b) z = Physical.epush w b (e.symm z) := by
  classical
  unfold Physical.epush; apply tsum_congr; intro x
  simp only [Function.comp_apply, ← Equiv.eq_symm_apply]

/-- The original report vector uses the *same* blank for all K reads; no
independent scalar approximation is hidden in this notation. -/
def shared {R k : ℕ} (blank : Fin R) (read : Fin (k + 1) → Fin R) :=
  @signedRow R (k + 1) (fun _ => blank) read

/-- With the original readback convention, the common blank cancels and the
side row is read-zero minus read-i, with no sign change to the joint table. -/
def sideProfile {R k : ℕ} (read : Fin (k + 1) → Fin R) :=
  @signedRow R k (fun _ => read 0) (fun i => read i.succ)

/-- The true short- or long-block side law is exactly the marginal of the
joint law after the manuscript's invertible (differences, first) relabeling. -/
theorem side_direct {R k : ℕ} (n : ℕ) (u T : Fin R → ℝ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :
    terminalM
        (fun z : U3.Side n k × U3.G n =>
          directLaw R (k + 1) n u T (shared blank read) ((reportCoordinates n k) z)) =
      directLaw R k n u T (sideProfile read) :=
  by
  let j := fun (x : Fin n → Fin R → ℤ) i => U3.Q (shared blank read i ∘ x)
  let W := thermalGrid R n u T
  let c := (reportCoordinates n k).symm
  have p : (fun z => Physical.epush W j (c.symm z)) = Physical.epush W (c ∘ j) := by
    funext z
    exact (epush_equiv W j c z).symm
  change terminalM (fun z => Physical.epush W j (c.symm z)) = _
  rw [p, terminalM_image]
  change
    Physical.epush W (fun x => (c (j x)).1) =
      Physical.epush W (fun x i => U3.Q (sideProfile read i ∘ x))
  congr 1; funext x i
  change
    U3.Q (shared blank read i.succ ∘ x) - U3.Q (shared blank read 0 ∘ x) =
      U3.Q (sideProfile read i ∘ x)
  apply sub_eq_iff_eq_add.mpr
  rw [← U3.Q_add]
  congr 1; funext a
  dsimp [shared, sideProfile, signedRow]; abel

/-- Printed ideal joint table, expressed in side and scalar coordinates. -/
def jointTable {R k : ℕ} (n : ℕ) (u T : Fin R → ℝ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (s : U3.Side n k) (a : U3.G n) :=
  (directLaw R (k + 1) n u T (shared blank read) (packReports s a)).toReal

/-- The side-table equality also holds with ordinary real-valued atom masses. -/
theorem joint_side_real {R k : ℕ} (n : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (blank : Fin R) (read : Fin (k + 1) → Fin R) (s : U3.Side n k) :
    (∑ a, jointTable n u T blank read s a) =
      (directLaw R k n u T (sideProfile read) s).toReal :=
  by
  let d := shared blank read
  let p := directLaw R (k + 1) n u T d
  have pn : ∑' z, p z = 1 := image_normalized _ (thermal_grid_law R n u T hT).1 _
  have eq := congrFun (side_direct n u T blank read) s
  change (∑ a, p (packReports s a)) = _ at eq
  rw [← eq]
  rw [ENNReal.toReal_sum
      (fun a _ => ne_top_of_tsum_ne_top (pn.trans_ne ENNReal.one_ne_top) (packReports s a))]
  rfl

end
end C200.Coding
