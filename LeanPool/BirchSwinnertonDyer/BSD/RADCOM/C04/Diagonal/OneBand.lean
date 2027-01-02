/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Gain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Gain.Consequences

/-!
# The step estimate

Three-point estimate at one band. We combine the gains from contacts
with price bounds, giving a quota increment inequality on an interval
between nested packets. Numerical analysis of this inequality was
done in ThreeMath.

Output `oneBand` is quantitative: through any rational relative depth
below one, for a sufficiently narrow band (width controlled by the
square of the depth-step mesh), normalized excess in the limit is
bounded by rank times a constant times the mesh. This applies at a
single box.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite

open Filter OAI.NumberTheory.HeckeWeil.AR Topology

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ} {K : Kite W E}
  (h : K.Laws Ps B a)
include h

/-- The fee degree for points `P`, `Q`, scaled by `B.nuLo * a`. -/
def feeAt (S : GoodSet) (B : Box) (a : ℝ) (P Q : E.Point KB) :=
  B.nuLo * a * (fee S P Q).deg

/-- The height of `P` scaled by `B.nuHi * a`. -/
def quotaAt (B : Box) (a : ℝ) (P : E.Point KB) :=
  B.nuHi * a * E.height P

theorem rate_at (m : Move E) {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    ∃ c, ∀ n, K.cost (K.atDepth a (m.point n) y) ≤
      y * K.rank * quotaAt B a (m.point n) + c := by
  obtain ⟨k, hp⟩ := m.packetField
  obtain ⟨c,hc⟩ := h.price k (mul_pos h.apos hy)
    (mul_lt_of_lt_one_right h.apos hy')
  refine ⟨c,fun n => (hc _ (hp n)).trans_eq ?_⟩
  change K.cod (K.atDepth a _ y) * _ + _ = _
  rw [h.cod_at (m.mem n), unitCut_of_mem ⟨hy.le,hy'.le⟩, mul_comm y]
  rfl

omit h in
theorem scaled {f H : ℕ → ℝ} {r : ℝ} (c : ℝ)
    (h : Tendsto (fun n => f n / H n) highFilter (𝓝 r)) :
    Tendsto (fun n => c * f n / H n) highFilter (𝓝 (c*r)) := by
  simpa only [← mul_div_assoc] using h.const_mul c

omit h in
theorem scaled_one {f H : ℕ → ℝ} (c : ℝ)
    (h : Tendsto (fun n => f n / H n) highFilter (𝓝 1)) :
    Tendsto (fun n => c * f n / H n) highFilter (𝓝 c) := by
  simpa using scaled c h

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
