/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

-- Modified for Lean Pool, including adaptations to its Lean module layout.

module

public import LeanPool.FiniteIntegralRelationAlgebras.Atoms7.S6N0.C0.Columns
import LeanPool.FiniteIntegralRelationAlgebras.Atoms7.S6N0.C0.OrbitReplay
import LeanPool.FiniteIntegralRelationAlgebras.Cert.ChunkReplay

/-! The values of the generated certificate are paired with kernel checks. -/

@[expose] public section

namespace RACert.S6N0.C0

open RACert RACert.Problem
open scoped OrbitReplay

namespace S423

/-- Orbit minima `(α, orbit size)`, part 0. -/
private noncomputable def seg0 : List (ℕ × ℕ) :=
  [(21919464, 720), (21919465, 720), (21919466, 720), (21919467, 720), (21919468, 720), (21919469,
    720), (21919470, 720), (21919471, 720), (21919472, 720), (21919473, 720), (21919474, 720),
    (21919475, 720), (21919476, 720), (21919477, 720), (21919478, 720), (21919479, 720), (21919480,
    720), (21919481, 720), (21919482, 720), (21919483, 720), (21919484, 720), (21919485, 720),
    (21919486, 720), (21919487, 720), (21919492, 720), (21919493, 720), (21919494, 720), (21919495,
    720), (21919500, 720), (21919501, 720), (21919502, 720), (21919503, 720), (21919505, 720),
    (21919507, 720), (21919508, 720), (21919509, 720), (21919510, 720), (21919511, 720), (21919513,
    720), (21919515, 720), (21919516, 720), (21919517, 720), (21919518, 720), (21919519, 720),
    (21919523, 720), (21919524, 720), (21919525, 720), (21919526, 720), (21919527, 720), (21919531,
    720), (21919532, 720), (21919533, 720), (21919534, 720), (21919535, 720), (21919537, 720),
    (21919538, 720), (21919539, 720), (21919540, 720), (21919541, 720), (21919542, 720), (21919543,
    720), (21919545, 720), (21919546, 720), (21919547, 720), (21919548, 720), (21919549, 720),
    (21919550, 720), (21919551, 720), (21919556, 720), (21919557, 720), (21919558, 720), (21919559,
    720), (21919564, 720), (21919565, 720), (21919566, 720), (21919567, 720), (21919569, 720),
    (21919571, 720), (21919572, 720), (21919573, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev0 : List ℕ := []

-- Replay both sides of each checkpoint separately to bound the kernel's table cache.
private noncomputable def checkedSubtotals0Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg0.take 40) (ev0.take 40) 0 1564901280 = true) :=
  P.decideSumEvESplit (middle := 875160000) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals0Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg0.drop 40) (ev0.drop 40) 1564901280 2921349600 = true) :=
  P.decideSumEvESplit (middle := 2242903680) 21 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount0 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg0 ev0 0 2921349600 = true) :=
  P.decideSumEvESplit (middle := 1564901280) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals0Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals0Drop rfl)

private def checkedCount0 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg0 ev0 0 total = true } :=
  ⟨2921349600, by decide +kernel⟩

private theorem sumOK0 :
    P.sumEvE 20 6 qt ow qmFlat seg0 ev0 0 2921349600 = true := checkedCount0.property

/-- Orbit minima `(α, orbit size)`, part 1. -/
private noncomputable def seg1 : List (ℕ × ℕ) :=
  [(21919574, 720), (21919575, 720), (21919577, 720), (21919579, 720), (21919580, 720), (21919581,
    720), (21919582, 720), (21919583, 720), (21919587, 720), (21919588, 720), (21919589, 720),
    (21919590, 720), (21919591, 720), (21919595, 720), (21919596, 720), (21919597, 720), (21919598,
    720), (21919599, 720), (21919601, 720), (21919602, 720), (21919603, 720), (21919604, 720),
    (21919605, 720), (21919606, 720), (21919607, 720), (21919609, 720), (21919610, 720), (21919611,
    720), (21919612, 720), (21919613, 720), (21919614, 720), (21919615, 720), (21919616, 720),
    (21919617, 720), (21919618, 720), (21919619, 720), (21919620, 720), (21919621, 720), (21919622,
    720), (21919623, 720), (21919624, 720), (21919625, 720), (21919626, 720), (21919627, 720),
    (21919628, 720), (21919629, 720), (21919630, 720), (21919631, 720), (21919632, 720), (21919633,
    720), (21919634, 720), (21919635, 720), (21919636, 720), (21919637, 720), (21919638, 720),
    (21919639, 720), (21919640, 720), (21919641, 720), (21919642, 720), (21919643, 720), (21919644,
    720), (21919645, 720), (21919646, 720), (21919647, 720), (21919648, 720), (21919649, 720),
    (21919650, 720), (21919651, 720), (21919652, 720), (21919653, 720), (21919654, 720), (21919655,
    720), (21919656, 720), (21919657, 720), (21919658, 720), (21919659, 720), (21919660, 720),
    (21919661, 720), (21919662, 720), (21919663, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev1 : List ℕ := []

private noncomputable def checkedSubtotals1From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg1.drop 25) (ev1.drop 25) 1106958240 4520363760 = true) :=
  P.decideSumEvESplit (middle := 2472112800) 27 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg1 ev1 0 4520363760 = true) :=
  P.decideSumEvESplit (middle := 1106958240) 25 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals1From1 rfl)

private def checkedCount1 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg1 ev1 0 total = true } :=
  ⟨4520363760, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals1 rfl⟩

private theorem sumOK1 :
    P.sumEvE 20 6 qt ow qmFlat seg1 ev1 0 4520363760 = true := checkedCount1.property

/-- Orbit minima `(α, orbit size)`, part 2. -/
private noncomputable def seg2 : List (ℕ × ℕ) :=
  [(21919664, 720), (21919665, 720), (21919666, 720), (21919667, 720), (21919668, 720), (21919669,
    720), (21919670, 720), (21919671, 720), (21919672, 720), (21919673, 720), (21919674, 720),
    (21919675, 720), (21919676, 720), (21919677, 720), (21919678, 720), (21919679, 720), (21919680,
    720), (21919681, 720), (21919682, 720), (21919683, 720), (21919684, 720), (21919685, 720),
    (21919686, 720), (21919687, 720), (21919688, 720), (21919689, 720), (21919690, 720), (21919691,
    720), (21919692, 720), (21919693, 720), (21919694, 720), (21919695, 720), (21919696, 720),
    (21919697, 720), (21919698, 720), (21919699, 720), (21919700, 720), (21919701, 720), (21919702,
    720), (21919703, 720), (21919704, 720), (21919705, 720), (21919706, 720), (21919707, 720),
    (21919708, 720), (21919709, 720), (21919710, 720), (21919711, 720), (21919712, 720), (21919713,
    720), (21919714, 720), (21919715, 720), (21919716, 720), (21919717, 720), (21919718, 720),
    (21919719, 720), (21919720, 720), (21919721, 720), (21919722, 720), (21919723, 720), (21919724,
    720), (21919725, 720), (21919726, 720), (21919727, 720), (21919728, 720), (21919729, 720),
    (21919730, 720), (21919731, 720), (21919732, 720), (21919733, 720), (21919734, 720), (21919735,
    720), (21919736, 720), (21919737, 720), (21919738, 720), (21919739, 720), (21919740, 720),
    (21919741, 720), (21919742, 720), (21919743, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev2 : List ℕ := []

private noncomputable def checkedSubtotals2From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg2.drop 24) (ev2.drop 24) 2109382560 9142830720 = true) :=
  P.decideSumEvESplit (middle := 4706784000) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals2 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg2 ev2 0 9142830720 = true) :=
  P.decideSumEvESplit (middle := 2109382560) 24 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals2From1 rfl)

private def checkedCount2 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg2 ev2 0 total = true } :=
  ⟨9142830720, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals2 rfl⟩

private theorem sumOK2 :
    P.sumEvE 20 6 qt ow qmFlat seg2 ev2 0 9142830720 = true := checkedCount2.property

/-- Orbit minima `(α, orbit size)`, part 3. -/
private noncomputable def seg3 : List (ℕ × ℕ) :=
  [(21920348, 360), (21920349, 720), (21920350, 720), (21920351, 720), (21920381, 360), (21920382,
    720), (21920383, 720), (21920389, 720), (21920391, 720), (21920392, 720), (21920393, 720),
    (21920394, 720), (21920395, 720), (21920396, 720), (21920397, 720), (21920398, 720), (21920399,
    720), (21920401, 720), (21920403, 720), (21920404, 720), (21920405, 720), (21920406, 720),
    (21920407, 720), (21920408, 720), (21920409, 720), (21920410, 720), (21920411, 720), (21920412,
    720), (21920413, 720), (21920414, 720), (21920415, 720), (21920421, 720), (21920423, 720),
    (21920424, 720), (21920425, 720), (21920426, 720), (21920427, 720), (21920428, 720), (21920429,
    720), (21920430, 720), (21920431, 720), (21920432, 720), (21920433, 720), (21920434, 720),
    (21920435, 720), (21920436, 720), (21920437, 720), (21920438, 720), (21920439, 720), (21920440,
    720), (21920441, 720), (21920442, 720), (21920443, 720), (21920444, 720), (21920445, 720),
    (21920446, 720), (21920447, 720), (21920453, 720), (21920455, 720), (21920456, 720), (21920457,
    720), (21920458, 720), (21920459, 720), (21920460, 720), (21920461, 720), (21920462, 720),
    (21920463, 720), (21920465, 720), (21920467, 720), (21920468, 720), (21920469, 720), (21920470,
    720), (21920471, 720), (21920472, 720), (21920473, 720), (21920474, 720), (21920475, 720),
    (21920476, 720), (21920477, 720), (21920478, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev3 : List ℕ := []

private noncomputable def checkedSubtotals3From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg3.drop 27) (ev3.drop 27) 511166880 2292796800 = true) :=
  P.decideSumEvESplit (middle := 1278738720) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals3 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg3 ev3 0 2292796800 = true) :=
  P.decideSumEvESplit (middle := 511166880) 27 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals3From1 rfl)

private def checkedCount3 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg3 ev3 0 total = true } :=
  ⟨2292796800, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals3 rfl⟩

private theorem sumOK3 :
    P.sumEvE 20 6 qt ow qmFlat seg3 ev3 0 2292796800 = true := checkedCount3.property

/-- Orbit minima `(α, orbit size)`, part 4. -/
private noncomputable def seg4 : List (ℕ × ℕ) :=
  [(21920479, 720), (21920485, 720), (21920487, 720), (21920488, 720), (21920489, 720), (21920490,
    720), (21920491, 720), (21920492, 720), (21920493, 720), (21920494, 720), (21920495, 720),
    (21920496, 720), (21920497, 720), (21920498, 720), (21920499, 720), (21920500, 720), (21920501,
    720), (21920502, 720), (21920503, 720), (21920504, 720), (21920505, 720), (21920506, 720),
    (21920507, 720), (21920508, 720), (21920509, 720), (21920510, 720), (21920511, 720), (21920515,
    720), (21920516, 720), (21920517, 720), (21920518, 720), (21920519, 720), (21920523, 720),
    (21920524, 720), (21920525, 720), (21920526, 720), (21920527, 720), (21920529, 720), (21920530,
    720), (21920531, 720), (21920532, 720), (21920533, 720), (21920534, 720), (21920535, 720),
    (21920537, 720), (21920538, 720), (21920539, 720), (21920540, 720), (21920541, 720), (21920542,
    720), (21920543, 720), (21920547, 720), (21920548, 720), (21920549, 720), (21920550, 720),
    (21920551, 720), (21920555, 720), (21920556, 720), (21920557, 720), (21920558, 720), (21920559,
    720), (21920561, 720), (21920562, 720), (21920563, 720), (21920564, 720), (21920565, 720),
    (21920566, 720), (21920567, 720), (21920569, 720), (21920570, 720), (21920571, 720), (21920572,
    720), (21920573, 720), (21920574, 720), (21920575, 720), (21920579, 720), (21920580, 720),
    (21920581, 720), (21920582, 720), (21920583, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev4 : List ℕ := []

private noncomputable def checkedSubtotals4From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg4.drop 27) (ev4.drop 27) 1625443200 3293187120 = true) :=
  P.decideSumEvESplit (middle := 2224884240) 24 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals4 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg4 ev4 0 3293187120 = true) :=
  P.decideSumEvESplit (middle := 1625443200) 27 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals4From1 rfl)

private def checkedCount4 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg4 ev4 0 total = true } :=
  ⟨3293187120, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals4 rfl⟩

private theorem sumOK4 :
    P.sumEvE 20 6 qt ow qmFlat seg4 ev4 0 3293187120 = true := checkedCount4.property

/-- Orbit minima `(α, orbit size)`, part 5. -/
private noncomputable def seg5 : List (ℕ × ℕ) :=
  [(21920587, 720), (21920588, 720), (21920589, 720), (21920590, 720), (21920591, 720), (21920593,
    720), (21920594, 720), (21920595, 720), (21920596, 720), (21920597, 720), (21920598, 720),
    (21920599, 720), (21920601, 720), (21920602, 720), (21920603, 720), (21920604, 720), (21920605,
    720), (21920606, 720), (21920607, 720), (21920611, 720), (21920612, 720), (21920613, 720),
    (21920614, 720), (21920615, 720), (21920619, 720), (21920620, 720), (21920621, 720), (21920622,
    720), (21920623, 720), (21920624, 720), (21920625, 720), (21920626, 720), (21920627, 720),
    (21920628, 720), (21920629, 720), (21920630, 720), (21920631, 720), (21920632, 720), (21920633,
    720), (21920634, 720), (21920635, 720), (21920636, 720), (21920637, 720), (21920638, 720),
    (21920639, 720), (21920640, 720), (21920641, 720), (21920642, 720), (21920643, 720), (21920644,
    720), (21920645, 720), (21920646, 720), (21920647, 720), (21920648, 720), (21920649, 720),
    (21920650, 720), (21920651, 720), (21920652, 720), (21920653, 720), (21920654, 720), (21920655,
    720), (21920656, 720), (21920657, 720), (21920658, 720), (21920659, 720), (21920660, 720),
    (21920661, 720), (21920662, 720), (21920663, 720), (21920664, 720), (21920665, 720), (21920666,
    720), (21920667, 720), (21920668, 720), (21920669, 720), (21920670, 720), (21920671, 720),
    (21920672, 720), (21920673, 720), (21920674, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev5 : List ℕ := []

private noncomputable def checkedSubtotals5From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg5.drop 24) (ev5.drop 24) 910320480 4513904640 = true) :=
  P.decideSumEvESplit (middle := 2493116640) 29 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals5 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg5 ev5 0 4513904640 = true) :=
  P.decideSumEvESplit (middle := 910320480) 24 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals5From1 rfl)

private def checkedCount5 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg5 ev5 0 total = true } :=
  ⟨4513904640, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals5 rfl⟩

private theorem sumOK5 :
    P.sumEvE 20 6 qt ow qmFlat seg5 ev5 0 4513904640 = true := checkedCount5.property

/-- Orbit minima `(α, orbit size)`, part 6. -/
private noncomputable def seg6 : List (ℕ × ℕ) :=
  [(21920675, 720), (21920676, 720), (21920677, 720), (21920678, 720), (21920679, 720), (21920680,
    720), (21920681, 720), (21920682, 720), (21920683, 720), (21920684, 720), (21920685, 720),
    (21920686, 720), (21920687, 720), (21920688, 720), (21920689, 720), (21920690, 720), (21920691,
    720), (21920692, 720), (21920693, 720), (21920694, 720), (21920695, 720), (21920696, 720),
    (21920697, 720), (21920698, 720), (21920699, 720), (21920700, 720), (21920701, 720), (21920702,
    720), (21920703, 720), (21920704, 720), (21920705, 720), (21920706, 720), (21920707, 720),
    (21920708, 720), (21920709, 720), (21920710, 720), (21920711, 720), (21920712, 720), (21920713,
    720), (21920714, 720), (21920715, 720), (21920716, 720), (21920717, 720), (21920718, 720),
    (21920719, 720), (21920720, 720), (21920721, 720), (21920722, 720), (21920723, 720), (21920724,
    720), (21920725, 720), (21920726, 720), (21920727, 720), (21920728, 720), (21920729, 720),
    (21920730, 720), (21920731, 720), (21920732, 720), (21920733, 720), (21920734, 720), (21920735,
    720), (21920736, 720), (21920737, 720), (21920738, 720), (21920739, 720), (21920740, 720),
    (21920741, 720), (21920742, 720), (21920743, 720), (21920744, 720), (21920745, 720), (21920746,
    720), (21920747, 720), (21920748, 720), (21920749, 720), (21920750, 720), (21920751, 720),
    (21920752, 720), (21920753, 720), (21920754, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev6 : List ℕ := []

private noncomputable def checkedSubtotals6From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg6.drop 25) (ev6.drop 25) 3070033200 9847200240 = true) :=
  P.decideSumEvESplit (middle := 6119719920) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals6 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg6 ev6 0 9847200240 = true) :=
  P.decideSumEvESplit (middle := 3070033200) 25 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals6From1 rfl)

private def checkedCount6 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg6 ev6 0 total = true } :=
  ⟨9847200240, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals6 rfl⟩

private theorem sumOK6 :
    P.sumEvE 20 6 qt ow qmFlat seg6 ev6 0 9847200240 = true := checkedCount6.property

/-- Orbit minima `(α, orbit size)`, part 7. -/
private noncomputable def seg7 : List (ℕ × ℕ) :=
  [(21920755, 720), (21920756, 720), (21920757, 720), (21920758, 720), (21920759, 720), (21920760,
    720), (21920761, 720), (21920762, 720), (21920763, 720), (21920764, 720), (21920765, 720),
    (21920766, 720), (21920767, 720), (21921374, 360), (21921375, 720), (21921407, 360), (21921413,
    720), (21921415, 720), (21921416, 720), (21921417, 720), (21921418, 720), (21921419, 720),
    (21921420, 720), (21921421, 720), (21921422, 720), (21921423, 720), (21921425, 720), (21921427,
    720), (21921428, 720), (21921429, 720), (21921430, 720), (21921431, 720), (21921432, 720),
    (21921433, 720), (21921434, 720), (21921435, 720), (21921436, 720), (21921437, 720), (21921438,
    720), (21921439, 720), (21921445, 720), (21921447, 720), (21921448, 720), (21921449, 720),
    (21921450, 720), (21921451, 720), (21921452, 720), (21921453, 720), (21921454, 720), (21921455,
    720), (21921456, 720), (21921457, 720), (21921458, 720), (21921459, 720), (21921460, 720),
    (21921461, 720), (21921462, 720), (21921463, 720), (21921464, 720), (21921465, 720), (21921466,
    720), (21921467, 720), (21921468, 720), (21921469, 720), (21921470, 720), (21921471, 720),
    (21921477, 720), (21921479, 720), (21921480, 720), (21921481, 720), (21921482, 720), (21921483,
    720), (21921484, 720), (21921485, 720), (21921486, 720), (21921487, 720), (21921489, 720),
    (21921491, 720), (21921492, 720), (21921493, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev7 : List ℕ := []

private noncomputable def checkedSubtotals7From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg7.drop 26) (ev7.drop 26) 3551994720 5869756800 = true) :=
  P.decideSumEvESplit (middle := 4542736320) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals7 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg7 ev7 0 5869756800 = true) :=
  P.decideSumEvESplit (middle := 3551994720) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals7From1 rfl)

private def checkedCount7 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg7 ev7 0 total = true } :=
  ⟨5869756800, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals7 rfl⟩

private theorem sumOK7 :
    P.sumEvE 20 6 qt ow qmFlat seg7 ev7 0 5869756800 = true := checkedCount7.property

/-- Orbit minima `(α, orbit size)`, part 8. -/
private noncomputable def seg8 : List (ℕ × ℕ) :=
  [(21921494, 720), (21921495, 720), (21921496, 720), (21921497, 720), (21921498, 720), (21921499,
    720), (21921500, 720), (21921501, 720), (21921502, 720), (21921503, 720), (21921509, 720),
    (21921511, 720), (21921512, 720), (21921513, 720), (21921514, 720), (21921515, 720), (21921516,
    720), (21921517, 720), (21921518, 720), (21921519, 720), (21921520, 720), (21921521, 720),
    (21921522, 720), (21921523, 720), (21921524, 720), (21921525, 720), (21921526, 720), (21921527,
    720), (21921528, 720), (21921529, 720), (21921530, 720), (21921531, 720), (21921532, 720),
    (21921533, 720), (21921534, 720), (21921535, 720), (21921539, 720), (21921540, 720), (21921541,
    720), (21921542, 720), (21921543, 720), (21921547, 720), (21921548, 720), (21921549, 720),
    (21921550, 720), (21921551, 720), (21921553, 720), (21921554, 720), (21921555, 720), (21921556,
    720), (21921557, 720), (21921558, 720), (21921559, 720), (21921561, 720), (21921562, 720),
    (21921563, 720), (21921564, 720), (21921565, 720), (21921566, 720), (21921567, 720), (21921571,
    720), (21921572, 720), (21921573, 720), (21921574, 720), (21921575, 720), (21921579, 720),
    (21921580, 720), (21921581, 720), (21921582, 720), (21921583, 720), (21921585, 720), (21921586,
    720), (21921587, 720), (21921588, 720), (21921589, 720), (21921590, 720), (21921591, 720),
    (21921593, 720), (21921594, 720), (21921595, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev8 : List ℕ := []

private noncomputable def checkedSubtotals8From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg8.drop 28) (ev8.drop 28) 1766903040 4473106560 = true) :=
  P.decideSumEvESplit (middle := 3267485280) 25 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals8 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg8 ev8 0 4473106560 = true) :=
  P.decideSumEvESplit (middle := 1766903040) 28 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals8From1 rfl)

private def checkedCount8 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg8 ev8 0 total = true } :=
  ⟨4473106560, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals8 rfl⟩

private theorem sumOK8 :
    P.sumEvE 20 6 qt ow qmFlat seg8 ev8 0 4473106560 = true := checkedCount8.property

/-- Orbit minima `(α, orbit size)`, part 9. -/
private noncomputable def seg9 : List (ℕ × ℕ) :=
  [(21921596, 720), (21921597, 720), (21921598, 720), (21921599, 720), (21921603, 720), (21921604,
    720), (21921605, 720), (21921606, 720), (21921607, 720), (21921611, 720), (21921612, 720),
    (21921613, 720), (21921614, 720), (21921615, 720), (21921617, 720), (21921618, 720), (21921619,
    720), (21921620, 720), (21921621, 720), (21921622, 720), (21921623, 720), (21921625, 720),
    (21921626, 720), (21921627, 720), (21921628, 720), (21921629, 720), (21921630, 720), (21921631,
    720), (21921635, 720), (21921636, 720), (21921637, 720), (21921638, 720), (21921639, 720),
    (21921643, 720), (21921644, 720), (21921645, 720), (21921646, 720), (21921647, 720), (21921648,
    720), (21921649, 720), (21921650, 720), (21921651, 720), (21921652, 720), (21921653, 720),
    (21921654, 720), (21921655, 720), (21921656, 720), (21921657, 720), (21921658, 720), (21921659,
    720), (21921660, 720), (21921661, 720), (21921662, 720), (21921663, 720), (21921664, 720),
    (21921665, 720), (21921666, 720), (21921667, 720), (21921668, 720), (21921669, 720), (21921670,
    720), (21921671, 720), (21921672, 720), (21921673, 720), (21921674, 720), (21921675, 720),
    (21921676, 720), (21921677, 720), (21921678, 720), (21921679, 720), (21921680, 720), (21921681,
    720), (21921682, 720), (21921683, 720), (21921684, 720), (21921685, 720), (21921686, 720),
    (21921687, 720), (21921688, 720), (21921689, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev9 : List ℕ := []

private noncomputable def checkedSubtotals9From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg9.drop 28) (ev9.drop 28) 1471632480 5617296000 = true) :=
  P.decideSumEvESplit (middle := 3252693600) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals9 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg9 ev9 0 5617296000 = true) :=
  P.decideSumEvESplit (middle := 1471632480) 28 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals9From1 rfl)

private def checkedCount9 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg9 ev9 0 total = true } :=
  ⟨5617296000, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals9 rfl⟩

private theorem sumOK9 :
    P.sumEvE 20 6 qt ow qmFlat seg9 ev9 0 5617296000 = true := checkedCount9.property

/-- Orbit minima `(α, orbit size)`, part 10. -/
private noncomputable def seg10 : List (ℕ × ℕ) :=
  [(21921690, 720), (21921691, 720), (21921692, 720), (21921693, 720), (21921694, 720), (21921695,
    720), (21921696, 720), (21921697, 720), (21921698, 720), (21921699, 720), (21921700, 720),
    (21921701, 720), (21921702, 720), (21921703, 720), (21921704, 720), (21921705, 720), (21921706,
    720), (21921707, 720), (21921708, 720), (21921709, 720), (21921710, 720), (21921711, 720),
    (21921712, 720), (21921713, 720), (21921714, 720), (21921715, 720), (21921716, 720), (21921717,
    720), (21921718, 720), (21921719, 720), (21921720, 720), (21921721, 720), (21921722, 720),
    (21921723, 720), (21921724, 720), (21921725, 720), (21921726, 720), (21921727, 720), (21921728,
    720), (21921729, 720), (21921730, 720), (21921731, 720), (21921732, 720), (21921733, 720),
    (21921734, 720), (21921735, 720), (21921736, 720), (21921737, 720), (21921738, 720), (21921739,
    720), (21921740, 720), (21921741, 720), (21921742, 720), (21921743, 720), (21921744, 720),
    (21921745, 720), (21921746, 720), (21921747, 720), (21921748, 720), (21921749, 720), (21921750,
    720), (21921751, 720), (21921752, 720), (21921753, 720), (21921754, 720), (21921755, 720),
    (21921756, 720), (21921757, 720), (21921758, 720), (21921759, 720), (21921760, 720), (21921761,
    720), (21921762, 720), (21921763, 720), (21921764, 720), (21921765, 720), (21921766, 720),
    (21921767, 720), (21921768, 720), (21921769, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev10 : List ℕ := []

private noncomputable def checkedSubtotals10From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg10.drop 26) (ev10.drop 26) 3669580800 12658734720 = true) :=
  P.decideSumEvESplit (middle := 8485368480) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals10 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg10 ev10 0 12658734720 = true) :=
  P.decideSumEvESplit (middle := 3669580800) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals10From1 rfl)

private def checkedCount10 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg10 ev10 0 total = true } :=
  ⟨12658734720, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals10 rfl⟩

private theorem sumOK10 :
    P.sumEvE 20 6 qt ow qmFlat seg10 ev10 0 12658734720 = true := checkedCount10.property

/-- Orbit minima `(α, orbit size)`, part 11. -/
private noncomputable def seg11 : List (ℕ × ℕ) :=
  [(21921770, 720), (21921771, 720), (21921772, 720), (21921773, 720), (21921774, 720), (21921775,
    720), (21921776, 720), (21921777, 720), (21921778, 720), (21921779, 720), (21921780, 720),
    (21921781, 720), (21921782, 720), (21921783, 720), (21921784, 720), (21921785, 720), (21921786,
    720), (21921787, 720), (21921788, 720), (21921789, 720), (21921790, 720), (21921791, 720),
    (21924517, 360), (21924519, 720), (21924521, 720), (21924522, 720), (21924523, 720), (21924525,
    720), (21924526, 720), (21924527, 720), (21924529, 720), (21924531, 720), (21924533, 720),
    (21924535, 720), (21924536, 720), (21924537, 720), (21924538, 720), (21924539, 720), (21924540,
    720), (21924541, 720), (21924542, 720), (21924543, 720), (21924581, 720), (21924583, 720),
    (21924584, 720), (21924585, 720), (21924586, 720), (21924587, 720), (21924588, 720), (21924589,
    720), (21924590, 720), (21924591, 720), (21924593, 720), (21924595, 720), (21924597, 720),
    (21924599, 720), (21924600, 720), (21924601, 720), (21924602, 720), (21924603, 720), (21924604,
    720), (21924605, 720), (21924606, 720), (21924607, 720), (21924642, 720), (21924643, 720),
    (21924645, 720), (21924646, 720), (21924647, 720), (21924650, 720), (21924651, 720), (21924653,
    720), (21924654, 720), (21924655, 720), (21924657, 720), (21924658, 720), (21924659, 720),
    (21924661, 720), (21924662, 720), (21924663, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev11 : List ℕ := []

private noncomputable def checkedSubtotals11Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg11.take 40) (ev11.take 40) 0 6373910880 = true) :=
  P.decideSumEvESplit (middle := 6214723200) 22 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals11Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg11.drop 40) (ev11.drop 40) 6373910880 7105354560 = true) :=
  P.decideSumEvESplit (middle := 6757648560) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount11 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg11 ev11 0 7105354560 = true) :=
  P.decideSumEvESplit (middle := 6373910880) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals11Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals11Drop rfl)

private def checkedCount11 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg11 ev11 0 total = true } :=
  ⟨7105354560, by decide +kernel⟩

private theorem sumOK11 :
    P.sumEvE 20 6 qt ow qmFlat seg11 ev11 0 7105354560 = true := checkedCount11.property

/-- Orbit minima `(α, orbit size)`, part 12. -/
private noncomputable def seg12 : List (ℕ × ℕ) :=
  [(21924664, 360), (21924665, 720), (21924666, 720), (21924667, 720), (21924668, 720), (21924669,
    720), (21924670, 720), (21924671, 720), (21924675, 720), (21924677, 720), (21924679, 720),
    (21924682, 720), (21924683, 720), (21924685, 720), (21924686, 720), (21924687, 720), (21924689,
    720), (21924690, 720), (21924691, 720), (21924693, 720), (21924694, 720), (21924695, 720),
    (21924696, 720), (21924697, 720), (21924698, 720), (21924699, 720), (21924700, 720), (21924701,
    720), (21924702, 720), (21924703, 720), (21924706, 720), (21924707, 720), (21924708, 720),
    (21924709, 720), (21924710, 720), (21924711, 720), (21924714, 720), (21924715, 720), (21924716,
    720), (21924717, 720), (21924718, 720), (21924719, 720), (21924720, 720), (21924721, 720),
    (21924722, 720), (21924723, 720), (21924724, 720), (21924725, 720), (21924726, 720), (21924727,
    720), (21924728, 720), (21924729, 720), (21924730, 720), (21924731, 720), (21924732, 720),
    (21924733, 720), (21924734, 720), (21924735, 720), (21924769, 720), (21924770, 720), (21924771,
    720), (21924773, 720), (21924774, 720), (21924775, 720), (21924777, 720), (21924778, 720),
    (21924779, 720), (21924781, 720), (21924782, 720), (21924783, 720), (21924785, 720), (21924786,
    720), (21924787, 720), (21924789, 720), (21924790, 720), (21924791, 720), (21924792, 720),
    (21924793, 720), (21924794, 720), (21924795, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev12 : List ℕ := []

private noncomputable def checkedSubtotals12From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg12.drop 26) (ev12.drop 26) 191001960 1698488280 = true) :=
  P.decideSumEvESplit (middle := 639861480) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals12 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg12 ev12 0 1698488280 = true) :=
  P.decideSumEvESplit (middle := 191001960) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals12From1 rfl)

private def checkedCount12 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg12 ev12 0 total = true } :=
  ⟨1698488280, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals12 rfl⟩

private theorem sumOK12 :
    P.sumEvE 20 6 qt ow qmFlat seg12 ev12 0 1698488280 = true := checkedCount12.property

/-- Orbit minima `(α, orbit size)`, part 13. -/
private noncomputable def seg13 : List (ℕ × ℕ) :=
  [(21924796, 720), (21924797, 720), (21924798, 720), (21924799, 720), (21924801, 720), (21924803,
    720), (21924805, 720), (21924807, 720), (21924809, 720), (21924810, 720), (21924811, 720),
    (21924813, 720), (21924814, 720), (21924815, 720), (21924817, 720), (21924818, 720), (21924819,
    720), (21924821, 720), (21924822, 720), (21924823, 720), (21924824, 720), (21924825, 720),
    (21924826, 720), (21924827, 720), (21924828, 720), (21924829, 720), (21924830, 720), (21924831,
    720), (21924832, 720), (21924833, 720), (21924834, 720), (21924835, 720), (21924836, 720),
    (21924837, 720), (21924838, 720), (21924839, 720), (21924840, 720), (21924841, 720), (21924842,
    720), (21924843, 720), (21924844, 720), (21924845, 720), (21924846, 720), (21924847, 720),
    (21924848, 720), (21924849, 720), (21924850, 720), (21924851, 720), (21924852, 720), (21924853,
    720), (21924854, 720), (21924855, 720), (21924856, 720), (21924857, 720), (21924858, 720),
    (21924859, 720), (21924860, 720), (21924861, 720), (21924862, 720), (21924863, 720), (21925543,
    360), (21925545, 720), (21925546, 720), (21925547, 720), (21925549, 720), (21925550, 720),
    (21925551, 720), (21925553, 720), (21925555, 720), (21925557, 720), (21925559, 720), (21925560,
    720), (21925561, 720), (21925562, 720), (21925563, 720), (21925564, 720), (21925565, 720),
    (21925566, 720), (21925567, 720), (21925605, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev13 : List ℕ := []

private noncomputable def checkedSubtotals13Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg13.take 40) (ev13.take 40) 0 1353393360 = true) :=
  P.decideSumEvESplit (middle := 605489040) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals13Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg13.drop 40) (ev13.drop 40) 1353393360 3614798880 = true) :=
  P.decideSumEvESplit (middle := 3209831280) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount13 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg13 ev13 0 3614798880 = true) :=
  P.decideSumEvESplit (middle := 1353393360) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals13Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals13Drop rfl)

private def checkedCount13 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg13 ev13 0 total = true } :=
  ⟨3614798880, by decide +kernel⟩

private theorem sumOK13 :
    P.sumEvE 20 6 qt ow qmFlat seg13 ev13 0 3614798880 = true := checkedCount13.property

/-- Orbit minima `(α, orbit size)`, part 14. -/
private noncomputable def seg14 : List (ℕ × ℕ) :=
  [(21925607, 720), (21925608, 720), (21925609, 720), (21925610, 720), (21925611, 720), (21925612,
    720), (21925613, 720), (21925614, 720), (21925615, 720), (21925617, 720), (21925619, 720),
    (21925621, 720), (21925623, 720), (21925624, 720), (21925625, 720), (21925626, 720), (21925627,
    720), (21925628, 720), (21925629, 720), (21925630, 720), (21925631, 720), (21925635, 720),
    (21925637, 720), (21925639, 720), (21925642, 720), (21925643, 720), (21925645, 720), (21925646,
    720), (21925647, 720), (21925649, 720), (21925650, 720), (21925651, 720), (21925652, 720),
    (21925653, 720), (21925654, 720), (21925655, 720), (21925657, 720), (21925658, 720), (21925659,
    720), (21925660, 720), (21925661, 720), (21925662, 720), (21925663, 720), (21925666, 720),
    (21925667, 720), (21925669, 720), (21925670, 720), (21925671, 720), (21925674, 720), (21925675,
    720), (21925677, 720), (21925678, 720), (21925679, 720), (21925680, 720), (21925681, 720),
    (21925682, 720), (21925683, 720), (21925684, 720), (21925685, 720), (21925686, 720), (21925687,
    720), (21925688, 720), (21925689, 720), (21925690, 720), (21925691, 720), (21925692, 720),
    (21925693, 720), (21925694, 720), (21925695, 720), (21925699, 720), (21925701, 720), (21925703,
    720), (21925706, 720), (21925707, 720), (21925708, 720), (21925709, 720), (21925710, 720),
    (21925711, 720), (21925712, 720), (21925713, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev14 : List ℕ := []

private noncomputable def checkedSubtotals14Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg14.take 40) (ev14.take 40) 0 1365456240 = true) :=
  P.decideSumEvESplit (middle := 1074998880) 21 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals14Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg14.drop 40) (ev14.drop 40) 1365456240 2419925040 = true) :=
  P.decideSumEvESplit (middle := 1898010000) 21 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount14 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg14 ev14 0 2419925040 = true) :=
  P.decideSumEvESplit (middle := 1365456240) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals14Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals14Drop rfl)

private def checkedCount14 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg14 ev14 0 total = true } :=
  ⟨2419925040, by decide +kernel⟩

private theorem sumOK14 :
    P.sumEvE 20 6 qt ow qmFlat seg14 ev14 0 2419925040 = true := checkedCount14.property

/-- Orbit minima `(α, orbit size)`, part 15. -/
private noncomputable def seg15 : List (ℕ × ℕ) :=
  [(21925714, 720), (21925715, 720), (21925716, 720), (21925717, 720), (21925718, 720), (21925719,
    720), (21925720, 720), (21925721, 720), (21925722, 720), (21925723, 720), (21925724, 720),
    (21925725, 720), (21925726, 720), (21925727, 720), (21925730, 720), (21925731, 720), (21925732,
    720), (21925733, 720), (21925734, 720), (21925735, 720), (21925738, 720), (21925739, 720),
    (21925740, 720), (21925741, 720), (21925742, 720), (21925743, 720), (21925744, 720), (21925745,
    720), (21925746, 720), (21925747, 720), (21925748, 720), (21925749, 720), (21925750, 720),
    (21925751, 720), (21925752, 720), (21925753, 720), (21925754, 720), (21925755, 720), (21925756,
    720), (21925757, 720), (21925758, 720), (21925759, 720), (21925761, 720), (21925763, 720),
    (21925765, 720), (21925767, 720), (21925769, 720), (21925770, 720), (21925771, 720), (21925773,
    720), (21925774, 720), (21925775, 720), (21925776, 720), (21925777, 720), (21925778, 720),
    (21925779, 720), (21925780, 720), (21925781, 720), (21925782, 720), (21925783, 720), (21925784,
    720), (21925785, 720), (21925786, 720), (21925787, 720), (21925788, 720), (21925789, 720),
    (21925790, 720), (21925791, 720), (21925793, 720), (21925794, 720), (21925795, 720), (21925797,
    720), (21925798, 720), (21925799, 720), (21925801, 720), (21925802, 720), (21925803, 720),
    (21925805, 720), (21925806, 720), (21925807, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev15 : List ℕ := []

private noncomputable def checkedSubtotals15Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg15.take 40) (ev15.take 40) 0 1527888960 = true) :=
  P.decideSumEvESplit (middle := 591055200) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals15Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg15.drop 40) (ev15.drop 40) 1527888960 3792291840 = true) :=
  P.decideSumEvESplit (middle := 2487420000) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount15 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg15 ev15 0 3792291840 = true) :=
  P.decideSumEvESplit (middle := 1527888960) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals15Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals15Drop rfl)

private def checkedCount15 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg15 ev15 0 total = true } :=
  ⟨3792291840, by decide +kernel⟩

private theorem sumOK15 :
    P.sumEvE 20 6 qt ow qmFlat seg15 ev15 0 3792291840 = true := checkedCount15.property

/-- Orbit minima `(α, orbit size)`, part 16. -/
private noncomputable def seg16 : List (ℕ × ℕ) :=
  [(21925808, 720), (21925809, 720), (21925810, 720), (21925811, 720), (21925812, 720), (21925813,
    720), (21925814, 720), (21925815, 720), (21925816, 720), (21925817, 720), (21925818, 720),
    (21925819, 720), (21925820, 720), (21925821, 720), (21925822, 720), (21925823, 720), (21925825,
    720), (21925827, 720), (21925829, 720), (21925831, 720), (21925832, 720), (21925833, 720),
    (21925834, 720), (21925835, 720), (21925836, 720), (21925837, 720), (21925838, 720), (21925839,
    720), (21925840, 720), (21925841, 720), (21925842, 720), (21925843, 720), (21925844, 720),
    (21925845, 720), (21925846, 720), (21925847, 720), (21925848, 720), (21925849, 720), (21925850,
    720), (21925851, 720), (21925852, 720), (21925853, 720), (21925854, 720), (21925855, 720),
    (21925856, 720), (21925857, 720), (21925858, 720), (21925859, 720), (21925860, 720), (21925861,
    720), (21925862, 720), (21925863, 720), (21925864, 720), (21925865, 720), (21925866, 720),
    (21925867, 720), (21925868, 720), (21925869, 720), (21925870, 720), (21925871, 720), (21925872,
    720), (21925873, 720), (21925874, 720), (21925875, 720), (21925876, 720), (21925877, 720),
    (21925878, 720), (21925879, 720), (21925880, 720), (21925881, 720), (21925882, 720), (21925883,
    720), (21925884, 720), (21925885, 720), (21925886, 720), (21925887, 720), (21926569, 360),
    (21926570, 720), (21926571, 720), (21926573, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev16 : List ℕ := []

private noncomputable def checkedSubtotals16Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg16.take 40) (ev16.take 40) 0 3226199760 = true) :=
  P.decideSumEvESplit (middle := 1654909920) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals16Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg16.drop 40) (ev16.drop 40) 3226199760 8316817920 = true) :=
  P.decideSumEvESplit (middle := 5642108640) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount16 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg16 ev16 0 8316817920 = true) :=
  P.decideSumEvESplit (middle := 3226199760) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals16Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals16Drop rfl)

private def checkedCount16 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg16 ev16 0 total = true } :=
  ⟨8316817920, by decide +kernel⟩

private theorem sumOK16 :
    P.sumEvE 20 6 qt ow qmFlat seg16 ev16 0 8316817920 = true := checkedCount16.property

/-- Orbit minima `(α, orbit size)`, part 17. -/
private noncomputable def seg17 : List (ℕ × ℕ) :=
  [(21926574, 720), (21926575, 720), (21926577, 720), (21926578, 720), (21926579, 720), (21926580,
    720), (21926581, 720), (21926582, 720), (21926583, 720), (21926585, 720), (21926586, 720),
    (21926587, 720), (21926588, 720), (21926589, 720), (21926590, 720), (21926591, 720), (21926597,
    720), (21926599, 720), (21926601, 720), (21926602, 720), (21926603, 720), (21926605, 720),
    (21926606, 720), (21926607, 720), (21926609, 720), (21926611, 720), (21926612, 720), (21926613,
    720), (21926614, 720), (21926615, 720), (21926617, 720), (21926618, 720), (21926619, 720),
    (21926620, 720), (21926621, 720), (21926622, 720), (21926623, 720), (21926629, 720), (21926631,
    720), (21926632, 720), (21926633, 720), (21926634, 720), (21926635, 720), (21926636, 720),
    (21926637, 720), (21926638, 720), (21926639, 720), (21926640, 720), (21926641, 720), (21926642,
    720), (21926643, 720), (21926644, 720), (21926645, 720), (21926646, 720), (21926647, 720),
    (21926648, 720), (21926649, 720), (21926650, 720), (21926651, 720), (21926652, 720), (21926653,
    720), (21926654, 720), (21926655, 720), (21926690, 720), (21926691, 720), (21926693, 720),
    (21926694, 720), (21926695, 720), (21926698, 720), (21926699, 720), (21926701, 720), (21926702,
    720), (21926703, 720), (21926705, 720), (21926706, 720), (21926707, 720), (21926708, 720),
    (21926709, 720), (21926710, 720), (21926711, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev17 : List ℕ := []

private noncomputable def checkedSubtotals17From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg17.drop 24) (ev17.drop 24) 231577200 1430343360 = true) :=
  P.decideSumEvESplit (middle := 608437440) 31 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals17 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg17 ev17 0 1430343360 = true) :=
  P.decideSumEvESplit (middle := 231577200) 24 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals17From1 rfl)

private def checkedCount17 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg17 ev17 0 total = true } :=
  ⟨1430343360, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals17 rfl⟩

private theorem sumOK17 :
    P.sumEvE 20 6 qt ow qmFlat seg17 ev17 0 1430343360 = true := checkedCount17.property

/-- Orbit minima `(α, orbit size)`, part 18. -/
private noncomputable def seg18 : List (ℕ × ℕ) :=
  [(21926713, 720), (21926714, 720), (21926715, 720), (21926716, 720), (21926717, 720), (21926718,
    720), (21926719, 720), (21926723, 720), (21926725, 720), (21926726, 720), (21926727, 720),
    (21926731, 720), (21926733, 720), (21926734, 720), (21926735, 720), (21926737, 720), (21926738,
    720), (21926739, 720), (21926740, 720), (21926741, 720), (21926742, 720), (21926743, 720),
    (21926745, 720), (21926746, 720), (21926747, 720), (21926748, 720), (21926749, 720), (21926750,
    720), (21926751, 720), (21926754, 720), (21926755, 720), (21926756, 720), (21926757, 720),
    (21926758, 720), (21926759, 720), (21926762, 720), (21926763, 720), (21926764, 720), (21926765,
    720), (21926766, 720), (21926767, 720), (21926768, 720), (21926769, 720), (21926770, 720),
    (21926771, 720), (21926772, 720), (21926773, 720), (21926774, 720), (21926775, 720), (21926776,
    720), (21926777, 720), (21926778, 720), (21926779, 720), (21926780, 720), (21926781, 720),
    (21926782, 720), (21926783, 720), (21926817, 720), (21926818, 720), (21926819, 720), (21926821,
    720), (21926822, 720), (21926823, 720), (21926825, 720), (21926826, 720), (21926827, 720),
    (21926829, 720), (21926830, 720), (21926831, 720), (21926833, 720), (21926834, 720), (21926835,
    720), (21926836, 720), (21926837, 720), (21926838, 720), (21926839, 720), (21926841, 720),
    (21926842, 720), (21926843, 720), (21926844, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev18 : List ℕ := []

private noncomputable def checkedSubtotals18Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg18.take 40) (ev18.take 40) 0 1214387280 = true) :=
  P.decideSumEvESplit (middle := 530634240) 22 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals18Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg18.drop 40) (ev18.drop 40) 1214387280 3403105920 = true) :=
  P.decideSumEvESplit (middle := 2364611040) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount18 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg18 ev18 0 3403105920 = true) :=
  P.decideSumEvESplit (middle := 1214387280) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals18Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals18Drop rfl)

private def checkedCount18 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg18 ev18 0 total = true } :=
  ⟨3403105920, by decide +kernel⟩

private theorem sumOK18 :
    P.sumEvE 20 6 qt ow qmFlat seg18 ev18 0 3403105920 = true := checkedCount18.property

/-- Orbit minima `(α, orbit size)`, part 19. -/
private noncomputable def seg19 : List (ℕ × ℕ) :=
  [(21926845, 720), (21926846, 720), (21926847, 720), (21926849, 720), (21926850, 720), (21926851,
    720), (21926853, 720), (21926854, 720), (21926855, 720), (21926857, 720), (21926858, 720),
    (21926859, 720), (21926861, 720), (21926862, 720), (21926863, 720), (21926865, 720), (21926866,
    720), (21926867, 720), (21926868, 720), (21926869, 720), (21926870, 720), (21926871, 720),
    (21926873, 720), (21926874, 720), (21926875, 720), (21926876, 720), (21926877, 720), (21926878,
    720), (21926879, 720), (21926880, 720), (21926881, 720), (21926882, 720), (21926883, 720),
    (21926884, 720), (21926885, 720), (21926886, 720), (21926887, 720), (21926888, 720), (21926889,
    720), (21926890, 720), (21926891, 720), (21926892, 720), (21926893, 720), (21926894, 720),
    (21926895, 720), (21926896, 720), (21926897, 720), (21926898, 720), (21926899, 720), (21926900,
    720), (21926901, 720), (21926902, 720), (21926903, 720), (21926904, 720), (21926905, 720),
    (21926906, 720), (21926907, 720), (21926908, 720), (21926909, 720), (21926910, 720), (21926911,
    720), (21927562, 360), (21927563, 720), (21927565, 720), (21927566, 720), (21927567, 720),
    (21927569, 720), (21927571, 720), (21927572, 720), (21927573, 720), (21927574, 720), (21927575,
    720), (21927576, 720), (21927577, 720), (21927578, 720), (21927579, 720), (21927580, 720),
    (21927581, 720), (21927582, 720), (21927583, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev19 : List ℕ := []

private noncomputable def checkedSubtotals19From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg19.drop 25) (ev19.drop 25) 714129840 3900254760 = true) :=
  P.decideSumEvESplit (middle := 2616092640) 28 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals19 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg19 ev19 0 3900254760 = true) :=
  P.decideSumEvESplit (middle := 714129840) 25 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals19From1 rfl)

private def checkedCount19 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg19 ev19 0 total = true } :=
  ⟨3900254760, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals19 rfl⟩

private theorem sumOK19 :
    P.sumEvE 20 6 qt ow qmFlat seg19 ev19 0 3900254760 = true := checkedCount19.property

/-- Orbit minima `(α, orbit size)`, part 20. -/
private noncomputable def seg20 : List (ℕ × ℕ) :=
  [(21927595, 360), (21927597, 720), (21927598, 720), (21927599, 720), (21927600, 720), (21927601,
    720), (21927602, 720), (21927603, 720), (21927604, 720), (21927605, 720), (21927606, 720),
    (21927607, 720), (21927608, 720), (21927609, 720), (21927610, 720), (21927611, 720), (21927612,
    720), (21927613, 720), (21927614, 720), (21927615, 720), (21927621, 720), (21927623, 720),
    (21927624, 720), (21927625, 720), (21927626, 720), (21927627, 720), (21927628, 720), (21927629,
    720), (21927630, 720), (21927631, 720), (21927633, 720), (21927635, 720), (21927636, 720),
    (21927637, 720), (21927638, 720), (21927639, 720), (21927640, 720), (21927641, 720), (21927642,
    720), (21927643, 720), (21927644, 720), (21927645, 720), (21927646, 720), (21927647, 720),
    (21927653, 720), (21927655, 720), (21927656, 720), (21927657, 720), (21927658, 720), (21927659,
    720), (21927660, 720), (21927661, 720), (21927662, 720), (21927663, 720), (21927664, 720),
    (21927665, 720), (21927666, 720), (21927667, 720), (21927668, 720), (21927669, 720), (21927670,
    720), (21927671, 720), (21927672, 720), (21927673, 720), (21927674, 720), (21927675, 720),
    (21927676, 720), (21927677, 720), (21927678, 720), (21927679, 720), (21927683, 720), (21927685,
    720), (21927686, 720), (21927687, 720), (21927691, 720), (21927693, 720), (21927694, 720),
    (21927695, 720), (21927697, 720), (21927698, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev20 : List ℕ := []

private noncomputable def checkedSubtotals20Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg20.take 40) (ev20.take 40) 0 910552320 = true) :=
  P.decideSumEvESplit (middle := 446193360) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals20Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg20.drop 40) (ev20.drop 40) 910552320 2634459120 = true) :=
  P.decideSumEvESplit (middle := 1748972160) 22 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount20 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg20 ev20 0 2634459120 = true) :=
  P.decideSumEvESplit (middle := 910552320) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals20Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals20Drop rfl)

private def checkedCount20 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg20 ev20 0 total = true } :=
  ⟨2634459120, by decide +kernel⟩

private theorem sumOK20 :
    P.sumEvE 20 6 qt ow qmFlat seg20 ev20 0 2634459120 = true := checkedCount20.property

/-- Orbit minima `(α, orbit size)`, part 21. -/
private noncomputable def seg21 : List (ℕ × ℕ) :=
  [(21927699, 720), (21927700, 720), (21927701, 720), (21927702, 720), (21927703, 720), (21927705,
    720), (21927706, 720), (21927707, 720), (21927708, 720), (21927709, 720), (21927710, 720),
    (21927711, 720), (21927714, 720), (21927715, 720), (21927717, 720), (21927718, 720), (21927719,
    720), (21927722, 720), (21927723, 720), (21927725, 720), (21927726, 720), (21927727, 720),
    (21927728, 720), (21927729, 720), (21927730, 720), (21927731, 720), (21927732, 720), (21927733,
    720), (21927734, 720), (21927735, 720), (21927736, 720), (21927737, 720), (21927738, 720),
    (21927739, 720), (21927740, 720), (21927741, 720), (21927742, 720), (21927743, 720), (21927747,
    720), (21927748, 720), (21927749, 720), (21927750, 720), (21927751, 720), (21927755, 720),
    (21927756, 720), (21927757, 720), (21927758, 720), (21927759, 720), (21927760, 720), (21927761,
    720), (21927762, 720), (21927763, 720), (21927764, 720), (21927765, 720), (21927766, 720),
    (21927767, 720), (21927768, 720), (21927769, 720), (21927770, 720), (21927771, 720), (21927772,
    720), (21927773, 720), (21927774, 720), (21927775, 720), (21927778, 720), (21927779, 720),
    (21927780, 720), (21927781, 720), (21927782, 720), (21927783, 720), (21927786, 720), (21927787,
    720), (21927788, 720), (21927789, 720), (21927790, 720), (21927791, 720), (21927792, 720),
    (21927793, 720), (21927794, 720), (21927795, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev21 : List ℕ := []

private noncomputable def checkedSubtotals21From1 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg21.drop 26) (ev21.drop 26) 1253435040 5632112880 = true) :=
  P.decideSumEvESplit (middle := 2982564720) 26 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals21 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg21 ev21 0 5632112880 = true) :=
  P.decideSumEvESplit (middle := 1253435040) 26 (by decide +kernel)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals21From1 rfl)

private def checkedCount21 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg21 ev21 0 total = true } :=
  ⟨5632112880, by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals21 rfl⟩

private theorem sumOK21 :
    P.sumEvE 20 6 qt ow qmFlat seg21 ev21 0 5632112880 = true := checkedCount21.property

/-- Orbit minima `(α, orbit size)`, part 22. -/
private noncomputable def seg22 : List (ℕ × ℕ) :=
  [(21927796, 720), (21927797, 720), (21927798, 720), (21927799, 720), (21927800, 720), (21927801,
    720), (21927802, 720), (21927803, 720), (21927804, 720), (21927805, 720), (21927806, 720),
    (21927807, 720), (21927809, 720), (21927810, 720), (21927811, 720), (21927813, 720), (21927814,
    720), (21927815, 720), (21927817, 720), (21927818, 720), (21927819, 720), (21927821, 720),
    (21927822, 720), (21927823, 720), (21927824, 720), (21927825, 720), (21927826, 720), (21927827,
    720), (21927828, 720), (21927829, 720), (21927830, 720), (21927831, 720), (21927832, 720),
    (21927833, 720), (21927834, 720), (21927835, 720), (21927836, 720), (21927837, 720), (21927838,
    720), (21927839, 720), (21927841, 720), (21927842, 720), (21927843, 720), (21927845, 720),
    (21927846, 720), (21927847, 720), (21927849, 720), (21927850, 720), (21927851, 720), (21927853,
    720), (21927854, 720), (21927855, 720), (21927856, 720), (21927857, 720), (21927858, 720),
    (21927859, 720), (21927860, 720), (21927861, 720), (21927862, 720), (21927863, 720), (21927864,
    720), (21927865, 720), (21927866, 720), (21927867, 720), (21927868, 720), (21927869, 720),
    (21927870, 720), (21927871, 720), (21927872, 720), (21927873, 720), (21927874, 720), (21927875,
    720), (21927876, 720), (21927877, 720), (21927878, 720), (21927879, 720), (21927880, 720),
    (21927881, 720), (21927882, 720), (21927883, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev22 : List ℕ := []

private noncomputable def checkedSubtotals22Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg22.take 40) (ev22.take 40) 0 3313108800 = true) :=
  P.decideSumEvESplit (middle := 2253890880) 18 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals22Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg22.drop 40) (ev22.drop 40) 3313108800 6880272480 = true) :=
  P.decideSumEvESplit (middle := 5082327360) 20 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount22 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg22 ev22 0 6880272480 = true) :=
  P.decideSumEvESplit (middle := 3313108800) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals22Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals22Drop rfl)

private def checkedCount22 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg22 ev22 0 total = true } :=
  ⟨6880272480, by decide +kernel⟩

private theorem sumOK22 :
    P.sumEvE 20 6 qt ow qmFlat seg22 ev22 0 6880272480 = true := checkedCount22.property

/-- Orbit minima `(α, orbit size)`, part 23. -/
private noncomputable def seg23 : List (ℕ × ℕ) :=
  [(21927884, 720), (21927885, 720), (21927886, 720), (21927887, 720), (21927888, 720), (21927889,
    720), (21927890, 720), (21927891, 720), (21927892, 720), (21927893, 720), (21927894, 720),
    (21927895, 720), (21927896, 720), (21927897, 720), (21927898, 720), (21927899, 720), (21927900,
    720), (21927901, 720), (21927902, 720), (21927903, 720), (21927904, 720), (21927905, 720),
    (21927906, 720), (21927907, 720), (21927908, 720), (21927909, 720), (21927910, 720), (21927911,
    720), (21927912, 720), (21927913, 720), (21927914, 720), (21927915, 720), (21927916, 720),
    (21927917, 720), (21927918, 720), (21927919, 720), (21927920, 720), (21927921, 720), (21927922,
    720), (21927923, 720), (21927924, 720), (21927925, 720), (21927926, 720), (21927927, 720),
    (21927928, 720), (21927929, 720), (21927930, 720), (21927931, 720), (21927932, 720), (21927933,
    720), (21927934, 720), (21927935, 720), (21928621, 360), (21928622, 720), (21928623, 720),
    (21928624, 360), (21928625, 720), (21928626, 720), (21928627, 720), (21928628, 720), (21928629,
    720), (21928630, 720), (21928631, 720), (21928632, 720), (21928633, 720), (21928634, 720),
    (21928635, 720), (21928636, 720), (21928637, 720), (21928638, 720), (21928639, 720), (21928645,
    720), (21928647, 720), (21928649, 720), (21928650, 720), (21928651, 720), (21928653, 720),
    (21928654, 720), (21928655, 720), (21928657, 720)]

/-- Evidence: `i + 1` for a leaf killed by the `i`-th quadruple of `qmFlat`, `0` (or nothing) for an
evaluated leaf. -/
private noncomputable def ev23 : List ℕ := []

private noncomputable def checkedSubtotals23Take :
    Decidable (P.sumEvE 20 6 qt ow qmFlat (seg23.take 40) (ev23.take 40) 0 4861818720 = true) :=
  P.decideSumEvESplit (middle := 2082525120) 20 (by decide +kernel) (by decide +kernel)

private noncomputable def checkedSubtotals23Drop :
    Decidable (P.sumEvE 20 6 qt ow qmFlat
      (seg23.drop 40) (ev23.drop 40) 4861818720 8391837600 = true) :=
  P.decideSumEvESplit (middle := 7935771600) 19 (by decide +kernel) (by decide +kernel)

private noncomputable local instance (priority := high) replayCount23 :
    Decidable (P.sumEvE 20 6 qt ow qmFlat seg23 ev23 0 8391837600 = true) :=
  P.decideSumEvESplit (middle := 4861818720) 40
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals23Take rfl)
    (by as_aux_lemma => exact @of_decide_eq_true _ checkedSubtotals23Drop rfl)

private def checkedCount23 :
    { total : ℕ // P.sumEvE 20 6 qt ow qmFlat seg23 ev23 0 total = true } :=
  ⟨8391837600, by decide +kernel⟩

private theorem sumOK23 :
    P.sumEvE 20 6 qt ow qmFlat seg23 ev23 0 8391837600 = true := checkedCount23.property

/-- All orbit minima of this file. -/
private noncomputable def seg : List (ℕ × ℕ) :=
  seg0 ++ (seg1 ++ (seg2 ++ (seg3 ++ (seg4 ++ (seg5 ++ (seg6 ++ (seg7 ++
  (seg8 ++ (seg9 ++ (seg10 ++ (seg11 ++ (seg12 ++ (seg13 ++ (seg14 ++ (seg15 ++ (seg16 ++ (seg17 ++
  (seg18 ++ (seg19 ++ (seg20 ++ (seg21 ++ (seg22 ++ (seg23)))))))))))))))))))))))

private theorem segOK : checkSeg 30 perms 21919464 21928659 seg = true :=
  checkSeg_of_columns orbitGroupSize orbitColumnsChecked (by decide +kernel)

theorem total : OrbitSeg 30 perms (P.leaf (20 + 6)) 21919464 21928659 1378080 124370589600 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel)
    ((sumEvE_sum check rows elimOK flatOK sumOK0).append ((sumEvE_sum check rows elimOK flatOK
      sumOK1).append ((sumEvE_sum check rows elimOK flatOK sumOK2).append ((sumEvE_sum check rows
      elimOK flatOK sumOK3).append ((sumEvE_sum check rows elimOK flatOK sumOK4).append ((sumEvE_sum
      check rows elimOK flatOK sumOK5).append ((sumEvE_sum check rows elimOK flatOK sumOK6).append
      ((sumEvE_sum check rows elimOK flatOK sumOK7).append ((sumEvE_sum check rows elimOK flatOK
      sumOK8).append ((sumEvE_sum check rows elimOK flatOK sumOK9).append ((sumEvE_sum check rows
      elimOK flatOK sumOK10).append ((sumEvE_sum check rows elimOK flatOK sumOK11).append
      ((sumEvE_sum check rows elimOK flatOK sumOK12).append ((sumEvE_sum check rows elimOK flatOK
      sumOK13).append ((sumEvE_sum check rows elimOK flatOK sumOK14).append ((sumEvE_sum check rows
      elimOK flatOK sumOK15).append ((sumEvE_sum check rows elimOK flatOK sumOK16).append
      ((sumEvE_sum check rows elimOK flatOK sumOK17).append ((sumEvE_sum check rows elimOK flatOK
      sumOK18).append ((sumEvE_sum check rows elimOK flatOK sumOK19).append ((sumEvE_sum check rows
      elimOK flatOK sumOK20).append ((sumEvE_sum check rows elimOK flatOK sumOK21).append
      ((sumEvE_sum check rows elimOK flatOK sumOK22).append (sumEvE_sum check rows elimOK flatOK
      sumOK23))))))))))))))))))))))))
    (by decide +kernel)

end S423

end RACert.S6N0.C0
