/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Conditions
public import LeanPool.YuHalfStability.QStab.Cert.Linkage
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCells
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert0
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert1
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert2
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert3
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert4
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert5
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert6
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert7
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert8
public import LeanPool.YuHalfStability.QStab.Cert.ClosureCert9

/-!
# Certificate interface for profile positivity (S2) and closure (S3) ((M) Section 9.7.2, Lemma 9.9,
Remark 9.10)

For each of the ten cells `cell k`, the Bernstein-basis certificate (task C-B2; `induction.py`,
`closure`,
l. 320-344) certifies:

* `profilePos_cell` ((S2)): `P̂(m) > 0` on `[-1, 1]`;
* `closureEndpoints_cell`: `J₁(m, x) > 0`, `V₀(m, x) > 0`, and `V₁(m, x) > 0` on the five trapezoids
covering `Ω`.

Combined with (M) Lemma 9.9 (`closure_of_endpoints`), this yields `closure_cell : Closure (cell k)`
((S3)).

## Which certificate proves what

* **`profilePos_cell` (S2)** — consumed by `prop96` through `Bhat_nonneg` — is proved by the
kernel-checked
  certificates `QStab.Sec9.CB2.certP_k` (`k = 0, …, 9`, files `QStab/Cert/ClosureCert{k}.lean`): the
  homogeneous
  Bernstein coefficients of `10⁹ 16¹² P̂(m'/16)` on `m' ∈ [-16, 0]` and on `m' ∈ [0, 16]` (degree
  12, no
  subdivision needed) are all strictly positive. The full interval `[-1, 1]` is certified; no
  evenness of `P̂` is
  used (`P̂` is not even, see the regression example `Phat_cell0_asymm` below). Soundness:
  `QStab.Sec9.CB2.profilePos_of_certs` (`QStab/Cert/ClosureCells.lean`), via `checkPT_sound`
  (`QStab/Cert/ClosureSound.lean`).
* **`closureEndpoints_cell`** is proved by the certificates `certJ_k` and `certV0_k_i`, `certV1_k_i`
  (`i = 0, …, 4`, one per trapezoid; same files):
  Bernstein positivity of `6540 · 10⁹ 16¹³ J₁` (bidegree (13, 12)) and of `6540² · 10³¹ 16²⁶ V₀`, `…
  V₁`
  (bidegree (26, 26)) on each of the five trapezoids of `Ω` (knots `(-16, 0), (-14, 2), (-6, 6), (6,
  6),
  (14, 2), (16, 0)` scaled by 16, covering all of `Ω` for `m ∈ [-1, 1]`, `omega_cover`), after the
  binary
  subdivisions recorded in the split trees. Soundness: `closureEndpoints_of_certs`.

The certificate engine (`QStab/Cert/ClosureDefs.lean`) is exact integer arithmetic: trapezoid
substitution,
conversion to the homogeneous (unnormalised) Bernstein basis, and exact halvings; it is evaluated
only by the kernel
(`decide +kernel`). The cell data `ci0 … ci9` are matched against `cell0 … cell9` in `matchCI_cell`.

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2949-3048.
* `refs/check/corrections_and_improvements.tex` lines 463-475.
* `refs/check/programs/induction.py` lines 266-344.
-/

@[expose] public section

namespace QStab.Sec9

open CB2 in
/-- The integer cell data `ci0 … ci9` of the certificate engine match the cells `cell0 … cell9`. -/
theorem matchCI_cell :
    MatchCI ci0 cell0 ∧ MatchCI ci1 cell1 ∧ MatchCI ci2 cell2 ∧ MatchCI ci3 cell3 ∧ MatchCI ci4
      cell4 ∧
      MatchCI ci5 cell5 ∧ MatchCI ci6 cell6 ∧ MatchCI ci7 cell7 ∧ MatchCI ci8 cell8 ∧ MatchCI ci9
        cell9 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_,
    ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_,
      ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  first
  | (intro j; fin_cases j <;> rfl)
  | norm_num [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, ci0, ci1, ci2,
    ci3, ci4, ci5,
      ci6, ci7, ci8, ci9]

/-- **(S2) Profile positivity certificate** (task C-B2; (M) Remark 9.10, l. 2979-3048;
(C) Prop. `induction`, l. 463-475; `induction.py`, `closure`, l. 336):
`P̂(m) > 0` on `[-1, 1]` for all ten cells. Proved by the Bernstein certificates `CB2.certP_k`
(see the module docstring). -/
theorem profilePos_cell (k : Fin 10) : ProfilePos (cell k) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := matchCI_cell
  fin_cases k
  · exact CB2.profilePos_of_certs h0 CB2.certP_0
  · exact CB2.profilePos_of_certs h1 CB2.certP_1
  · exact CB2.profilePos_of_certs h2 CB2.certP_2
  · exact CB2.profilePos_of_certs h3 CB2.certP_3
  · exact CB2.profilePos_of_certs h4 CB2.certP_4
  · exact CB2.profilePos_of_certs h5 CB2.certP_5
  · exact CB2.profilePos_of_certs h6 CB2.certP_6
  · exact CB2.profilePos_of_certs h7 CB2.certP_7
  · exact CB2.profilePos_of_certs h8 CB2.certP_8
  · exact CB2.profilePos_of_certs h9 CB2.certP_9

/-- **Closure endpoint certificate** (task C-B2; (M) Lemma 9.9 and Remark 9.10, l. 2950-3048;
(C) Prop. `induction`, l. 463-475; `induction.py`, `closure`, l. 333-343):
`J₁ > 0`, `V₀ > 0`, and `V₁ > 0` on `Ω` for all ten cells. Proved by the Bernstein certificates
`CB2.certJ_k`, `CB2.certV0_k_i`, `CB2.certV1_k_i` (see the module docstring). -/
theorem closureEndpoints_cell (k : Fin 10) : ClosureEndpoints (cell k) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := matchCI_cell
  fin_cases k
  · exact CB2.closureEndpoints_of_certs h0 (CB2.certs_of_checkTraps CB2.certJ_0)
      (CB2.certs_of_five CB2.certV0_0_0 CB2.certV0_0_1 CB2.certV0_0_2 CB2.certV0_0_3 CB2.certV0_0_4)
      (CB2.certs_of_five CB2.certV1_0_0 CB2.certV1_0_1 CB2.certV1_0_2 CB2.certV1_0_3 CB2.certV1_0_4)
  · exact CB2.closureEndpoints_of_certs h1 (CB2.certs_of_checkTraps CB2.certJ_1)
      (CB2.certs_of_five CB2.certV0_1_0 CB2.certV0_1_1 CB2.certV0_1_2 CB2.certV0_1_3 CB2.certV0_1_4)
      (CB2.certs_of_five CB2.certV1_1_0 CB2.certV1_1_1 CB2.certV1_1_2 CB2.certV1_1_3 CB2.certV1_1_4)
  · exact CB2.closureEndpoints_of_certs h2 (CB2.certs_of_checkTraps CB2.certJ_2)
      (CB2.certs_of_five CB2.certV0_2_0 CB2.certV0_2_1 CB2.certV0_2_2 CB2.certV0_2_3 CB2.certV0_2_4)
      (CB2.certs_of_five CB2.certV1_2_0 CB2.certV1_2_1 CB2.certV1_2_2 CB2.certV1_2_3 CB2.certV1_2_4)
  · exact CB2.closureEndpoints_of_certs h3 (CB2.certs_of_checkTraps CB2.certJ_3)
      (CB2.certs_of_five CB2.certV0_3_0 CB2.certV0_3_1 CB2.certV0_3_2 CB2.certV0_3_3 CB2.certV0_3_4)
      (CB2.certs_of_five CB2.certV1_3_0 CB2.certV1_3_1 CB2.certV1_3_2 CB2.certV1_3_3 CB2.certV1_3_4)
  · exact CB2.closureEndpoints_of_certs h4 (CB2.certs_of_checkTraps CB2.certJ_4)
      (CB2.certs_of_five CB2.certV0_4_0 CB2.certV0_4_1 CB2.certV0_4_2 CB2.certV0_4_3 CB2.certV0_4_4)
      (CB2.certs_of_five CB2.certV1_4_0 CB2.certV1_4_1 CB2.certV1_4_2 CB2.certV1_4_3 CB2.certV1_4_4)
  · exact CB2.closureEndpoints_of_certs h5 (CB2.certs_of_checkTraps CB2.certJ_5)
      (CB2.certs_of_five CB2.certV0_5_0 CB2.certV0_5_1 CB2.certV0_5_2 CB2.certV0_5_3 CB2.certV0_5_4)
      (CB2.certs_of_five CB2.certV1_5_0 CB2.certV1_5_1 CB2.certV1_5_2 CB2.certV1_5_3 CB2.certV1_5_4)
  · exact CB2.closureEndpoints_of_certs h6 (CB2.certs_of_checkTraps CB2.certJ_6)
      (CB2.certs_of_five CB2.certV0_6_0 CB2.certV0_6_1 CB2.certV0_6_2 CB2.certV0_6_3 CB2.certV0_6_4)
      (CB2.certs_of_five CB2.certV1_6_0 CB2.certV1_6_1 CB2.certV1_6_2 CB2.certV1_6_3 CB2.certV1_6_4)
  · exact CB2.closureEndpoints_of_certs h7 (CB2.certs_of_checkTraps CB2.certJ_7)
      (CB2.certs_of_five CB2.certV0_7_0 CB2.certV0_7_1 CB2.certV0_7_2 CB2.certV0_7_3 CB2.certV0_7_4)
      (CB2.certs_of_five CB2.certV1_7_0 CB2.certV1_7_1 CB2.certV1_7_2 CB2.certV1_7_3 CB2.certV1_7_4)
  · exact CB2.closureEndpoints_of_certs h8 (CB2.certs_of_checkTraps CB2.certJ_8)
      (CB2.certs_of_five CB2.certV0_8_0 CB2.certV0_8_1 CB2.certV0_8_2 CB2.certV0_8_3 CB2.certV0_8_4)
      (CB2.certs_of_five CB2.certV1_8_0 CB2.certV1_8_1 CB2.certV1_8_2 CB2.certV1_8_3 CB2.certV1_8_4)
  · exact CB2.closureEndpoints_of_certs h9 (CB2.certs_of_checkTraps CB2.certJ_9)
      (CB2.certs_of_five CB2.certV0_9_0 CB2.certV0_9_1 CB2.certV0_9_2 CB2.certV0_9_3 CB2.certV0_9_4)
      (CB2.certs_of_five CB2.certV1_9_0 CB2.certV1_9_1 CB2.certV1_9_2 CB2.certV1_9_3 CB2.certV1_9_4)

/-- **(S3) Closure** holds for all ten cells, by Lemma 9.9 (`closure_of_endpoints`) and
`closureEndpoints_cell`
((M) l. 2950-2968, 2982). -/
theorem closure_cell (k : Fin 10) : Closure (cell k) :=
  closure_of_endpoints (cellSane_cell k) (closureEndpoints_cell k)

/-- Regression example (AI-assisted audit QS-R1-E2): `P̂` is **not** even, so (S2) and the closure
endpoints must be
(and are) certified on the full ranges `m ∈ [-1, 1]`: `P̂₀(1) - P̂₀(-1) = 2 Σ_{j odd} c_j =
1.236553378`. -/
theorem Phat_cell0_asymm : Phat (cell 0) 1 - Phat (cell 0) (-1) = 1236553378 / 10 ^ 9 := by
  simp [Phat, cell, cell0, Fin.sum_univ_succ]
  norm_num

end QStab.Sec9
