/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32CyclicNaturalExceptionalTail
public import LeanPool.Freely290.Candidate32ExceptionalSparseRows
public import LeanPool.Freely290.SharedWindowSquareExceptions
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR512

/-! # Candidate 32 deep aux short group 14

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

private def candidate32DeepTarget480C : SplitBinaryQuartic :=
  ⟨0, 0, -1, 0, 5, 0, 13⟩
private def candidate32DeepTarget480Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-2, 1), (3, 0), (0, 2), (-3, 1), (-2, 2),
    (4, 0), (-4, 1), (-3, 2), (0, 3), (1, 3), (-4, 2), (5, 1), (-2, 3), (-3, 3), (5, 2),
    (6, 0), (-6, 1), (-4, 3), (0, 4), (1, 4), (-6, 2), (5, 3), (-7, 1), (-4, 4), (-7, 2),
    (-6, 3), (8, 0), (-8, 1), (1, 5), (-2, 5), (-7, 3), (-8, 2), (-3, 5), (-6, 4), (9, 0),
    (-4, 5), (9, 1), (-8, 3), (-7, 4), (0, 6), (1, 6), (-2, 6), (-10, 1), (-3, 6),
    (-8, 4), (-10, 2), (-4, 6), (-7, 5), (5, 6), (-11, 1), (-10, 3), (-8, 5), (-11, 2),
    (-6, 6), (-2, 7), (-3, 7), (-11, 3), (-12, 1), (9, 5), (-12, 2), (5, 7), (-8, 6),
    (-11, 4), (-10, 5), (-12, 3), (13, 0), (1, 8), (9, 6), (-7, 7), (-12, 4), (-11, 5),
    (13, 3), (-8, 7), (5, 8), (-14, 2), (9, 7), (-14, 3), (-15, 1), (-8, 8), (-15, 2),
    (5, 9), (-15, 3), (-6, 9), (-16, 1), (-15, 4), (-15, 5), (-10, 9), (-8, 10), (-19, 3),
    (0, 13), (-19, 7), (13, 13)]
private def candidate32DeepTarget480LongProfiles : Fin 13 → List ℕ :=
  ![[1, 0, 2, 7, 14, 28], [3, 5, 21, 35, 49, 56, 203], [3, 2, 0, 7, 42, 49],
    [1, 3, 7, 42, 14, 406], [3, 5, 7, 42, 49, 203], [5, 0, 4, 7, 21, 70],
    [1, 0, 2, 14, 21, 28], [1, 0, 3, 14, 21, 70], [1, 0, 4, 7, 14, 77],
    [1, 9, 14, 77, 35, 56, 609], [5, 15, 21, 28, 35, 203], [3, 2, 0, 28, 35, 49],
    [1, 12, 7, 63, 84, 28, 609]]
private def candidate32DeepTarget480LongWhich : Fin 169 → Fin 13 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def candidate32DeepTarget480LongTail :
    PeriodicShiftTailRepresentation candidate32DeepTarget480C.matrix :=
  candidate32CyclicNaturalAuxTail (T :=
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]) 13 (by decide +kernel)
    4821453 candidate32DeepTarget480LongProfiles candidate32DeepTarget480LongWhich
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def candidate32DeepTarget480Sparse0 (k : Fin 153) : CompactQuaternaryVector :=
  (#[⟨39, -19, -11, 0⟩, ⟨156, 26, -39, 0⟩, ⟨234, 74, -3, 0⟩, ⟨221, -157, -4, -2⟩,
          ⟨351, 55, -1, 0⟩, ⟨117, 265, -19, 0⟩, ⟨208, -275, -8, -1⟩, ⟨403, -169, -52, -2⟩,
          ⟨299, -292, -37, -1⟩, ⟨494, 143, -13, -1⟩, ⟨429, -261, -4, 0⟩,
          ⟨468, -258, -5, 0⟩, ⟨611, 68, -1, -1⟩, ⟨585, -189, -41, 0⟩,
          ⟨507, -247, -143, 0⟩, ⟨117, -485, -16, 0⟩, ⟨520, -350, -35, -2⟩,
          ⟨585, 315, -1, 0⟩, ⟨741, -109, -20, 0⟩, ⟨598, -353, -8, -1⟩,
          ⟨104, 546, -39, -2⟩, ⟨364, 513, -15, -1⟩, ⟨572, 403, -65, -1⟩,
          ⟨312, 558, -17, 0⟩, ⟨702, 366, -5, 0⟩, ⟨689, -400, -1, -1⟩, ⟨858, -214, -11, 0⟩,
          ⟨780, 338, -39, 0⟩, ⟨936, -82, -3, 0⟩, ⟨377, -625, -4, -2⟩, ⟨975, -29, -12, 0⟩,
          ⟨936, 226, -19, 0⟩, ⟨403, 652, -5, -1⟩, ⟨650, 546, -39, -2⟩,
          ⟨871, 396, -15, -1⟩, ⟨871, 416, -13, -1⟩, ⟨1053, -131, -4, 0⟩,
          ⟨741, -561, -8, 0⟩, ⟨767, -556, -1, -1⟩, ⟨897, 461, -15, 0⟩,
          ⟨585, -689, -52, 0⟩, ⟨351, -771, -16, 0⟩, ⟨130, -818, -35, -2⟩,
          ⟨1053, -361, -53, 0⟩, ⟨741, -655, -20, 0⟩, ⟨1144, -245, -5, -1⟩,
          ⟨1001, -481, -13, -2⟩, ⟨910, -579, -15, -1⟩, ⟨793, -676, -91, -1⟩,
          ⟨975, 547, -9, 0⟩, ⟨702, 730, -31, 0⟩, ⟨494, -829, -1, -1⟩, ⟨312, 878, -11, 0⟩,
          ⟨468, -858, -13, 0⟩, ⟨1209, -355, -3, 0⟩, ⟨871, -703, -4, -2⟩,
          ⟨1326, 94, -1, 0⟩, ⟨39, -957, -32, 0⟩, ⟨1300, -275, -8, -1⟩,
          ⟨598, 858, -39, -2⟩, ⟨572, -891, -15, -1⟩, ⟨1118, -585, 0, -1⟩,
          ⟨117, -989, -4, 0⟩, ⟨429, 951, -5, 0⟩, ⟨1118, -627, -12, -1⟩,
          ⟨1404, -214, -11, 0⟩, ⟨1170, 598, -13, 0⟩, ⟨234, -1018, -3, 0⟩,
          ⟨806, -870, -9, -2⟩, ⟨195, -1037, -1, 0⟩, ⟨1287, 525, -19, 0⟩,
          ⟨182, -1055, -8, -1⟩, ⟨1209, -644, -15, -3⟩, ⟨1300, -565, -37, -1⟩,
          ⟨637, -988, -13, -1⟩, ⟨1521, -181, -9, 0⟩, ⟨936, -882, -31, 0⟩,
          ⟨1001, 848, -1, -1⟩, ⟨1521, 267, -37, 0⟩, ⟨1326, 598, -39, 0⟩,
          ⟨702, 1010, -3, 0⟩, ⟨715, -1015, -4, -2⟩, ⟨780, -998, -1, 0⟩,
          ⟨1053, -879, -32, 0⟩, ⟨1430, -557, -5, -1⟩, ⟨1586, -286, -91, -2⟩,
          ⟨182, -1163, -11, -1⟩, ⟨1274, 741, -39, -1⟩, ⟨975, -961, -9, 0⟩,
          ⟨1521, -505, -5, 0⟩, ⟨1664, -205, -1, -1⟩, ⟨1287, -787, -15, 0⟩,
          ⟨1560, -494, -13, 0⟩, ⟨1404, 698, -3, 0⟩, ⟨442, -1182, -9, -2⟩,
          ⟨1677, 315, -1, 0⟩, ⟨1248, -866, -19, 0⟩, ⟨988, -1029, -21, -1⟩,
          ⟨1417, -741, 0, -2⟩, ⟨1742, 189, -63, -1⟩, ⟨1352, -819, 0, -1⟩,
          ⟨1404, -794, -69, 0⟩, ⟨1755, 275, -5, 0⟩, ⟨1768, 263, -1, -1⟩,
          ⟨1755, -331, -11, 0⟩, ⟨312, -1274, -13, 0⟩, ⟨1755, 373, -3, 0⟩,
          ⟨1742, 378, -87, -2⟩, ⟨780, 1186, -1, 0⟩, ⟨1209, 993, -19, 0⟩,
          ⟨416, -1289, -8, -1⟩, ⟨1222, -1014, -39, -2⟩, ⟨689, 1228, -41, -1⟩,
          ⟨1690, -559, -208, -1⟩, ⟨1521, -807, -4, 0⟩, ⟨1521, -817, -5, 0⟩,
          ⟨52, 1355, -1, -1⟩, ⟨1248, 1034, -11, 0⟩, ⟨858, 1222, -13, 0⟩,
          ⟨1053, 1153, -3, 0⟩, ⟨1924, 222, -9, -2⟩, ⟨1872, 406, -1, 0⟩,
          ⟨1482, -918, -19, 0⟩, ⟨572, -1341, -21, -1⟩, ⟨1963, -195, 0, -2⟩,
          ⟨1586, 839, -37, -1⟩, ⟨1963, 260, -13, -1⟩, ⟨1989, -183, -43, 0⟩,
          ⟨1989, -223, -47, 0⟩, ⟨1768, -699, -27, -1⟩, ⟨2028, -58, -11, 0⟩,
          ⟨2028, 78, -65, 0⟩, ⟨1989, 329, -23, 0⟩, ⟨2041, -157, -4, -2⟩,
          ⟨1443, -1043, -12, 0⟩, ⟨2067, -47, -19, 0⟩, ⟨1859, 652, -5, -1⟩,
          ⟨1261, -1183, -52, -2⟩, ⟨1846, 683, -37, -1⟩, ⟨2093, 104, -13, -1⟩,
          ⟨2067, -287, -4, 0⟩, ⟨1833, 743, -5, 0⟩, ⟨2119, 68, -1, -1⟩,
          ⟨2106, 214, -15, 0⟩, ⟨1014, 1326, -13, 0⟩, ⟨2028, 490, -3, 0⟩,
          ⟨2002, -558, -9, -2⟩, ⟨195, 1505, -51, 0⟩, ⟨2145, -213, -20, 0⟩,
          ⟨520, -1493, -5, -1⟩, ⟨767, -1443, 0, -2⟩, ⟨2041, 552, -15, -1⟩,
          ⟨1612, -1053, 0, -1⟩] :
        Array CompactQuaternaryVector).getD
    k.val ⟨0, 0, 0, 0⟩
private theorem candidate32DeepTarget480Rows0 :
    ∀ k : Fin 153,
      compactQuaternaryValue
          (compactQuaternaryCoefficients candidate32DeepTarget480C.matrix)
          (candidate32DeepTarget480Sparse0 k) =
        ((31668 * k.val + 2639 : ℕ) : ℤ) :=
  by decide +kernel
private def candidate32DeepTarget480Profiles : Fin 13 → List ℕ :=
  ![[0, 1, 2, 7, 14, 28], [3, 8, 21, 35, 49, 56], [0, 11, 2, 7, 42, 49],
    [1, 12, 7, 42, 14, 49], [3, 8, 7, 42, 49, 84], [0, 5, 4, 7, 21, 70],
    [0, 1, 2, 14, 21, 28], [0, 1, 3, 14, 21, 70], [0, 1, 4, 7, 14, 77],
    [1, 12, 14, 77, 35, 56], [2, 15, 21, 28, 35, 56], [0, 11, 2, 28, 35, 49],
    [1, 12, 7, 63, 84, 28]]
private def candidate32DeepTarget480Which : Fin 169 → Fin 13 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def candidate32DeepTarget480Extra : Fin 13 → Bool :=
  ![false, true, false, true, true, false, false, false, false, true, true, false, true]
private def candidate32DeepTarget480Tail :
    PeriodicShiftTailRepresentation candidate32DeepTarget480C.matrix :=
  by
  apply
    candidate32CyclicNaturalExceptionalTail (T :=
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]) 13
      (by decide +kernel) 91728 4821453 candidate32DeepTarget480Profiles
      candidate32DeepTarget480Which candidate32DeepTarget480Extra (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro n hn hb; exact candidate32DeepTarget480LongTail.represents n hn hb
  · intro n hb hr;
    exact
      candidate32ExceptionalSparseRows candidate32DeepTarget480Sparse0
        candidate32DeepTarget480Rows0 (by omega) hr

theorem candidate32DeepQuadTarget480_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 480).toQuadraticForm') :
    Universal Q :=
  by
  have hform :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := (candidate32FullUpgradeQuadTarget 480)) (B :=
        candidate32DeepTarget480C.matrix) (by decide +kernel))
  exact
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate32DeepTarget480C candidate32DeepTarget480Tail sharedBinaryWindowBasisR512
      91728 15 candidate32DeepTarget480Pairs
      (sharedWindowSliceExceptions 0
        [(10985, 13), (13182, 13), (15379, 13), (19773, 13), (21970, 13), (24167, 13),
          (25519, 13), (31434, 13), (37349, 13), (39546, 13), (41743, 13), (44447, 13),
          (46137, 13), (48334, 13), (49517, 13), (50531, 13), (52559, 13), (54925, 13),
          (65910, 13), (68107, 13), (71487, 13), (72501, 13), (74698, 13), (76895, 13),
          (77402, 13), (81289, 13), (83317, 13), (83486, 13), (88218, 13)])
      (fun _ ↦ le_rfl)
      (fun e he hs ↦ by
        simpa only [Nat.zero_add] using
          sharedWindowSliceExceptions_sound 0
            [(10985, 13), (13182, 13), (15379, 13), (19773, 13), (21970, 13), (24167, 13),
              (25519, 13), (31434, 13), (37349, 13), (39546, 13), (41743, 13),
              (44447, 13), (46137, 13), (48334, 13), (49517, 13), (50531, 13),
              (52559, 13), (54925, 13), (65910, 13), (68107, 13), (71487, 13),
              (72501, 13), (74698, 13), (76895, 13), (77402, 13), (81289, 13),
              (83317, 13), (83486, 13), (88218, 13)]
            (by decide +kernel) e he (by simpa only [Nat.zero_add] using hs))
      (by decide +kernel) hc f hform

end Freely290
