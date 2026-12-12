/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WaveTurbulence.Frozen.Theorems.RegularAsymptotics
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_regularAsymptotics :
    WaveTurbulence.WTPrefix fun (P : WaveTurbulence.WTParams) ↦
      ∀ p < P.D,
        ∀ r ≤ p,
          ∀ (R : WaveTurbulence.Mom P.d → ℝ),
            WaveTurbulence.InputRemainder P R r →
              ∀ n ≤ P.N (p + 1) ^ 4,
                have F : WaveTurbulence.Mom P.d → ℝ := fun (k : WaveTurbulence.Mom P.d) ↦
                  HAdd.hAdd (α := ℝ)
                    ((P.φ (P.δ * (↑r : ℝ)) : WaveTurbulence.Mom P.d → ℝ) k : ℝ) (R k);
                (∀ (Q : WaveTurbulence.RegCpl),
                    Q.wf = Bool.true →
                      Q.size = 2 * n →
                        ∀ (LG : WaveTurbulence.LayeredGarden 2),
                          Q.Decodes LG.garden →
                            (∀ (a : WaveTurbulence.GNode LG.garden.tree), LG.layer a = r) →
                              (WaveTurbulence.XNormRestr (d := P.d) P.η (30 * P.d)
                                  (30 * P.d) (WaveTurbulence.timeBox (↑r : ℝ) (↑r : ℝ))
                                  Set.univ
                                  fun (ts : Fin 2 → ℝ) (k : WaveTurbulence.Mom P.d) ↦
                                  WaveTurbulence.KQstar P.L P.γ P.δ (fun (_x : ℕ) ↦ F) LG
                                      (ts 0) (ts 1) k -
                                    WaveTurbulence.RegCpl.app P.δ (↑r : ℝ) F Q (ts 0) (ts 1)
                                      k) ≤
                                WaveTurbulence.regBound P n 1) ∧
                  (∀ (X : WaveTurbulence.RegChain),
                      X.wf = Bool.true →
                        X.size = 2 * n →
                          ∀ (LG : WaveTurbulence.LayeredGarden 1),
                            X.DecodesTree LG.garden →
                              ∀ q' ≤ r,
                                (∀ (a : WaveTurbulence.GNode LG.garden.tree),
                                    LG.layer a =
                                      if
                                          a.val.2 =
                                            X.lonePath then
                                        q'
                                      else r) →
                                  (WaveTurbulence.XNormRestr (d := P.d) P.η (30 * P.d) 0
                                      (WaveTurbulence.timeBoxGt (↑r : ℝ) (↑q' : ℝ)) Set.univ
                                      fun (ts : Fin 2 → ℝ) (k : WaveTurbulence.Mom P.d) ↦
                                      WaveTurbulence.KTstar P.L P.γ P.δ (fun (_x : ℕ) ↦ F) LG
                                          (ts 0) (ts 1) k -
                                        WaveTurbulence.RegChain.app P.δ (↑r : ℝ) F X
                                          (LG.garden.sig 0) (ts 0) (ts 1) k) ≤
                                    WaveTurbulence.regBound P n 1) ∧
                    (∀ (Q : WaveTurbulence.RegCpl),
                        Q.wf = Bool.true →
                          Q.dominant = Bool.true →
                            Q.size = 2 * n →
                              (WaveTurbulence.XNorm00Restr (1 - P.η)
                                    (WaveTurbulence.timeBox (↑r : ℝ) (↑r : ℝ)) Set.univ
                                    fun (ts : Fin 2 → ℝ) (_x : Unit) ↦
                                    (↑(WaveTurbulence.RegCpl.JB (↑r : ℝ) Q (ts 0) (ts 1)) :
                                      ℂ)) ≤
                                  ENNReal.ofReal (P.C₁ * P.C₁ ^ n) ∧
                                ∀ Z ∈ WaveTurbulence.specialSets Q.links,
                                  WaveTurbulence.SNormR (30 * P.d) (30 * P.d)
                                      (WaveTurbulence.RegCpl.Mstar F Z Q (0, []) (1, [])) ≤
                                    ENNReal.ofReal (P.C₁ * P.C₁ ^ n)) ∧
                      (∀ (X : WaveTurbulence.RegChain),
                          X.wf = Bool.true →
                            X.dominant = Bool.true →
                              X.size = 2 * n →
                                ∀ (ζ : ℤˣ),
                                  ∀ q' ≤ r,
                                    (WaveTurbulence.XNorm00Restr (1 - P.η)
                                          (WaveTurbulence.timeBoxGt (↑r : ℝ) (↑q' : ℝ))
                                          Set.univ fun (ts : Fin 2 → ℝ) (_x : Unit) ↦
                                          (↑(WaveTurbulence.RegChain.JBtree (↑r : ℝ) X
                                                (ts 0) (ts 1)) :
                                            ℂ)) ≤
                                        ENNReal.ofReal (P.C₁ * P.C₁ ^ n) ∧
                                      ∀ Z ∈ WaveTurbulence.specialSets (X.treeLinks ζ),
                                        WaveTurbulence.SNormR (30 * P.d) 0
                                            (WaveTurbulence.RegChain.Nstar F Z X ζ
                                              (0, [])) ≤
                                          ENNReal.ofReal (P.C₁ * P.C₁ ^ n)) ∧
                        (r = p →
                          (∀ (k : WaveTurbulence.Mom P.d), R k = 0) →
                            ∀ t ∈ Set.Icc (↑p : ℝ) ((↑p : ℝ) + 1),
                              ∀ (k : WaveTurbulence.Mom P.d),
                                ∑ᶠ (Q : WaveTurbulence.RegCpl) (_ :
                                    Q.wf = Bool.true ∧
                                      Q.dominant = Bool.true ∧ Q.size = 2 * n),
                                    WaveTurbulence.RegCpl.app P.δ (↑p : ℝ) F Q t t k =
                                  (↑(WaveTurbulence.wkeTaylorTerm
                                        (⇑(P.φ (P.δ * (↑p : ℝ))) :
                                          WaveTurbulence.Mom P.d → ℝ)
                                        P.δ (↑p : ℝ) n t k) :
                                    ℂ)) :=
  _root_.WaveTurbulence.regularAsymptotics
