/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MRiscX.Examples.OtpProof
public import LeanPool.MRiscX.Hoare.HoareRules
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_S_SEQ :
    ∀ {L_b'' : Set UInt64} (P R Q : Assertion) (c : Code) (l : UInt64)
      (L_w L_b L_w' L_b' : Set UInt64),
      L_w ∩ L_b = ∅ →
        L_w ≠ ∅ →
          L_w' ∩ L_b' = ∅ →
            L_w' ⊆ L_b ∧ L_w ∩ L_w' = ∅ →
              hoareTripleUp P R l L_w L_b c →
                (∀ l' ∈ L_w, hoareTripleUp R Q l' L_w' L_b' c) →
                  L_b'' = L_b ∩ L_b' → hoareTripleUp P Q l L_w' L_b'' c :=
  _root_.S_SEQ

public theorem problem_proof_otp :
    ∀ (p k c l : UInt64),
      hoareTripleUp
        (fun (st : MState) ↦
          (p < k ∧
              k < c ∧ c.toNat + l.toNat < UInt64.size ∧ p + l - 1 < k ∧ k + l - 1 < c) ∧
            ¬st.terminated = Bool.true)
        (fun (st : MState) ↦
          ∀ i < l,
            st.getMemoryAt (c + i) = st.getMemoryAt (p + i) ^^^ st.getMemoryAt (k + i) ∧
              ¬st.terminated = Bool.true)
        0 {14} ({n : UInt64 | n > 14} ∪ {0})
        {
          instructionMap :=
            (13 ↦ Instr.Jump ".loop";
              (12 ↦ Instr.Decrement (UInt64.ofNat 3);
                (11 ↦ Instr.Increment (UInt64.ofNat 2);
                  (10 ↦ Instr.Increment (UInt64.ofNat 1);
                    (9 ↦ Instr.Increment (UInt64.ofNat 0);
                      (8 ↦ Instr.StoreWord (UInt64.ofNat 7) (UInt64.ofNat 2);
                        (7 ↦ Instr.XOR (UInt64.ofNat 7) (UInt64.ofNat 5) (UInt64.ofNat 6);
                          (6 ↦ Instr.LoadWordReg (UInt64.ofNat 6) (UInt64.ofNat 1);
                            (5 ↦ Instr.LoadWordReg (UInt64.ofNat 5) (UInt64.ofNat 0);
                              (4 ↦ Instr.JumpEqZero (UInt64.ofNat 3) "finish";
                                (3 ↦ Instr.LoadImmediate (UInt64.ofNat 3) l;
                                  (2 ↦ Instr.LoadAddress (UInt64.ofNat 2) c;
                                    (1 ↦ Instr.LoadAddress (UInt64.ofNat 1) k;
                                      (0 ↦ Instr.LoadAddress (UInt64.ofNat 0) p;
                                        TMap.empty Instr.Panic)))))))))))))),
          labels := p("finish" ↦ 14; p(".loop" ↦ 4; p("main" ↦ 0; PMap.empty))) } :=
  _root_.proof_otp
