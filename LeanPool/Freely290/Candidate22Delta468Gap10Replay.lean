/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

meta import LeanPool.Freely290.PackedNumeral -- shake: keep
public import LeanPool.Freely290.Candidate22Delta468Gap10ResidueData
public import LeanPool.Freely290.DiagonalResidueReplay

/-! Packed coordinate access for the candidate 22 substitutions. -/

@[expose] public section

namespace Freely290.Candidate22Delta468Gap10Replay

/-- Substitution coefficients in matrix, row, column order, biased by 256. -/
def packedCoefficients : ℕ :=
  freelyPackedNat%[
    0x0000000000000000000000000000000000000000000000008443a0af97b3f21d,
    0x0258c461105a84822f0b9142a08f8883e21b01b3bd602feb54722d0a7c3d1f4f,
    0x8853d1f50aa7bf5e2fe583d1bf017c4320cf8854320d0aa7c0e1efe584324301,
    0x91431fb0788431faf565c55e9018e4c21f017c3f9ff0d85442110459c061d075,
    0x8489ed167744a01006e40212f772c2625092644a01007740212f76e402130972,
    0xc6e13009b4024900843ca0f057b411fd0e58bbdf7085a3fa3914913d20707883,
    0xd206f565bae19018e341e301913f216ff8843a04f665c2e22fcb548229087744,
    0xa01006e401eef772c25dd092644a01008443a0f057b3f1fd0e58c45f7085a40a,
    0x3914843d1f0fa7b3d214faa6bae09035a341f703773ba01006e401eef772bddd,
    0xd09263ba01007c409ff0d853c2110459bfe1d0758379ed169e42200fe953c201,
    0x0499bce00efc23f2370189402130992401ef098dc6e0109da402130977402130,
    0x96e401ef0972c6e0109264021309623f9fb056b4120cf666bbe1f023e4721f0b,
    0x8440a1b017b3c208f858bce1507a837a2d0a7c3fa1b018544208f8a7c3615075,
    0x848a2d0a8944a010092401eef78dc25dd09da44a01006f42a08f8783e21b014c,
    0xbd602fe4b4722d0a7c3d210fa853d1ecfa59badf903a63420b037c3ca0af9854,
    0x121d02a7bbe1105583822f0b91431f2fd8843216fdb3c0e0b068e4c1ff0f6f41,
    0x1eaff783c9fcf69abd5defc4b381d908913d9f8f888421e701b3c2dfefeb5391,
    0xd50a91411ff0b883c9ed02b3c05f2fc8e441c311913f2030b8843a1502b3bfe0,
    0xefc8e3c23f11773d213036e3ea00f472b95ef00263d2130384431f4f87b431f5,
    0x0a58c0de2fea8431bf01913f1ff0b88439ed02b3bfdf2fc8e3c1c3116f3f1ff0,
    0xb78439ed024cbfdf2fc723c1c3116f42a1104783e1ff0d4cbd60501723ca4110,
    0x843d20cf87b3d20d0a58bf61efea83d243016f4320efd78431eafd4cc0df7067,
    0x24c2030f6f3d9f10478422030d4cc2dfd0172439c1107c429ff0b5e4120aff80,
    0xc4e2302584b9ed027c3d215005e41a090059badf700583d2271b7c3d9eb015e3,
    0xf202fb59c15f10d58349fd0a6242200fe6b3c2010466bce00ef3e3f237017c43,
    0x215005e3ea090059c55f70058432271b843d2010aa241a0104a6bae00fba83d2,
    0x37137c3d9ff0b5e3f20aff80bb6230258349ed028943213039241a00f48dc6de,
    0xf00da4321303773ea19006e3d1faf772b960109263ea190084432010aa23ea01,
    0x04a6c5600fba843237139e3f9fb05954120cf699bbe1f02c24721f0b7c40a030,
    0xd853c1f10459bfde5075837a15167c3c9f6f985411e502a7bbdf10558381d30b,
    0x843c9f3057b412050e58bbe0b085a3f9c9146f3d1f2fd783d216fd4cbf60b067,
    0x2341ff0f913d20efd883d1eafdb3bf5f7068e342030f84409e7017b3c1f8f858,
    0xbcded07a8379d50a84429eb01a241202fba6bedf10da84b9fd0a843da1701a23,
    0xf1fefba6c16110da834a050a7c42a030b5e411f6ff80c4ddf02584ba15026f43,
    0x207077843206f59ac561901724c1e3016f3d1fb07783d1faf59abade90172342,
    0x1f01843fa030d7b441f104a6c05e507a848a15167c439f305853f2050ea7c460,
    0xb08a6409c9146f3da110478421ff0d4cc2e05017243a411091412030b883ca15,
    0x02b3c060efc8e4423f116f41216ff783ca04f69abd622fc4b3822908913da08f,
    0x8884221b01b3c2e02feb53922d0a7c43a0af9853f21d02a7c461105584822f0b,
    0x843fa1b017b44208f858c361507a848a2d0a91411eaff883c9fcf665bd5defcb,
    0x5381d9086f3d9f8f878421e7014cc2dfefe4b391d50a8941a190092431faf78d,
    0xc6e0109da41a19007741a19006e431faf772c6e01092641a19007c3da030b5e3,
    0xf1f6ff80bb5df025834a15028442a1701a2411fefba6bee110da84ba050a6f3d,
    0x20707783d206f59abae190172341e3016f431fb0778431faf59ac55e901724c2,
    0x1f0191429f8f8883e1e701b3bd5fefeb5471d50a6f3f1eaff78439fcf69ac2dd,
    0xefc4b481d908843f9e7017b441f8f858c35ed07a8489d50a7c439f6f9853f1e5,
    0x02a7c45f10558481d30b7c431f0fa8543214fa59c560903a64c1f7038443210f,
    0xa7b431ecfaa6c55f9035a4c20b03623ea07036b431f4fa66c0de30c3e47a190c,
    0x6240200fa6b402010c66c6e01033e402370362419fb036b3d20cfa66bf61f0c3,
    0xe389e90c893ba01009240212f78dbde2509da3ba0100773ba01006e40212f772,
    0xbde2509263ba0100623e9fb036b4320cfa66c0e1f0c3e479e90c6241a07036b3,
    0xd1f4fa66bf5e30c3e38a190c9e401f50095402190099c6e0700c2402071b9e3e,
    0xa070395431f4fa99c0de30cc247a190c9e419fb03953d20cfa99bf61f0cc2389,
    0xe90c9e41a0703953d1f4fa99bf5e30cc238a190c9e40200fa95402010c99c6e0,
    0x103c240237039e3e9fb03954320cfa99c0e1f0cc2479e90c62401f5006b40219,
    0x0066c6e07003e402071b893ba010092401eef78dbdddd09da3ba01008944a010,
    0x09240212f78dc262509da44a01008940212f79240213098dc6e1300654024900
  ]

/-- Extract a signed coefficient with one natural shift. -/
def packedChanges (i : Fin 100) : Matrix (Fin 4) (Fin 4) ℤ := fun j k ↦
  ((packedCoefficients >>> (9 * (16 * i.val + 4 * j.val + k.val))) % 512 : ℕ) - (256 : ℤ)

theorem packedChanges_eq : packedChanges = candidate22Delta468Gap10Change := by
  have checked :
      (List.finRange 100).all (fun i ↦ (List.finRange 4).all (fun j ↦
        (List.finRange 4).all (fun k ↦
          packedChanges i j k == candidate22Delta468Gap10Change i j k))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at checked
  funext i j k
  exact checked i j k

/-- Replay the residue grid using the checked packed coefficients. -/
theorem packedBlock_eq_true (kind : RegularDiagonalKind) (coefficient : ℕ)
    (good : ℤ → Bool) (w : ℕ) (a : Fin 27) (choose : Fin 27 → Fin 27 → Fin 100) :
    ResidueGridReplay.gridCheck packedChanges ((w : ℤ) % 27) a
        (fun b c ↦ good (DiagonalResidueReplay.diagonalValue kind a.val b.val c.val +
          (coefficient : ℤ) * (w : ℤ) ^ 2)) choose = true ↔
      rationalPeriodicResidueBlockCheck (regularDiagonalMatrix kind) 27 coefficient
        candidate22Delta468Gap10Change good w a choose = true := by
  rw [packedChanges_eq]
  exact DiagonalResidueReplay.diagonalBlock_eq_true kind 27 coefficient
    candidate22Delta468Gap10Change good w a choose

/-- Select the packed lookup for the five tables using these substitutions. -/
scoped instance (priority := 1300) packedBlockDecidable (kind : RegularDiagonalKind)
    (coefficient : ℕ) (good : ℤ → Bool) (w : ℕ) (a : Fin 27)
    (choose : Fin 27 → Fin 27 → Fin 100) :
    Decidable (rationalPeriodicResidueBlockCheck (regularDiagonalMatrix kind) 27 coefficient
      candidate22Delta468Gap10Change good w a choose = true) :=
  decidable_of_iff _ (packedBlock_eq_true kind coefficient good w a choose)

end Freely290.Candidate22Delta468Gap10Replay
