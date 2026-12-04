/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SharedBinaryInitialWindow

/-! # Shared binary window basis r32

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for shared binary window basis r 32 row 0. -/
def sharedBinaryWindowBasisR32Row0 : Fin 4 → ℕ :=
  ![freelyPackedNat%[
      0x100000000,
      0x000000030000000000000012000000000000021c000000000001027000000000,
      0x020104800000001002029c00000200100429c00100020020104a000100040090,
      0xa702000202102439c005000802804320001100540d0a7282008244191a700402,
      0x08088071a0005207106529da0308865494a70529020a2490ca0342d3152639f0,
      0x062d1713529d98a02656c52e805984c51daa70dc21d147429e5085e0680e5a39,
      0x0c2cccb3af093944c1b9e7410693682d736423152a6a9c79b0e649ca7011a932,
      0x4d27856839c2e3dcca2b14b539dc2a40ae1c494c96e492a74a85f125add20e51,
      0xfdc1328ec72dbe78d2570d4e7b185592c362df123cedca447791af1278f2bcef,
      0x119c6eade1574ad79d6e6b93b7894dbb0e75796663deb69c257b96e89def7640,
      0xf3a7cb6a9f32b98bd3dc47bd4e78ea55acd7325e9dbde56bcc373acf4bd7a795,
      0x2e3bccf2e5e6599af699ba71c6cf356c7dca97afeb395ef439e3fa9eb174ed7b,
      0x7ac39d975adce7b4ef1d9e66bf6b730fd7bc6ff1d8b7edcf2bfe75b9f76bdeff
    ],
    freelyPackedNat%[
        0x1,
        0x0000000000000002000000000000001400000000000002080000000000010140,
        0x0000000002000a00000000100004100000020000080a00010000004101420000,
        0x0008001208000004020410140009000002080a40000001100841000202040209,
        0x0a001806000410560000020801030805024200590142184300020a1e02050313,
        0x080412480248130c0a0b004009450b4e000c1810024811060a0c101709021b02,
        0x084a001a010c0249084708160a4e11140046121508420b1402090a5308411149,
        0x0206020c0b42085e084c18420302091b0244104309461358000a1a05080d185c,
        0x0a040a5e0a460901004f02140b091a57004e125e01081143084d184d0b460317,
        0x0a4a1852014e1b1a024d0a5a02471954084e120d0b061a560a470a1f010d095b,
        0x0242180e0a4c11150a491a5e014b134e020e0a510b06194f0a4e10590b4b1a17,
        0x084c1a540b0c0b5e0a43124e0b07131d08420a57094e195a020d125b0a4d1947,
        0x0a4e121e094a1357080f1a5c034d0b5b0a46185f034e1b1d0a4f1a570b4f1b5f
      ],
    freelyPackedNat%[
        0x100000000,
        0x000000030000000000000012000000000000021c000000000001027000000000,
        0x020104800000001002029c00000200100429c00100020020104a000100040090,
        0xa702000202102439c005000802804320001100540d0a7282008244191a700402,
        0x08088071a0005207106529da0308865494a70529020a2490ca0342d3152639f0,
        0x062d1713529d98a02656c52e805984c51daa70dc21d147429e5085e0680e5a39,
        0x0c2cccb3af093944c1b9e7410693682d736423152a6a9c79b0e649ca7011a932,
        0x4d27856839c2e3dcca2b14b539dc2a40ae1c494c96e492a74a85f125add20e51,
        0xfdc1328ec72dbe78d2570d4e7b185592c362df123cedca447791af1278f2bcef,
        0x119c6eade1574ad79d6e6b93b7894dbb0e75796663deb69c257b96e89def7640,
        0xf3a7cb6a9f32b98bd3dc47bd4e78ea55acd7325e9dbde56bcc373acf4bd7a795,
        0x2e3bccf2e5e6599af699ba71c6cf356c7dca97afeb395ef439e3fa9eb174ed7b,
        0x7ac39d975adce7b4ef1d9e66bf6b730fd7bc6ff1d8b7edcf2bfe75b9f76bdeff
      ],
    freelyPackedNat%[
        0x10000000000000002,
        0x0000000000000011000000000000020200000000000100100000000002000220,
        0x0000001000011100000200000200200100000010011300000002001022200001,
        0x0200010010030000002002320000001012011102002100012002030200101011,
        0x3100020220310223020120120102113100020230322102131230013100030101,
        0x0212211002111213312021021221223003200101311221302221122330001212,
        0x2111012010233203120012102113020031222332330010030231012302103322,
        0x0132130311022000320120131032313131121230223100212103331021300322,
        0x0211300311300211333300123003111230312223031301201112132123333011,
        0x2133321233002033122113233201233123031212312333221110233112332102,
        0x3312313322211323102131120330233230333131031232310313021322223111,
        0x3321033312331120231231313133022311233200323303131330312333023331,
        0x2230323331133112213123231213322133132311233212333123133233313333
      ]]

/-- The packed integer data used for shared binary window basis r 32 row 1. -/
def sharedBinaryWindowBasisR32Row1 : Fin 4 → ℕ :=
  ![freelyPackedNat%[
      0x10000000000000001,
      0x0000000000000007000000000000004e000000000000104800000000001014e0,
      0x000000004010a70000000400402090000100040090a701000100081214e00100,
      0x020060104c0002100881614e1800081440d0a70030044024024b000128054090,
      0xa795021088c9254e13060214207249003508895217e84509647099e713408420,
      0xcd329ac71e064894f7202d8b881634e32082c2a855591a902ccd3b4e211a4760,
      0xd2f73488e344a2292d2ae4c194ff039a0cbd234f44473924595961a4c9331cf1,
      0x48a748d2b709a442526e9d0c3eccd1a7a148cf7635e0728cb5994a387a83b9df,
      0x381cd091e761caa62a4d59d5c59caf521e93656f0b987339fb60ce5fb5ea3d58,
      0xf6a7c65b5aa59866c9d6b73ce83b76f61c3372d8fabda15f9c74bcef634dd38d,
      0x46fa9af72d8d397ec1a9716b9e1bbcec73d6a78ccb68d570b5afdb9256f5e233,
      0xfcd5ad6e699aef85ce3f46b5bfc36b4fb71ccb3bd6e6dca7793cf1b1af5b16f8,
      0xbdcb67ced5bf0e79dbe7296fba5e55f8e772dab73cf56bdeef99af5edcf7b7ef
    ],
    freelyPackedNat%[
        0x100000000,
        0x0000000100000000000000040000000000000044000000000000111000000000,
        0x0010010000000000400444000000040000444000010000010010010000001001,
        0x1500000004044044400004100004004010000101005110000005014011110004,
        0x4001040041440004045054411004101001154001441001041540040445105445,
        0x0101414014440410440011151044511500511414004541054405404010514501,
        0x0014101115400414100511544114405004100144410454004151145514101000,
        0x5405441550451444415405044541000151055150101545511044150054441011,
        0x0450411505041114415105515411144550400515054450551045511544154111,
        0x0454054550505504541154141141414455144141454415015014505505111450,
        0x1551504441154455544505411154551005415405554441544501151054511545,
        0x1544500541514115114451505415451054550151415414144555144515050055,
        0x5115455014555501514045155451505504455554151145415515144551545555
      ],
    freelyPackedNat%[
        0x10000000000000001,
        0x0000000000000007000000000000004e000000000000104800000000001014e0,
        0x000000004010a70000000400402090000100040090a701000100081214e00100,
        0x020060104c0002100881614e1800081440d0a70030044024024b000128054090,
        0xa795021088c9254e13060214207249003508895217e84509647099e713408420,
        0xcd329ac71e064894f7202d8b881634e32082c2a855591a902ccd3b4e211a4760,
        0xd2f73488e344a2292d2ae4c194ff039a0cbd234f44473924595961a4c9331cf1,
        0x48a748d2b709a442526e9d0c3eccd1a7a148cf7635e0728cb5994a387a83b9df,
        0x381cd091e761caa62a4d59d5c59caf521e93656f0b987339fb60ce5fb5ea3d58,
        0xf6a7c65b5aa59866c9d6b73ce83b76f61c3372d8fabda15f9c74bcef634dd38d,
        0x46fa9af72d8d397ec1a9716b9e1bbcec73d6a78ccb68d570b5afdb9256f5e233,
        0xfcd5ad6e699aef85ce3f46b5bfc36b4fb71ccb3bd6e6dca7793cf1b1af5b16f8,
        0xbdcb67ced5bf0e79dbe7296fba5e55f8e772dab73cf56bdeef99af5edcf7b7ef
      ],
    freelyPackedNat%[
        0x1000000000000000100000000,
        0x0000000500000000000000410000000000001014000000000010005000000000,
        0x4000104000000400001014000100000041014100000004000504000001004104,
        0x0500011000004101540000001040441000041010104150005011001040540000,
        0x0054010410010051004141400405010105450400501411550411404404510140,
        0x5504040550141145104440104040140410405114050105505400054105104114,
        0x0150050515045140050445014401101441501410455054551005105151040051,
        0x1010554401441415005100410541115450014441110114454054014545505450,
        0x1104511044154050504514405111110045114415514541041114551154040505,
        0x5550511144511454144141445455401150540555101445114555500514451055,
        0x4515015050450545511454145150441515410550550145014455114501145540,
        0x4551504514155054511145550054154151455415044114554544115411115540,
        0x5415150451444515055055111445515454554141445511545150551545155455
      ]]

/-- The packed integer data used for shared binary window basis r 32 words. -/
def sharedBinaryWindowBasisR32Words : Fin 2 → Fin 4 → ℕ :=
  ![sharedBinaryWindowBasisR32Row0, sharedBinaryWindowBasisR32Row1]

private theorem sharedBinaryWindowBasisR32Left0 :
    finiteShiftMask (fun x : ℤ ↦ x ^ 2 + 0 * x) (fun _ ↦ 1) (binaryShiftMaskRange 32) =
      freelyPackedNat%[
          0x1,
          0x0000000000000002000000000000001000000000000002000000000000010000,
          0x0000000002000000000000100000000000020000000000010000000000020000,
          0x0000001000000000020000000001000000000200000000100000000200000001,
          0x0000000200000010000002000001000002000010000200010002001002010213
        ] :=
  by decide +kernel

theorem sharedBinaryWindowBasisR32Word00 :
    sharedBinaryWindowBasisR32Words 0 0 = binaryShiftMask 32 0 (-1) :=
  by
  change
    sharedBinaryWindowBasisR32Words 0 0 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (-1 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (0 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left0]
  decide +kernel

theorem sharedBinaryWindowBasisR32Word01 :
    sharedBinaryWindowBasisR32Words 0 1 = binaryShiftMask 32 0 (0) :=
  by
  change
    sharedBinaryWindowBasisR32Words 0 1 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (0 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (0 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left0]
  decide +kernel

theorem sharedBinaryWindowBasisR32Word02 :
    sharedBinaryWindowBasisR32Words 0 2 = binaryShiftMask 32 0 (1) :=
  by
  change
    sharedBinaryWindowBasisR32Words 0 2 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (1 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (0 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left0]
  decide +kernel

theorem sharedBinaryWindowBasisR32Word03 :
    sharedBinaryWindowBasisR32Words 0 3 = binaryShiftMask 32 0 (2) :=
  by
  change
    sharedBinaryWindowBasisR32Words 0 3 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (2 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (0 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left0]
  decide +kernel

private theorem sharedBinaryWindowBasisR32Left1 :
    finiteShiftMask (fun x : ℤ ↦ x ^ 2 + 1 * x) (fun _ ↦ 1) (binaryShiftMaskRange 32) =
      freelyPackedNat%[
          0x100000000,
          0x0000000100000000000000040000000000000040000000000000100000000000,
          0x0010000000000000400000000000040000000000010000000000010000000000,
          0x0400000000004000000000100000000010000000004000000004000000010000,
          0x0001000000040000004000001000001000004000040001000100040040101045
        ] :=
  by decide +kernel

theorem sharedBinaryWindowBasisR32Word10 :
    sharedBinaryWindowBasisR32Words 1 0 = binaryShiftMask 32 1 (-1) :=
  by
  change
    sharedBinaryWindowBasisR32Words 1 0 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (-1 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (1 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left1]
  decide +kernel

theorem sharedBinaryWindowBasisR32Word11 :
    sharedBinaryWindowBasisR32Words 1 1 = binaryShiftMask 32 1 (0) :=
  by
  change
    sharedBinaryWindowBasisR32Words 1 1 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (0 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (1 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left1]
  decide +kernel

theorem sharedBinaryWindowBasisR32Word12 :
    sharedBinaryWindowBasisR32Words 1 2 = binaryShiftMask 32 1 (1) :=
  by
  change
    sharedBinaryWindowBasisR32Words 1 2 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (1 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (1 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left1]
  decide +kernel

theorem sharedBinaryWindowBasisR32Word13 :
    sharedBinaryWindowBasisR32Words 1 3 = binaryShiftMask 32 1 (2) :=
  by
  change
    sharedBinaryWindowBasisR32Words 1 3 =
      finiteShiftMask (fun y : ℤ ↦ 2 * y ^ 2 + (2 : ℤ) * y)
        (fun _ : ℤ ↦
          finiteShiftMask (fun x : ℤ ↦ x ^ 2 + (1 : ℤ) * x) (fun _ : ℤ ↦ (1 : ℕ))
            (binaryShiftMaskRange 32))
        (binaryShiftMaskRange 32)
  rw [sharedBinaryWindowBasisR32Left1]
  decide +kernel

/-- The packed integer data used for shared binary window basis r 32. -/
def sharedBinaryWindowBasisR32 : BinaryWindowBasis :=
  BinaryWindowBasis.ofExact 32 sharedBinaryWindowBasisR32Words
    (by
      intro a b
      fin_cases a <;> fin_cases b
      · exact sharedBinaryWindowBasisR32Word00
      · exact sharedBinaryWindowBasisR32Word01
      · exact sharedBinaryWindowBasisR32Word02
      · exact sharedBinaryWindowBasisR32Word03
      · exact sharedBinaryWindowBasisR32Word10
      · exact sharedBinaryWindowBasisR32Word11
      · exact sharedBinaryWindowBasisR32Word12
      · exact sharedBinaryWindowBasisR32Word13)

end Freely290
