/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32NearData

/-! One-step transition witnesses out of rows 36 to 44 at length 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_36_37 : Done 3 stage3 stage4 304 36 37 :=
  Done.single 3 stage3 stage4 304 36
    ((0x0000000002d0905b1011a0410c91b87d1271ec5805c1609810913c010ef15c67 <<< 768) +
     (0x129158360b0148470181348501a1b0890a506c1d11e2187e0d60509208f0c04f <<< 512) +
     (0x06f0dc4306c2086f08913c830922645b0d80e4370cf2601b0df0ec2a1221e065 <<< 256) +
     0x02415c100cc1247c096104640200e09a05f100480c81b4540e5028310b70e060)
    (by decide +kernel)

theorem done3_37_38 : Done 3 stage3 stage4 304 37 38 :=
  Done.single 3 stage3 stage4 304 37
    ((0x0000000010c15c3b0361349407f0702504c13c2b0b00c87112d1e80111a12072 <<< 768) +
     (0x0180707b096198000e311c8503a2780503b1a86d0520d82800201c7d01f0c06d <<< 512) +
     (0x0d624c8d0592701302d2484e01315c2e0e01a0490e41045c0790b4450e81f862 <<< 256) +
     0x11818c0311b078610111287e129180920b91d04009d0bc870ac1d49300a18464)
    (by decide +kernel)

theorem done3_36_38 : Done 3 stage3 stage4 304 36 38 :=
  done3_36_37.join done3_37_38

theorem done3_38_39 : Done 3 stage3 stage4 304 38 39 :=
  Done.single 3 stage3 stage4 304 38
    ((0x000000000b8060291270d07e07e12c540b51906b0a8064020ed01c7604b08c71 <<< 768) +
     (0x1241f43b0a92549d0890f43c0070e8721011203b0b00d81706c0b46c0130e84f <<< 512) +
     (0x0f52640111e19c711160cc820e00c0910620a8510701185b08f038321101d408 <<< 256) +
     0x045160540b90805904a1f42e018004780b425c4f01d220140af128540d615c3e)
    (by decide +kernel)

theorem done3_36_39 : Done 3 stage3 stage4 304 36 39 :=
  done3_36_38.join done3_38_39

theorem done3_39_40 : Done 3 stage3 stage4 304 39 40 :=
  Done.single 3 stage3 stage4 304 39
    ((0x000000000281986104611c8604a0ec2606a0781812a08c8901f01c7b0fe0485a <<< 768) +
     (0x08c0345c04a2744c11208c560980203801c2104303b0647505f0582011307405 <<< 512) +
     (0x08f1987a10a0885b006184460630509903f0242105f2108d0262085a0ae19865 <<< 256) +
     0x0ad1582910400c2a065188391070b4811131b8930dd0c41209d0582d1042281e)
    (by decide +kernel)

theorem done3_36_40 : Done 3 stage3 stage4 304 36 40 :=
  done3_36_39.join done3_39_40

theorem done3_40_41 : Done 3 stage3 stage4 304 40 41 :=
  Done.single 3 stage3 stage4 304 40
    ((0x000000000970944d0d90786d0322642901114c040ae0c44f00f080321262242e <<< 768) +
     (0x01015c140f81543302f0f82d0c90587311c1449501b0547d024028380d30cc22 <<< 512) +
     (0x0961942204c160461211c4310211f88f0be024810fa170940880343611e1f800 <<< 256) +
     0x11b1a86c04e2440d10b16484112260020ce110330d613c170dc0a4820870306a)
    (by decide +kernel)

theorem done3_36_41 : Done 3 stage3 stage4 304 36 41 :=
  done3_36_40.join done3_40_41

theorem done3_41_42 : Done 3 stage3 stage4 304 41 42 :=
  Done.single 3 stage3 stage4 304 41
    ((0x0000000005122c3d08e20c650b71501c04a170760971d0910c40f00c0d107481 <<< 768) +
     (0x0e41d03d05f1c06407c0d40f06321874068014940c1010610e911c9705f18c2b <<< 512) +
     (0x051260310ed1f4000f60e03601c1c05505f21c250531c09b0511949a12c22496 <<< 256) +
     0x032050070c10d8260df1d84d03d1f4990f51482c0a90d83b0bb1e43111d0e804)
    (by decide +kernel)

theorem done3_36_42 : Done 3 stage3 stage4 304 36 42 :=
  done3_36_41.join done3_41_42

theorem done3_42_43 : Done 3 stage3 stage4 304 42 43 :=
  Done.single 3 stage3 stage4 304 42
    ((0x0000000000e06c1609c00c4711c03854058050290b90ac2a0801341508700844 <<< 768) +
     (0x0cd224281220d83102a2642c0ad1780803902c9e04e21c3e0321280f0840940a <<< 512) +
     (0x0d11801c0ce144770360444f12b16c0f025118920680ac520fd210840c80ec71 <<< 256) +
     0x0dc1e87b0f21b81b029238431120e03a0d32607e0011a01a0570181a0fb04054)
    (by decide +kernel)

theorem done3_36_43 : Done 3 stage3 stage4 304 36 43 :=
  done3_36_42.join done3_42_43

theorem done3_43_44 : Done 3 stage3 stage4 304 43 44 :=
  Done.single 3 stage3 stage4 304 43
    ((0x000000000560f49a10e0388c11f00c900670d80c08c1a479017198820081f00c <<< 768) +
     (0x01d140820101c87c04b0c8480412389e0db1349b1002343d0eb1d09200515822 <<< 512) +
     (0x09e084070281545906220444000008740a706c460291743d04605c5e0600443c <<< 256) +
     0x1021284b08b1c074080054000a71c47a10e2505c11415c6f0620e45603b23c09)
    (by decide +kernel)

theorem done3_36_44 : Done 3 stage3 stage4 304 36 44 :=
  done3_36_43.join done3_43_44

theorem done3_44_45 : Done 3 stage3 stage4 304 44 45 :=
  Done.single 3 stage3 stage4 304 44
    ((0x0000000005f1881d03a1948c0d0128311260c8790ed21c1d0d60f45811d1944c <<< 768) +
     (0x0b00789d0d912422089204320852607a04b04c231270a4031231186b0981e088 <<< 512) +
     (0x12903c770290a43210119c900ba1b8711100f8310920542e0ab0a07d08e2083b <<< 256) +
     0x0e608c910b71188e0c407046121198750ea134730b80a0760a6044350b20984a)
    (by decide +kernel)

theorem done3_36_45 : Done 3 stage3 stage4 304 36 45 :=
  done3_36_44.join done3_44_45

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
