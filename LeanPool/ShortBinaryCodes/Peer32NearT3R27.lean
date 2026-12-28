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

/-! One-step transition witnesses out of rows 27 to 35 at length 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_27_28 : Done 3 stage3 stage4 304 27 28 :=
  Done.single 3 stage3 stage4 304 27
    ((0x0000000006a2389708f1241b0ad254200701a4580421740b04224c8f01314895 <<< 768) +
     (0x02d0c05200b2008b06b06c751021a42205f1544a0d62389900011c3606a1b005 <<< 512) +
     (0x0be13c930de0400906226c531011208d0000e0691020009109a05c560c124431 <<< 256) +
     0x1150903c04e1049c0130e87d08603029020094040dc1bc77020164020682002e)
    (by decide +kernel)

theorem done3_28_29 : Done 3 stage3 stage4 304 28 29 :=
  Done.single 3 stage3 stage4 304 28
    ((0x000000000810747c05f2283311501067071060160e9128300111d85d11c0506b <<< 768) +
     (0x0710841b0fe0604210d054410401489c1212480a1000c8250ad1f0561031ac75 <<< 512) +
     (0x0b81748c0011b84d0a1140091081d4550900900d0ad224240182009906a0b443 <<< 256) +
     0x1242483a0d918076113118390c311c4407603c330c71984104b19c8b0570ac9d)
    (by decide +kernel)

theorem done3_27_29 : Done 3 stage3 stage4 304 27 29 :=
  done3_27_28.join done3_28_29

theorem done3_29_30 : Done 3 stage3 stage4 304 29 30 :=
  Done.single 3 stage3 stage4 304 29
    ((0x00000000062220660d30b84d0742784d09e1b039037210690bc0e86707711406 <<< 768) +
     (0x0631780300825c5b0d1008840d21489402f0e472115184570c120c1e02920029 <<< 512) +
     (0x02a0a44f10a0ec1a0e60942b0ad21c340a10cc3b0502644000e0345d0af02042 <<< 256) +
     0x11d0f8611110384a055110230860602412e1b0260c41202a09205c0006a00859)
    (by decide +kernel)

theorem done3_27_30 : Done 3 stage3 stage4 304 27 30 :=
  done3_27_29.join done3_29_30

theorem done3_30_31 : Done 3 stage3 stage4 304 30 31 :=
  Done.single 3 stage3 stage4 304 30
    ((0x000000000c70bc3d0801e4880011387e0d61f0840ff0981e03b08c8b06a22469 <<< 768) +
     (0x02a1345e11a09c9703f1cc5c096000370ca070550f7024690e31707d0ad1f07d <<< 512) +
     (0x0381d888115224550762000010b2180805b038250d6224210ba0783b0931a821 <<< 256) +
     0x0cf1ac8209a2442c0ec0047207603c8c12e13c410d3114750a80845706b19c44)
    (by decide +kernel)

theorem done3_27_31 : Done 3 stage3 stage4 304 27 31 :=
  done3_27_30.join done3_30_31

theorem done3_31_32 : Done 3 stage3 stage4 304 31 32 :=
  Done.single 3 stage3 stage4 304 31
    ((0x0000000006e0c00d1241ec020621107700e1a45b0ad19c55107054780551b83d <<< 768) +
     (0x0de0dc5508b080260be090280d113c9a10a1742f0520784c09c0bc190ad00833 <<< 512) +
     (0x0620a08b1111d41d05a210670561103907b12c8f0711c82d0561ec610042142e <<< 256) +
     0x0370d4810ec148450f3158190101849704a22c1c0490903a10309c080ec0cc63)
    (by decide +kernel)

theorem done3_27_32 : Done 3 stage3 stage4 304 27 32 :=
  done3_27_31.join done3_31_32

theorem done3_32_33 : Done 3 stage3 stage4 304 32 33 :=
  Done.single 3 stage3 stage4 304 32
    ((0x0000000008a244511032406705e1e46a046220870632300d09e12c5702901842 <<< 768) +
     (0x0e70244405514c5906104c260060f4070821f0540191a0180c3204651101307b <<< 512) +
     (0x07116c780590104906e1f40e11f0486a1182146e0620585403b278220fb1e09c <<< 256) +
     0x0ec248890020b4470a60c44c0ca08c3d0e115c7802a0e08412c23c9d12e00813)
    (by decide +kernel)

theorem done3_27_33 : Done 3 stage3 stage4 304 27 33 :=
  done3_27_32.join done3_32_33

theorem done3_33_34 : Done 3 stage3 stage4 304 33 34 :=
  Done.single 3 stage3 stage4 304 33
    ((0x0000000010d1147b0e21d09905f01c8207a1307309a0783c0b11e4540de25c24 <<< 768) +
     (0x09703464120214260ad0cc780b6074330200b04b04c26c4408c0e4280c31844a <<< 512) +
     (0x031088980001807711219c540ff2742406f2142f0db104790bf0b40c10b18860 <<< 256) +
     0x11c1740d00d19c8c0fb170530e4208240ac104570b31102308d1402c07b1980a)
    (by decide +kernel)

theorem done3_27_34 : Done 3 stage3 stage4 304 27 34 :=
  done3_27_33.join done3_33_34

theorem done3_34_35 : Done 3 stage3 stage4 304 34 35 :=
  Done.single 3 stage3 stage4 304 34
    ((0x0000000005610c120031d84d0780d4740780a46906e100960251d04900015c4b <<< 768) +
     (0x0ad1c8070680287d04b190620681dc4007206c0f1142602811c26c990c30c481 <<< 512) +
     (0x06d0200b03720c3703c2648e09a21c430ad2182d12c1607b0ed18c750900b414 <<< 256) +
     0x0ab0505e04920c530ad1989c05619c8f0d724c500fe0f44c0bc0303d10f0ec53)
    (by decide +kernel)

theorem done3_27_35 : Done 3 stage3 stage4 304 27 35 :=
  done3_27_34.join done3_34_35

theorem done3_35_36 : Done 3 stage3 stage4 304 35 36 :=
  Done.single 3 stage3 stage4 304 35
    ((0x000000000280d4950b80d09203f01c0f0ad0d82509819c2a04f13c4f04001009 <<< 768) +
     (0x1260b49205f05043036200080a20288001f1f4690df184340980f00305c12046 <<< 512) +
     (0x006124890911807c0310940c0ea2501a0850bc950ba19c281261a44b04205868 <<< 256) +
     0x0891787710b0c45502d188291290284b0992080205a0682405f1e88709d0408c)
    (by decide +kernel)

theorem done3_27_36 : Done 3 stage3 stage4 304 27 36 :=
  done3_27_35.join done3_35_36

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
