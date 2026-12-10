/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

/-!
# Weighted relation-algebra replay checkpoint selection

The unsplit source for the comparison is commit `22c3ab5d9e45ca5399698dc70aaa8e2f835ed7d4`.
The original and repeated baseline builds ran the same project import target with
twelve Lean threads and sampled each compiler's anonymous RSS plus swap. Rank the
original optimization's certificate modules by the greatest sample for each file.
Retain candidates with missing coverage and fill the remaining slots with the
highest observed peaks, including ties at the boundary of 179 slots.
The comments below give the recorded maxima in KiB at selection time.
-/

public section

namespace RACert

/-- Certificate sources to regenerate with replay checkpoints, relative to the project. -/
def selectedReplayCertificates : List String :=
  ["Atoms7/S2N2/C0/S12.lean", -- 1900804
   "Atoms7/S2N2/C0/S14.lean", -- 1915424
   "Atoms7/S2N2/C0/S24.lean", -- 1900060
   "Atoms7/S2N2/C0/S25.lean", -- 1892608
   "Atoms7/S2N2/C0/S26.lean", -- 1956020
   "Atoms7/S2N2/C0/S28.lean", -- 1878604
   "Atoms7/S2N2/C0/S36.lean", -- 1904124
   "Atoms7/S2N2/C0/S48.lean", -- 1905844
   "Atoms7/S2N2/C0/S49.lean", -- 1933500
   "Atoms7/S4N1/C0/S100.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S103.lean", -- 1964840
   "Atoms7/S4N1/C0/S105.lean", -- 1936616
   "Atoms7/S4N1/C0/S106.lean", -- 1892908
   "Atoms7/S4N1/C0/S125.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S132.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S146.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S147.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S152.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S157.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S158.lean", -- 1880820
   "Atoms7/S4N1/C0/S159.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S163.lean", -- 1892084
   "Atoms7/S4N1/C0/S169.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S170.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S171.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S173.lean", -- 1875516
   "Atoms7/S4N1/C0/S184.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S185.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S186.lean", -- 1875612
   "Atoms7/S4N1/C0/S187.lean", -- 1901848
   "Atoms7/S4N1/C0/S191.lean", -- 1945556
   "Atoms7/S4N1/C0/S196.lean", -- 1892124
   "Atoms7/S4N1/C0/S197.lean", -- 1894176
   "Atoms7/S4N1/C0/S200.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S201.lean", -- 1904448
   "Atoms7/S4N1/C0/S205.lean", -- 2003172
   "Atoms7/S4N1/C0/S206.lean", -- 2002716
   "Atoms7/S4N1/C0/S207.lean", -- 1934512
   "Atoms7/S4N1/C0/S215.lean", -- 1887048
   "Atoms7/S4N1/C0/S219.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S229.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S246.lean", -- 1947512
   "Atoms7/S4N1/C0/S247.lean", -- 1947860
   "Atoms7/S4N1/C0/S81.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S83.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S88.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S90.lean", -- no baseline sample
   "Atoms7/S6N0/C0/S137.lean", -- 1900156
   "Atoms7/S6N0/C0/S158.lean", -- 1923636
   "Atoms7/S6N0/C0/S160.lean", -- 1909556
   "Atoms7/S6N0/C0/S167.lean", -- 1897108
   "Atoms7/S6N0/C0/S168.lean", -- 1933240
   "Atoms7/S6N0/C0/S173.lean", -- 1870000
   "Atoms7/S6N0/C0/S176.lean", -- 1887340
   "Atoms7/S6N0/C0/S177.lean", -- 1923232
   "Atoms7/S6N0/C0/S181.lean", -- 1908492
   "Atoms7/S6N0/C0/S182.lean", -- 1884192
   "Atoms7/S6N0/C0/S183.lean", -- 1983788
   "Atoms7/S6N0/C0/S188.lean", -- 1912056
   "Atoms7/S6N0/C0/S230.lean", -- 1880032
   "Atoms7/S6N0/C0/S231.lean", -- 1884656
   "Atoms7/S6N0/C0/S246.lean", -- 1916896
   "Atoms7/S6N0/C0/S276.lean", -- 1887536
   "Atoms7/S6N0/C0/S277.lean", -- 1872040
   "Atoms7/S6N0/C0/S278.lean", -- 1886672
   "Atoms7/S6N0/C0/S3.lean", -- no baseline sample
   "Atoms7/S6N0/C0/S303.lean", -- 1927860
   "Atoms7/S6N0/C0/S304.lean", -- 1911140
   "Atoms7/S6N0/C0/S330.lean", -- 1909296
   "Atoms7/S6N0/C0/S331.lean", -- 1883124
   "Atoms7/S6N0/C0/S332.lean", -- 1898716
   "Atoms7/S6N0/C0/S334.lean", -- 1910480
   "Atoms7/S6N0/C0/S341.lean", -- 1920788
   "Atoms7/S6N0/C0/S346.lean", -- 1929948
   "Atoms7/S6N0/C0/S347.lean", -- 1902488
   "Atoms7/S6N0/C0/S376.lean", -- 1876612
   "Atoms7/S6N0/C0/S384.lean", -- 1906740
   "Atoms7/S6N0/C0/S385.lean", -- 1884536
   "Atoms7/S6N0/C0/S406.lean", -- 1964404
   "Atoms7/S6N0/C0/S410.lean", -- 1891416
   "Atoms7/S6N0/C0/S411.lean", -- 1878380
   "Atoms7/S6N0/C0/S416.lean", -- 1885912
   "Atoms7/S6N0/C0/S420.lean", -- 1887928
   "Atoms7/S6N0/C0/S421.lean", -- 1888776
   "Atoms7/S6N0/C0/S423.lean", -- 1894904
   "Atoms7/S6N0/C0/S424.lean", -- 1901216
   "Atoms7/S6N0/C0/S426.lean", -- 1886204
   "Atoms7/S6N0/C0/S427.lean", -- 1941580
   "Atoms7/S6N0/C0/S429.lean", -- 1878356
   "Atoms7/S6N0/C0/S430.lean", -- 1881724
   "Atoms7/S6N0/C0/S434.lean", -- 1877792
   "Atoms7/S6N0/C0/S437.lean", -- 1944212
   "Atoms7/S6N0/C0/S439.lean", -- 1872436
   "Atoms7/S6N0/C0/S443.lean", -- 1921992
   "Atoms7/S6N0/C0/S446.lean", -- 1871680
   "Atoms7/S6N0/C0/S448.lean", -- 1923228
   "Atoms7/S6N0/C0/S450.lean", -- 1880600
   "Atoms7/S6N0/C0/S452.lean", -- 1937912
   "Atoms7/S6N0/C0/S456.lean", -- 1874048
   "Atoms7/S6N0/C0/S458.lean", -- 1911548
   "Atoms7/S6N0/C0/S463.lean", -- 1873220
   "Atoms7/S6N0/C0/S464.lean", -- 1923532
   "Atoms7/S6N0/C0/S468.lean", -- 1934788
   "Atoms7/S6N0/C0/S47.lean", -- 1874128
   "Atoms7/S6N0/C0/S478.lean", -- 1871040
   "Atoms7/S6N0/C0/S481.lean", -- 1902952
   "Atoms7/S6N0/C0/S494.lean", -- 1889600
   "Atoms7/S6N0/C0/S497.lean", -- 1874048
   "Atoms7/S6N0/C0/S501.lean", -- 1899436
   "Atoms7/S6N0/C0/S502.lean", -- 1902668
   "Atoms7/S6N0/C0/S507.lean", -- 1944216
   "Atoms7/S6N0/C0/S509.lean", -- 1910268
   "Atoms7/S6N0/C0/S510.lean", -- 1926360
   "Atoms7/S6N0/C0/S511.lean", -- 1873904
   "Atoms7/S6N0/C0/S515.lean", -- 1871576
   "Atoms7/S6N0/C0/S519.lean", -- 1913796
   "Atoms7/S6N0/C0/S521.lean", -- 1869884
   "Atoms7/S6N0/C0/S523.lean", -- 1870280
   "Atoms7/S6N0/C0/S526.lean", -- 1884600
   "Atoms7/S6N0/C0/S529.lean", -- 1886744
   "Atoms7/S6N0/C0/S532.lean", -- 1882272
   "Atoms7/S6N0/C0/S533.lean", -- 1884188
   "Atoms7/S6N0/C0/S534.lean", -- 1886136
   "Atoms7/S6N0/C0/S537.lean", -- 1875792
   "Atoms7/S6N0/C0/S562.lean", -- 1932960
   "Atoms7/S6N0/C0/S564.lean", -- 1909860
   "Atoms7/S6N0/C0/S568.lean", -- 1876312
   "Atoms7/S6N0/C0/S572.lean", -- 1899908
   "Atoms7/S6N0/C0/S573.lean", -- 1882012
   "Atoms7/S6N0/C0/S574.lean", -- 1889700
   "Atoms7/S6N0/C0/S575.lean", -- 1885696
   "Atoms7/S6N0/C0/S577.lean", -- 1873476
   "Atoms7/S6N0/C0/S578.lean", -- 1890588
   "Atoms7/S6N0/C0/S586.lean", -- 1881328
   "Atoms7/S6N0/C0/S590.lean", -- 1879924
   "Atoms7/S6N0/C0/S595.lean", -- 1905120
   "Atoms7/S6N0/C0/S598.lean", -- 1875372
   "Atoms7/S6N0/C0/S609.lean", -- 1905248
   "Atoms7/S6N0/C0/S624.lean", -- 1929764
   "Atoms7/S6N0/C0/S625.lean", -- 1871716
   "Atoms7/S6N0/C0/S635.lean", -- 1888420
   "Atoms7/S6N0/C0/S637.lean", -- 1881452
   "Atoms7/S6N0/C0/S638.lean", -- 1873596
   "Atoms7/S6N0/C0/S639.lean", -- 1910928
   "Atoms7/S6N0/C0/S65.lean", -- 1875984
   "Atoms7/S6N0/C0/S653.lean", -- 1889484
   "Atoms7/S6N0/C0/S654.lean", -- 1884260
   "Atoms7/S6N0/C0/S67.lean", -- 1928888
   "Atoms7/S6N0/C0/S671.lean", -- 1870848
   "Atoms7/S6N0/C0/S680.lean", -- 1882076
   "Atoms7/S6N0/C0/S687.lean", -- 1927128
   "Atoms7/S6N0/C0/S694.lean", -- 1869468
   "Atoms7/S6N0/C0/S696.lean", -- 1906340
   "Atoms7/S6N0/C0/S698.lean", -- 1907788
   "Atoms7/S6N0/C0/S699.lean", -- 1881348
   "Atoms7/S6N0/C0/S700.lean", -- 1879408
   "Atoms7/S6N0/C0/S706.lean", -- 1953852
   "Atoms7/S6N0/C0/S713.lean", -- 1877364
   "Atoms7/S6N0/C0/S718.lean", -- 1885020
   "Atoms7/S6N0/C0/S726.lean", -- 1906044
   "Atoms7/S6N0/C0/S728.lean", -- 1897788
   "Atoms7/S6N0/C0/S730.lean", -- 1910396
   "Atoms7/S6N0/C0/S731.lean", -- 1897440
   "Atoms7/S6N0/C0/S732.lean", -- 1901420
   "Atoms7/S6N0/C0/S733.lean", -- 1893672
   "Atoms7/S6N0/C0/S735.lean", -- 1873548
   "Atoms7/S6N0/C0/S742.lean", -- 1906664
   "Atoms7/S6N0/C0/S743.lean", -- 1933760
   "Atoms7/S6N0/C0/S751.lean", -- 1887252
   "Atoms7/S6N0/C0/S755.lean", -- 1937744
   "Atoms7/S6N0/C0/S756.lean", -- 1895944
   "Atoms7/S6N0/C0/S757.lean", -- 1895872
   "Atoms7/S6N0/C0/S761.lean", -- 1875984
   "Atoms7/S6N0/C0/S763.lean", -- 1907260
   "Atoms7/S6N0/C0/S766.lean", -- 1874928
   "Atoms7/S6N0/C0/S770.lean", -- 1925868
   "Atoms7/S6N0/C0/S773.lean", -- 1899996
   "Atoms7/S6N0/C0/S789.lean", -- 1893828
   "Atoms7/S6N0/C0/S796.lean"] -- 1870288

/-- Additional certificate sources with a peak of at least 89.5% of the project maximum
in the Azure VM build of `25c66171057147178c8c662e02352e1a628860d5`. The build used
eight Lean threads on cores 8–15 and sampled the anonymous RSS of each compiler.
The comments give the observed peaks in KiB.

Pass this list explicitly to `RACert.CheckpointGeneration.run` to regenerate these
checkpoints. Prepend `"--check"` to check the generated sources. -/
def highMemoryReplayCertificates : List String :=
  ["Atoms7/S2N2/C0/S5.lean", -- 1763696
   "Atoms7/S2N2/C0/S7.lean", -- 1828348
   "Atoms7/S2N2/C0/S11.lean", -- 1845216
   "Atoms7/S2N2/C0/S18.lean", -- 1789644
   "Atoms7/S2N2/C0/S19.lean", -- 1780524
   "Atoms7/S2N2/C0/S21.lean", -- 1821412
   "Atoms7/S2N2/C0/S22.lean", -- 1775836
   "Atoms7/S2N2/C0/S32.lean", -- 1857680
   "Atoms7/S2N2/C0/S41.lean", -- 1831012
   "Atoms7/S4N1/C0/S12.lean", -- 1746440
   "Atoms7/S4N1/C0/S14.lean", -- 1771592
   "Atoms7/S4N1/C0/S160.lean", -- 1814384
   "Atoms7/S4N1/C0/S162.lean", -- 1796420
   "Atoms7/S4N1/C0/S164.lean", -- 1826956
   "Atoms7/S4N1/C0/S172.lean", -- 1777824
   "Atoms7/S4N1/C0/S178.lean", -- 1803248
   "Atoms7/S4N1/C0/S179.lean", -- 1820800
   "Atoms7/S4N1/C0/S189.lean", -- 1783280
   "Atoms7/S4N1/C0/S230.lean", -- 1826536
   "Atoms7/S4N1/C0/S231.lean", -- 1810768
   "Atoms7/S4N1/C0/S232.lean", -- 1768568
   "Atoms7/S4N1/C0/S236.lean", -- 1818056
   "Atoms7/S4N1/C0/S238.lean", -- 1795956
   "Atoms7/S4N1/C0/S248.lean", -- 1831904
   "Atoms7/S6N0/C0/S24.lean", -- 1809124
   "Atoms7/S6N0/C0/S26.lean", -- 1799236
   "Atoms7/S6N0/C0/S30.lean", -- 1768160
   "Atoms7/S6N0/C0/S31.lean", -- 1868828
   "Atoms7/S6N0/C0/S46.lean", -- 1924360
   "Atoms7/S6N0/C0/S50.lean", -- 1828416
   "Atoms7/S6N0/C0/S55.lean", -- 1745592
   "Atoms7/S6N0/C0/S61.lean", -- 1747920
   "Atoms7/S6N0/C0/S70.lean", -- 1775524
   "Atoms7/S6N0/C0/S90.lean", -- 1755236
   "Atoms7/S6N0/C0/S98.lean", -- 1780908
   "Atoms7/S6N0/C0/S101.lean", -- 1777072
   "Atoms7/S6N0/C0/S106.lean", -- 1812148
   "Atoms7/S6N0/C0/S108.lean", -- 1802756
   "Atoms7/S6N0/C0/S109.lean", -- 1889864
   "Atoms7/S6N0/C0/S110.lean", -- 1789428
   "Atoms7/S6N0/C0/S124.lean", -- 1780308
   "Atoms7/S6N0/C0/S126.lean", -- 1767148
   "Atoms7/S6N0/C0/S133.lean", -- 1779712
   "Atoms7/S6N0/C0/S134.lean", -- 1804180
   "Atoms7/S6N0/C0/S135.lean", -- 1851664
   "Atoms7/S6N0/C0/S136.lean", -- 1834348
   "Atoms7/S6N0/C0/S139.lean", -- 1801024
   "Atoms7/S6N0/C0/S141.lean", -- 1796544
   "Atoms7/S6N0/C0/S143.lean", -- 1770556
   "Atoms7/S6N0/C0/S146.lean", -- 1816352
   "Atoms7/S6N0/C0/S147.lean", -- 1823808
   "Atoms7/S6N0/C0/S151.lean", -- 1762076
   "Atoms7/S6N0/C0/S154.lean", -- 1748616
   "Atoms7/S6N0/C0/S163.lean", -- 1866552
   "Atoms7/S6N0/C0/S166.lean", -- 1855600
   "Atoms7/S6N0/C0/S169.lean", -- 1769992
   "Atoms7/S6N0/C0/S170.lean", -- 1874432
   "Atoms7/S6N0/C0/S171.lean", -- 1769668
   "Atoms7/S6N0/C0/S172.lean", -- 1785600
   "Atoms7/S6N0/C0/S180.lean", -- 1850944
   "Atoms7/S6N0/C0/S205.lean", -- 1779720
   "Atoms7/S6N0/C0/S207.lean", -- 1781212
   "Atoms7/S6N0/C0/S212.lean", -- 1773968
   "Atoms7/S6N0/C0/S213.lean", -- 1836080
   "Atoms7/S6N0/C0/S215.lean", -- 1803888
   "Atoms7/S6N0/C0/S223.lean", -- 1750064
   "Atoms7/S6N0/C0/S225.lean", -- 1808344
   "Atoms7/S6N0/C0/S226.lean", -- 1802492
   "Atoms7/S6N0/C0/S227.lean", -- 1790928
   "Atoms7/S6N0/C0/S228.lean", -- 1784708
   "Atoms7/S6N0/C0/S232.lean", -- 1810540
   "Atoms7/S6N0/C0/S241.lean", -- 1742952
   "Atoms7/S6N0/C0/S244.lean", -- 1762224
   "Atoms7/S6N0/C0/S245.lean", -- 1896088
   "Atoms7/S6N0/C0/S247.lean", -- 1746520
   "Atoms7/S6N0/C0/S259.lean", -- 1766472
   "Atoms7/S6N0/C0/S260.lean", -- 1759472
   "Atoms7/S6N0/C0/S266.lean", -- 1774200
   "Atoms7/S6N0/C0/S267.lean", -- 1743052
   "Atoms7/S6N0/C0/S272.lean", -- 1775628
   "Atoms7/S6N0/C0/S275.lean", -- 1794320
   "Atoms7/S6N0/C0/S279.lean", -- 1825392
   "Atoms7/S6N0/C0/S287.lean", -- 1789956
   "Atoms7/S6N0/C0/S289.lean", -- 1809912
   "Atoms7/S6N0/C0/S292.lean", -- 1791484
   "Atoms7/S6N0/C0/S293.lean", -- 1785444
   "Atoms7/S6N0/C0/S294.lean", -- 1805336
   "Atoms7/S6N0/C0/S297.lean", -- 1784580
   "Atoms7/S6N0/C0/S299.lean", -- 1766340
   "Atoms7/S6N0/C0/S301.lean", -- 1745996
   "Atoms7/S6N0/C0/S302.lean", -- 1862032
   "Atoms7/S6N0/C0/S316.lean", -- 1776308
   "Atoms7/S6N0/C0/S317.lean", -- 1827356
   "Atoms7/S6N0/C0/S319.lean", -- 1751564
   "Atoms7/S6N0/C0/S326.lean", -- 1821320
   "Atoms7/S6N0/C0/S327.lean", -- 1788024
   "Atoms7/S6N0/C0/S328.lean", -- 1771744
   "Atoms7/S6N0/C0/S336.lean", -- 1841604
   "Atoms7/S6N0/C0/S338.lean", -- 1769248
   "Atoms7/S6N0/C0/S339.lean", -- 1850396
   "Atoms7/S6N0/C0/S340.lean", -- 1769816
   "Atoms7/S6N0/C0/S342.lean", -- 1827800
   "Atoms7/S6N0/C0/S343.lean", -- 1788844
   "Atoms7/S6N0/C0/S344.lean", -- 1795100
   "Atoms7/S6N0/C0/S350.lean", -- 1784316
   "Atoms7/S6N0/C0/S353.lean", -- 1760644
   "Atoms7/S6N0/C0/S357.lean", -- 1778484
   "Atoms7/S6N0/C0/S358.lean", -- 1896548
   "Atoms7/S6N0/C0/S359.lean", -- 1814764
   "Atoms7/S6N0/C0/S360.lean", -- 1752832
   "Atoms7/S6N0/C0/S362.lean", -- 1806464
   "Atoms7/S6N0/C0/S363.lean", -- 1810504
   "Atoms7/S6N0/C0/S364.lean", -- 1788616
   "Atoms7/S6N0/C0/S365.lean", -- 1795628
   "Atoms7/S6N0/C0/S366.lean", -- 1807184
   "Atoms7/S6N0/C0/S367.lean", -- 1755520
   "Atoms7/S6N0/C0/S369.lean", -- 1747312
   "Atoms7/S6N0/C0/S374.lean", -- 1783280
   "Atoms7/S6N0/C0/S377.lean", -- 1806212
   "Atoms7/S6N0/C0/S378.lean", -- 1745420
   "Atoms7/S6N0/C0/S380.lean", -- 1827536
   "Atoms7/S6N0/C0/S381.lean", -- 1793792
   "Atoms7/S6N0/C0/S386.lean", -- 1849144
   "Atoms7/S6N0/C0/S387.lean", -- 1814144
   "Atoms7/S6N0/C0/S388.lean", -- 1783516
   "Atoms7/S6N0/C0/S393.lean", -- 1750768
   "Atoms7/S6N0/C0/S398.lean", -- 1746424
   "Atoms7/S6N0/C0/S399.lean", -- 1764132
   "Atoms7/S6N0/C0/S401.lean", -- 1746416
   "Atoms7/S6N0/C0/S403.lean", -- 1766012
   "Atoms7/S6N0/C0/S404.lean", -- 1745668
   "Atoms7/S6N0/C0/S408.lean", -- 1861432
   "Atoms7/S6N0/C0/S409.lean", -- 1813448
   "Atoms7/S6N0/C0/S415.lean", -- 1855016
   "Atoms7/S6N0/C0/S417.lean", -- 1854208
   "Atoms7/S6N0/C0/S418.lean", -- 1818440
   "Atoms7/S6N0/C0/S419.lean", -- 1946060
   "Atoms7/S6N0/C0/S422.lean", -- 1808256
   "Atoms7/S6N0/C0/S431.lean", -- 1771536
   "Atoms7/S6N0/C0/S432.lean", -- 1801828
   "Atoms7/S6N0/C0/S433.lean", -- 1837796
   "Atoms7/S6N0/C0/S435.lean", -- 1850464
   "Atoms7/S6N0/C0/S436.lean", -- 1851452
   "Atoms7/S6N0/C0/S438.lean", -- 1842968
   "Atoms7/S6N0/C0/S440.lean", -- 1856592
   "Atoms7/S6N0/C0/S442.lean", -- 1835420
   "Atoms7/S6N0/C0/S444.lean", -- 1785768
   "Atoms7/S6N0/C0/S445.lean", -- 1766308
   "Atoms7/S6N0/C0/S447.lean", -- 1855236
   "Atoms7/S6N0/C0/S451.lean", -- 1847312
   "Atoms7/S6N0/C0/S459.lean", -- 1782392
   "Atoms7/S6N0/C0/S460.lean", -- 1823408
   "Atoms7/S6N0/C0/S461.lean", -- 1821220
   "Atoms7/S6N0/C0/S462.lean", -- 1808468
   "Atoms7/S6N0/C0/S465.lean", -- 1847332
   "Atoms7/S6N0/C0/S466.lean", -- 1821864
   "Atoms7/S6N0/C0/S467.lean", -- 1814936
   "Atoms7/S6N0/C0/S469.lean", -- 1771952
   "Atoms7/S6N0/C0/S470.lean", -- 1811708
   "Atoms7/S6N0/C0/S471.lean", -- 1812088
   "Atoms7/S6N0/C0/S473.lean", -- 1746652
   "Atoms7/S6N0/C0/S474.lean", -- 1801556
   "Atoms7/S6N0/C0/S475.lean", -- 1811864
   "Atoms7/S6N0/C0/S480.lean", -- 1813312
   "Atoms7/S6N0/C0/S489.lean", -- 1837108
   "Atoms7/S6N0/C0/S490.lean", -- 1796000
   "Atoms7/S6N0/C0/S492.lean", -- 1843724
   "Atoms7/S6N0/C0/S495.lean", -- 1850760
   "Atoms7/S6N0/C0/S496.lean", -- 1856216
   "Atoms7/S6N0/C0/S498.lean", -- 1869464
   "Atoms7/S6N0/C0/S503.lean", -- 1777448
   "Atoms7/S6N0/C0/S504.lean", -- 1792628
   "Atoms7/S6N0/C0/S505.lean", -- 1802684
   "Atoms7/S6N0/C0/S506.lean", -- 1856176
   "Atoms7/S6N0/C0/S516.lean", -- 1802608
   "Atoms7/S6N0/C0/S517.lean", -- 1804748
   "Atoms7/S6N0/C0/S518.lean", -- 1864312
   "Atoms7/S6N0/C0/S520.lean", -- 1866600
   "Atoms7/S6N0/C0/S522.lean", -- 1862456
   "Atoms7/S6N0/C0/S525.lean", -- 1867840
   "Atoms7/S6N0/C0/S527.lean", -- 1834584
   "Atoms7/S6N0/C0/S531.lean", -- 1790984
   "Atoms7/S6N0/C0/S539.lean", -- 1875260
   "Atoms7/S6N0/C0/S540.lean", -- 1813460
   "Atoms7/S6N0/C0/S541.lean", -- 1820428
   "Atoms7/S6N0/C0/S542.lean", -- 1885648
   "Atoms7/S6N0/C0/S543.lean", -- 1823300
   "Atoms7/S6N0/C0/S544.lean", -- 1806948
   "Atoms7/S6N0/C0/S545.lean", -- 1841748
   "Atoms7/S6N0/C0/S546.lean", -- 1844428
   "Atoms7/S6N0/C0/S547.lean", -- 1829336
   "Atoms7/S6N0/C0/S548.lean", -- 1814668
   "Atoms7/S6N0/C0/S549.lean", -- 1747368
   "Atoms7/S6N0/C0/S550.lean", -- 1896928
   "Atoms7/S6N0/C0/S551.lean", -- 1843556
   "Atoms7/S6N0/C0/S552.lean", -- 1756860
   "Atoms7/S6N0/C0/S553.lean", -- 1830848
   "Atoms7/S6N0/C0/S554.lean", -- 1816832
   "Atoms7/S6N0/C0/S555.lean", -- 1760804
   "Atoms7/S6N0/C0/S560.lean", -- 1812772
   "Atoms7/S6N0/C0/S561.lean", -- 1809852
   "Atoms7/S6N0/C0/S565.lean", -- 1790348
   "Atoms7/S6N0/C0/S566.lean", -- 1773468
   "Atoms7/S6N0/C0/S567.lean", -- 1859224
   "Atoms7/S6N0/C0/S570.lean", -- 1836020
   "Atoms7/S6N0/C0/S571.lean", -- 1796860
   "Atoms7/S6N0/C0/S576.lean", -- 1752288
   "Atoms7/S6N0/C0/S581.lean", -- 1850484
   "Atoms7/S6N0/C0/S582.lean", -- 1788624
   "Atoms7/S6N0/C0/S589.lean", -- 1752820
   "Atoms7/S6N0/C0/S591.lean", -- 1936168
   "Atoms7/S6N0/C0/S592.lean", -- 1832572
   "Atoms7/S6N0/C0/S597.lean", -- 1829312
   "Atoms7/S6N0/C0/S612.lean", -- 1854152
   "Atoms7/S6N0/C0/S613.lean", -- 1859320
   "Atoms7/S6N0/C0/S617.lean", -- 1772112
   "Atoms7/S6N0/C0/S619.lean", -- 1807976
   "Atoms7/S6N0/C0/S620.lean", -- 1774668
   "Atoms7/S6N0/C0/S621.lean", -- 1797588
   "Atoms7/S6N0/C0/S626.lean", -- 1770500
   "Atoms7/S6N0/C0/S627.lean", -- 1810512
   "Atoms7/S6N0/C0/S630.lean", -- 1777064
   "Atoms7/S6N0/C0/S631.lean", -- 1811032
   "Atoms7/S6N0/C0/S632.lean", -- 1836228
   "Atoms7/S6N0/C0/S633.lean", -- 1777468
   "Atoms7/S6N0/C0/S641.lean", -- 1848248
   "Atoms7/S6N0/C0/S642.lean", -- 1780936
   "Atoms7/S6N0/C0/S643.lean", -- 1808896
   "Atoms7/S6N0/C0/S649.lean", -- 1863432
   "Atoms7/S6N0/C0/S650.lean", -- 1821916
   "Atoms7/S6N0/C0/S652.lean", -- 1810176
   "Atoms7/S6N0/C0/S661.lean", -- 1774972
   "Atoms7/S6N0/C0/S662.lean", -- 1782080
   "Atoms7/S6N0/C0/S664.lean", -- 1836136
   "Atoms7/S6N0/C0/S667.lean", -- 1764220
   "Atoms7/S6N0/C0/S668.lean", -- 1854576
   "Atoms7/S6N0/C0/S669.lean", -- 1782240
   "Atoms7/S6N0/C0/S673.lean", -- 1883916
   "Atoms7/S6N0/C0/S674.lean", -- 1842680
   "Atoms7/S6N0/C0/S675.lean", -- 1818316
   "Atoms7/S6N0/C0/S683.lean", -- 1838900
   "Atoms7/S6N0/C0/S684.lean", -- 1787080
   "Atoms7/S6N0/C0/S685.lean", -- 1807184
   "Atoms7/S6N0/C0/S686.lean", -- 1895800
   "Atoms7/S6N0/C0/S690.lean", -- 1747228
   "Atoms7/S6N0/C0/S691.lean", -- 1850020
   "Atoms7/S6N0/C0/S695.lean", -- 1816760
   "Atoms7/S6N0/C0/S701.lean", -- 1755532
   "Atoms7/S6N0/C0/S710.lean", -- 1766312
   "Atoms7/S6N0/C0/S714.lean", -- 1803180
   "Atoms7/S6N0/C0/S717.lean", -- 1860336
   "Atoms7/S6N0/C0/S719.lean", -- 1861048
   "Atoms7/S6N0/C0/S720.lean", -- 1813752
   "Atoms7/S6N0/C0/S722.lean", -- 1918780
   "Atoms7/S6N0/C0/S723.lean", -- 1797316
   "Atoms7/S6N0/C0/S736.lean", -- 1798800
   "Atoms7/S6N0/C0/S737.lean", -- 1840496
   "Atoms7/S6N0/C0/S738.lean", -- 1770868
   "Atoms7/S6N0/C0/S746.lean", -- 1844980
   "Atoms7/S6N0/C0/S747.lean", -- 1767436
   "Atoms7/S6N0/C0/S748.lean", -- 1806200
   "Atoms7/S6N0/C0/S749.lean", -- 1802056
   "Atoms7/S6N0/C0/S759.lean", -- 1924288
   "Atoms7/S6N0/C0/S760.lean", -- 1810608
   "Atoms7/S6N0/C0/S762.lean", -- 1814252
   "Atoms7/S6N0/C0/S765.lean", -- 1839920
   "Atoms7/S6N0/C0/S771.lean", -- 1821920
   "Atoms7/S6N0/C0/S774.lean", -- 1855448
   "Atoms7/S6N0/C0/S775.lean", -- 1816672
   "Atoms7/S6N0/C0/S776.lean", -- 1796388
   "Atoms7/S6N0/C0/S778.lean", -- 1798968
   "Atoms7/S6N0/C0/S779.lean", -- 1802236
   "Atoms7/S6N0/C0/S780.lean", -- 1838384
   "Atoms7/S6N0/C0/S781.lean", -- 1804360
   "Atoms7/S6N0/C0/S782.lean", -- 1830176
   "Atoms7/S6N0/C0/S783.lean", -- 1833524
   "Atoms7/S6N0/C0/S784.lean", -- 1834744
   "Atoms7/S6N0/C0/S785.lean", -- 1831092
   "Atoms7/S6N0/C0/S786.lean", -- 1781664
   "Atoms7/S6N0/C0/S788.lean", -- 1818920
   "Atoms7/S6N0/C0/S790.lean", -- 1785372
   "Atoms7/S6N0/C0/S792.lean", -- 1751348
   "Atoms7/S6N0/C0/S793.lean", -- 1808420
   "Atoms7/S6N0/C0/S794.lean", -- 1815140
   "Atoms7/S6N0/C0/S795.lean", -- 1809260
   "Atoms7/S6N0/C0/S797.lean", -- 1754036
   "Atoms7/S6N0/C0/S798.lean", -- 1793928
   "Atoms7/S6N0/C1/S0.lean"] -- 1814136

end RACert
