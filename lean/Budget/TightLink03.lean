import Budget.TightLink02

namespace HHW.Budget.Joint.TightProof

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c1800 : goal 26 67093480 7 14 3 3 4 [640, 264, 192, 56] :=
  @splitRule 26 67093480 7 13 3 3 4 [640, 264, 192, 56] 49152 (by decide +kernel) p1125 c1799

theorem c1801 : goal 26 66993128 7 9 2 1 4 [524544, 4160, 264192, 131104, 14336, 640, 264, 192, 56] :=
  @splitRule 26 66993128 7 8 2 1 4 [524544, 4160, 264192, 131104, 14336, 640, 264, 192, 56] 8704 (by decide +kernel) p1132 p1133

theorem c1802 : goal 26 66993128 7 10 2 2 4 [4160, 264192, 131104, 14336, 640, 264, 192, 56] :=
  @splitRule 26 66993128 7 9 2 2 4 [4160, 264192, 131104, 14336, 640, 264, 192, 56] 524544 (by decide +kernel) p1131 (expand (k' := 2) (z' := 2) (w' := 4) c1801 (by decide) (by decide) (by decide))

theorem c1803 : goal 26 66993128 7 11 3 3 4 [264192, 131104, 14336, 640, 264, 192, 56] :=
  @splitRule 26 66993128 7 10 3 3 4 [264192, 131104, 14336, 640, 264, 192, 56] 4160 (by decide +kernel) p1130 (expand (k' := 3) (z' := 3) (w' := 4) c1802 (by decide) (by decide) (by decide))

theorem c1804 : goal 26 66993128 7 12 3 3 4 [131104, 14336, 640, 264, 192, 56] :=
  @splitRule 26 66993128 7 11 3 3 4 [131104, 14336, 640, 264, 192, 56] 264192 (by decide +kernel) p1129 c1803

theorem c1805 : goal 26 66993128 7 13 3 3 4 [14336, 640, 264, 192, 56] :=
  @splitRule 26 66993128 7 12 3 3 4 [14336, 640, 264, 192, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1128 (by decide) (by decide) (by decide)) c1804

theorem c1806 : goal 26 66714560 6 10 2 1 4 [526336, 320, 114688, 14336, 640, 192] :=
  @splitRule 26 66714560 6 9 2 1 4 [526336, 320, 114688, 14336, 640, 192] 1064960 (by decide +kernel) p1136 p1137

theorem c1807 : goal 26 66714560 6 11 2 1 4 [320, 114688, 14336, 640, 192] :=
  @splitRule 26 66714560 6 10 2 1 4 [320, 114688, 14336, 640, 192] 526336 (by decide +kernel) p1135 c1806

theorem c1808 : goal 26 66714560 6 12 2 2 4 [114688, 14336, 640, 192] :=
  @splitRule 26 66714560 6 11 2 2 4 [114688, 14336, 640, 192] 320 (by decide +kernel) p1134 (expand (k' := 2) (z' := 2) (w' := 4) c1807 (by decide) (by decide) (by decide))

theorem c1809 : goal 26 66714568 7 12 2 2 4 [114688, 14336, 640, 264, 192, 56] :=
  @pinRule 26 66714568 6 12 2 2 4 [114688, 14336, 640, 264, 192, 56] 3 rfl c1808

theorem c1810 : goal 26 65403880 7 10 2 2 4 [2097408, 393248, 114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 65403880 7 9 2 2 4 [2097408, 393248, 114688, 14336, 640, 264, 192, 56] 262208 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1139 (by decide) (by decide) (by decide)) p1140

theorem c1811 : goal 26 65403880 7 11 2 2 4 [393248, 114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 65403880 7 10 2 2 4 [393248, 114688, 14336, 640, 264, 192, 56] 2097408 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1138 (by decide) (by decide) (by decide)) c1810

theorem c1812 : goal 26 67101480 5 9 3 3 4 [1703936, 393248, 114688, 264, 56] :=
  @splitRule 26 67101480 5 8 3 3 4 [1703936, 393248, 114688, 264, 56] 262400 (by decide +kernel) p1141 (expand (k' := 3) (z' := 3) (w' := 4) p1142 (by decide) (by decide) (by decide))

theorem c1813 : goal 26 67105576 6 10 3 3 4 [1703936, 393248, 114688, 14336, 264, 56] :=
  @pairRule 26 67105576 5 9 3 3 4 [1703936, 393248, 114688, 14336, 264, 56] 12 13 (by decide) rfl c1812

theorem c1814 : goal 26 67105704 7 10 3 3 4 [1703936, 393248, 114688, 14336, 640, 264, 192, 56] :=
  @pinRule 26 67105704 6 10 3 3 4 [1703936, 393248, 114688, 14336, 640, 264, 192, 56] 7 rfl c1813

theorem c1815 : goal 26 67107816 7 9 3 2 4 [20480, 2112, 1703936, 393248, 114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 67107816 7 8 3 2 4 [20480, 2112, 1703936, 393248, 114688, 14336, 640, 264, 192, 56] 262176 (by decide +kernel) p1144 p1145

theorem c1816 : goal 26 67107816 7 10 3 3 4 [2112, 1703936, 393248, 114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 67107816 7 9 3 3 4 [2112, 1703936, 393248, 114688, 14336, 640, 264, 192, 56] 20480 (by decide +kernel) p1143 (expand (k' := 3) (z' := 3) (w' := 4) c1815 (by decide) (by decide) (by decide))

theorem c1817 : goal 26 67107816 7 11 3 3 4 [1703936, 393248, 114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 67107816 7 10 3 3 4 [1703936, 393248, 114688, 14336, 640, 264, 192, 56] 2112 (by decide +kernel) c1814 c1816

theorem c1818 : goal 26 67107816 7 12 4 4 4 [393248, 114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 67107816 7 11 4 4 4 [393248, 114688, 14336, 640, 264, 192, 56] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c1811 (by decide) (by decide) (by decide)) c1817

theorem c1819 : goal 26 67107816 7 13 5 5 4 [114688, 14336, 640, 264, 192, 56] :=
  @splitRule 26 67107816 7 12 5 5 4 [114688, 14336, 640, 264, 192, 56] 393248 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c1809 (by decide) (by decide) (by decide)) c1818

theorem c1820 : goal 26 67107816 7 14 6 6 4 [14336, 640, 264, 192, 56] :=
  @splitRule 26 67107816 7 13 6 6 4 [14336, 640, 264, 192, 56] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c1805 (by decide) (by decide) (by decide)) c1819

theorem c1821 : goal 26 67107816 7 15 7 7 4 [640, 264, 192, 56] :=
  @splitRule 26 67107816 7 14 7 7 4 [640, 264, 192, 56] 14336 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c1800 (by decide) (by decide) (by decide)) c1820

theorem c1822 : goal 26 67107817 8 15 7 7 4 [640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67107817 7 15 7 7 4 [640, 264, 192, 65, 56, 7] 0 rfl c1821

theorem c1823 : goal 26 67077485 7 10 3 3 4 [132096, 65600, 32800, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67077485 7 9 3 3 4 [132096, 65600, 32800, 1028, 264, 65, 56, 7] 327680 (by decide +kernel) p1149 (expand (k' := 3) (z' := 3) (w' := 4) p1150 (by decide) (by decide) (by decide))

theorem c1824 : goal 26 67077485 7 11 3 3 4 [65600, 32800, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67077485 7 10 3 3 4 [65600, 32800, 1028, 264, 65, 56, 7] 132096 (by decide +kernel) p1148 c1823

theorem c1825 : goal 26 67077485 7 12 3 3 4 [32800, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67077485 7 11 3 3 4 [32800, 1028, 264, 65, 56, 7] 65600 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1147 (by decide) (by decide) (by decide)) c1824

theorem c1826 : goal 26 67077485 7 13 3 3 4 [1028, 264, 65, 56, 7] :=
  @splitRule 26 67077485 7 12 3 3 4 [1028, 264, 65, 56, 7] 32800 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1146 (by decide) (by decide) (by decide)) c1825

theorem c1827 : goal 26 67061101 6 9 3 2 4 [262208, 212992, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67061101 6 8 3 2 4 [262208, 212992, 1028, 264, 65, 56, 7] 1573888 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1153 (by decide) (by decide) (by decide)) p1154

theorem c1828 : goal 26 67061101 6 10 3 2 4 [212992, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67061101 6 9 3 2 4 [212992, 1028, 264, 65, 56, 7] 262208 (by decide +kernel) p1152 c1827

theorem c1829 : goal 26 67061101 6 11 4 3 4 [1028, 264, 65, 56, 7] :=
  @splitRule 26 67061101 6 10 4 3 4 [1028, 264, 65, 56, 7] 212992 (by decide +kernel) p1151 c1828

theorem c1830 : goal 26 67069293 7 12 4 3 4 [28672, 1028, 264, 65, 56, 7] :=
  @pairRule 26 67069293 6 11 4 3 4 [28672, 1028, 264, 65, 56, 7] 13 14 (by decide) rfl c1829

theorem c1831 : goal 26 67097925 6 9 3 2 4 [262208, 196864, 36864, 28672, 1028, 65, 7] :=
  @splitRule 26 67097925 6 8 3 2 4 [262208, 196864, 36864, 28672, 1028, 65, 7] 1573888 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1157 (by decide) (by decide) (by decide)) p1158

theorem c1832 : goal 26 67097925 6 10 3 2 4 [196864, 36864, 28672, 1028, 65, 7] :=
  @splitRule 26 67097925 6 9 3 2 4 [196864, 36864, 28672, 1028, 65, 7] 262208 (by decide +kernel) p1156 c1831

theorem c1833 : goal 26 67097925 6 11 4 3 4 [36864, 28672, 1028, 65, 7] :=
  @splitRule 26 67097925 6 10 4 3 4 [36864, 28672, 1028, 65, 7] 196864 (by decide +kernel) p1155 c1832

theorem c1834 : goal 26 67097933 7 11 4 3 4 [36864, 28672, 1028, 264, 65, 56, 7] :=
  @pinRule 26 67097933 6 11 4 3 4 [36864, 28672, 1028, 264, 65, 56, 7] 3 rfl c1833

theorem c1835 : goal 26 67106157 7 9 3 2 4 [393472, 65600, 8224, 36864, 28672, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67106157 7 8 3 2 4 [393472, 65600, 8224, 36864, 28672, 1028, 264, 65, 56, 7] 33792 (by decide +kernel) p1161 (expand (k' := 3) (z' := 2) (w' := 4) p1162 (by decide) (by decide) (by decide))

theorem c1836 : goal 26 67106157 7 10 4 3 4 [65600, 8224, 36864, 28672, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67106157 7 9 4 3 4 [65600, 8224, 36864, 28672, 1028, 264, 65, 56, 7] 393472 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1160 (by decide) (by decide) (by decide)) c1835

theorem c1837 : goal 26 67106157 7 11 4 3 4 [8224, 36864, 28672, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67106157 7 10 4 3 4 [8224, 36864, 28672, 1028, 264, 65, 56, 7] 65600 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1159 (by decide) (by decide) (by decide)) c1836

theorem c1838 : goal 26 67106157 7 12 4 3 4 [36864, 28672, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67106157 7 11 4 3 4 [36864, 28672, 1028, 264, 65, 56, 7] 8224 (by decide +kernel) c1834 c1837

theorem c1839 : goal 26 67106157 7 13 4 3 4 [28672, 1028, 264, 65, 56, 7] :=
  @splitRule 26 67106157 7 12 4 3 4 [28672, 1028, 264, 65, 56, 7] 36864 (by decide +kernel) c1830 c1838

theorem c1840 : goal 26 67106157 7 14 5 4 4 [1028, 264, 65, 56, 7] :=
  @splitRule 26 67106157 7 13 5 4 4 [1028, 264, 65, 56, 7] 28672 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1826 (by decide) (by decide) (by decide)) c1839

theorem c1841 : goal 26 67106285 8 14 5 4 4 [1028, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67106285 7 14 5 4 4 [1028, 640, 264, 192, 65, 56, 7] 7 rfl c1840

theorem c1842 : goal 26 67103616 5 10 4 3 4 [33024, 24832, 2560, 640] :=
  @splitRule 26 67103616 5 9 4 3 4 [33024, 24832, 2560, 640] 8320 (by decide +kernel) p1165 (expand (k' := 4) (z' := 3) (w' := 4) p1166 (by decide) (by decide) (by decide))

theorem c1843 : goal 26 67103616 5 11 4 3 4 [24832, 2560, 640] :=
  @splitRule 26 67103616 5 10 4 3 4 [24832, 2560, 640] 33024 (by decide +kernel) p1164 c1842

theorem c1844 : goal 26 67103616 5 12 5 4 4 [2560, 640] :=
  @splitRule 26 67103616 5 11 5 4 4 [2560, 640] 24832 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1163 (by decide) (by decide) (by decide)) c1843

theorem c1845 : goal 26 67103624 6 12 5 4 4 [2560, 640, 264, 56] :=
  @pinRule 26 67103624 5 12 5 4 4 [2560, 640, 264, 56] 3 rfl c1844

theorem c1846 : goal 26 67083560 5 9 3 3 4 [394240, 100352, 5152, 264, 56] :=
  @splitRule 26 67083560 5 8 3 3 4 [394240, 100352, 5152, 264, 56] 4352 (by decide +kernel) p1169 (expand (k' := 3) (z' := 3) (w' := 4) p1170 (by decide) (by decide) (by decide))

theorem c1847 : goal 26 67083560 5 10 4 4 4 [100352, 5152, 264, 56] :=
  @splitRule 26 67083560 5 9 4 4 4 [100352, 5152, 264, 56] 394240 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1168 (by decide) (by decide) (by decide)) c1846

theorem c1848 : goal 26 67083560 5 11 5 5 4 [5152, 264, 56] :=
  @splitRule 26 67083560 5 10 5 5 4 [5152, 264, 56] 100352 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) p1167 (by decide) (by decide) (by decide)) c1847

theorem c1849 : goal 26 67084072 6 11 5 5 4 [5152, 2560, 640, 264, 56] :=
  @pinRule 26 67084072 5 11 5 5 4 [5152, 2560, 640, 264, 56] 9 rfl c1848

theorem c1850 : goal 26 67010208 5 9 3 3 4 [401408, 24704, 5152, 2560, 640] :=
  @splitRule 26 67010208 5 8 3 3 4 [401408, 24704, 5152, 2560, 640] 18432 (by decide +kernel) p1172 (expand (k' := 3) (z' := 3) (w' := 4) p1173 (by decide) (by decide) (by decide))

theorem c1851 : goal 26 67010208 5 10 4 4 4 [24704, 5152, 2560, 640] :=
  @splitRule 26 67010208 5 9 4 4 4 [24704, 5152, 2560, 640] 401408 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1171 (by decide) (by decide) (by decide)) c1850

theorem c1852 : goal 26 67010216 6 10 4 4 4 [24704, 5152, 2560, 640, 264, 56] :=
  @pinRule 26 67010216 5 10 4 4 4 [24704, 5152, 2560, 640, 264, 56] 3 rfl c1851

theorem c1853 : goal 26 67105192 5 9 4 3 4 [98560, 24704, 5152, 264, 56] :=
  @splitRule 26 67105192 5 8 4 3 4 [98560, 24704, 5152, 264, 56] 397312 (by decide +kernel) p1174 (expand (k' := 3) (z' := 2) (w' := 4) p1175 (by decide) (by decide) (by decide))

theorem c1854 : goal 26 67105704 6 9 4 3 4 [98560, 24704, 5152, 2560, 640, 264, 56] :=
  @pinRule 26 67105704 5 9 4 3 4 [98560, 24704, 5152, 2560, 640, 264, 56] 9 rfl c1853

theorem c1855 : goal 26 67108776 6 9 4 3 4 [3072, 98560, 24704, 5152, 2560, 640, 264, 56] :=
  @splitRule 26 67108776 6 8 4 3 4 [3072, 98560, 24704, 5152, 2560, 640, 264, 56] 1024 (by decide +kernel) p1176 (expand (k' := 4) (z' := 3) (w' := 4) p1177 (by decide) (by decide) (by decide))

theorem c1856 : goal 26 67108776 6 10 4 3 4 [98560, 24704, 5152, 2560, 640, 264, 56] :=
  @splitRule 26 67108776 6 9 4 3 4 [98560, 24704, 5152, 2560, 640, 264, 56] 3072 (by decide +kernel) c1854 c1855

theorem c1857 : goal 26 67108776 6 11 5 4 4 [24704, 5152, 2560, 640, 264, 56] :=
  @splitRule 26 67108776 6 10 5 4 4 [24704, 5152, 2560, 640, 264, 56] 98560 (by decide +kernel) c1852 c1856

theorem c1858 : goal 26 67108776 6 12 6 5 4 [5152, 2560, 640, 264, 56] :=
  @splitRule 26 67108776 6 11 6 5 4 [5152, 2560, 640, 264, 56] 24704 (by decide +kernel) c1849 c1857

theorem c1859 : goal 26 67108776 6 13 7 6 4 [2560, 640, 264, 56] :=
  @splitRule 26 67108776 6 12 7 6 4 [2560, 640, 264, 56] 5152 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c1845 (by decide) (by decide) (by decide)) c1858

theorem c1860 : goal 26 67108840 7 13 7 6 4 [2560, 640, 264, 192, 65, 56] :=
  @pinRule 26 67108840 6 13 7 6 4 [2560, 640, 264, 192, 65, 56] 6 rfl c1859

theorem c1861 : goal 26 67108844 8 13 7 6 4 [2560, 1028, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67108844 7 13 7 6 4 [2560, 1028, 640, 264, 192, 65, 56, 7] 2 rfl c1860

theorem c1862 : goal 26 67107112 4 9 6 4 4 [30720, 264, 56] :=
  @splitRule 26 67107112 4 8 6 4 4 [30720, 264, 56] 229408 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1179 (by decide) (by decide) (by decide)) p1180

theorem c1863 : goal 26 67107112 4 10 7 5 4 [264, 56] :=
  @splitRule 26 67107112 4 9 7 5 4 [264, 56] 30720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p1178 (by decide) (by decide) (by decide)) c1862

theorem c1864 : goal 26 67107624 5 11 7 5 4 [2560, 264, 56] :=
  @pairRule 26 67107624 4 10 7 5 4 [2560, 264, 56] 9 11 (by decide) rfl c1863

theorem c1865 : goal 26 67107752 6 11 7 5 4 [2560, 640, 264, 192, 56] :=
  @pinRule 26 67107752 5 11 7 5 4 [2560, 640, 264, 192, 56] 7 rfl c1864

theorem c1866 : goal 26 67107712 4 9 6 4 4 [28928, 2560, 640] :=
  @splitRule 26 67107712 4 8 6 4 4 [28928, 2560, 640] 229504 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1182 (by decide) (by decide) (by decide)) p1183

theorem c1867 : goal 26 67107712 4 10 7 5 4 [2560, 640] :=
  @splitRule 26 67107712 4 9 7 5 4 [2560, 640] 28928 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p1181 (by decide) (by decide) (by decide)) c1866

theorem c1868 : goal 26 67107776 5 10 7 5 4 [1088, 2560, 640, 192] :=
  @pinRule 26 67107776 4 10 7 5 4 [1088, 2560, 640, 192] 6 rfl c1867

theorem c1869 : goal 26 67107784 6 10 7 5 4 [1088, 2560, 640, 264, 192, 56] :=
  @pinRule 26 67107784 5 10 7 5 4 [1088, 2560, 640, 264, 192, 56] 3 rfl c1868

theorem c1870 : goal 26 67107776 4 9 6 4 4 [2560, 640, 192] :=
  @splitRule 26 67107776 4 8 6 4 4 [2560, 640, 192] 4416 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1184 (by decide) (by decide) (by decide)) p1185

theorem c1871 : goal 26 67108800 5 9 6 4 4 [1056, 1088, 2560, 640, 192] :=
  @pinRule 26 67108800 4 9 6 4 4 [1056, 1088, 2560, 640, 192] 10 rfl c1870

theorem c1872 : goal 26 67108808 6 9 6 4 4 [1056, 1088, 2560, 640, 264, 192, 56] :=
  @pinRule 26 67108808 5 9 6 4 4 [1056, 1088, 2560, 640, 264, 192, 56] 3 rfl c1871

theorem c1873 : goal 26 67108840 6 10 6 4 4 [1056, 1088, 2560, 640, 264, 192, 56] :=
  @splitRule 26 67108840 6 9 6 4 4 [1056, 1088, 2560, 640, 264, 192, 56] 32 (by decide +kernel) c1872 (expand (k' := 6) (z' := 4) (w' := 4) p1186 (by decide) (by decide) (by decide))

theorem c1874 : goal 26 67108840 6 11 7 5 4 [1088, 2560, 640, 264, 192, 56] :=
  @splitRule 26 67108840 6 10 7 5 4 [1088, 2560, 640, 264, 192, 56] 1056 (by decide +kernel) c1869 (expand (k' := 7) (z' := 5) (w' := 4) c1873 (by decide) (by decide) (by decide))

theorem c1875 : goal 26 67108840 6 12 7 5 4 [2560, 640, 264, 192, 56] :=
  @splitRule 26 67108840 6 11 7 5 4 [2560, 640, 264, 192, 56] 1088 (by decide +kernel) c1865 c1874

theorem c1876 : goal 26 67108844 7 13 7 5 4 [2560, 1028, 640, 264, 192, 56] :=
  @pairRule 26 67108844 6 12 7 5 4 [2560, 1028, 640, 264, 192, 56] 2 10 (by decide) rfl c1875

theorem c1877 : goal 26 67108845 8 13 7 5 4 [1, 2560, 1028, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67108845 7 13 7 5 4 [1, 2560, 1028, 640, 264, 192, 65, 56, 7] 0 rfl c1876

theorem c1878 : goal 26 67108845 8 14 7 6 4 [2560, 1028, 640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108845 8 13 7 6 4 [2560, 1028, 640, 264, 192, 65, 56, 7] 1 (by decide +kernel) c1861 (expand (k' := 7) (z' := 6) (w' := 4) c1877 (by decide) (by decide) (by decide))

theorem c1879 : goal 26 67108845 8 15 7 6 4 [1028, 640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108845 8 14 7 6 4 [1028, 640, 264, 192, 65, 56, 7] 2560 (by decide +kernel) (expand (k' := 7) (z' := 6) (w' := 4) c1841 (by decide) (by decide) (by decide)) c1878

theorem c1880 : goal 26 67108845 8 16 7 7 4 [640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108845 8 15 7 7 4 [640, 264, 192, 65, 56, 7] 1028 (by decide +kernel) c1822 (expand (k' := 7) (z' := 7) (w' := 4) c1879 (by decide) (by decide) (by decide))

theorem c1881 : goal 26 66847103 6 11 3 3 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 66847103 6 10 3 3 4 [18, 264, 65, 56, 7] 64 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1188 (by decide) (by decide) (by decide)) p1189

theorem c1882 : goal 26 66978175 7 12 3 3 4 [393216, 18, 264, 65, 56, 7] :=
  @pairRule 26 66978175 6 11 3 3 4 [393216, 18, 264, 65, 56, 7] 17 18 (by decide) rfl c1881

theorem c1883 : goal 26 66978175 7 13 3 3 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 66978175 7 12 3 3 4 [18, 264, 65, 56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1187 (by decide) (by decide) (by decide)) c1882

theorem c1884 : goal 26 66912639 6 9 3 2 4 [65540, 851968, 18, 264, 65, 56, 7] :=
  @splitRule 26 66912639 6 8 3 2 4 [65540, 851968, 18, 264, 65, 56, 7] 288 (by decide +kernel) p1192 (expand (k' := 3) (z' := 2) (w' := 4) p1193 (by decide) (by decide) (by decide))

theorem c1885 : goal 26 66912639 6 10 3 2 4 [851968, 18, 264, 65, 56, 7] :=
  @splitRule 26 66912639 6 9 3 2 4 [851968, 18, 264, 65, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1191 (by decide) (by decide) (by decide)) c1884

theorem c1886 : goal 26 66912639 6 11 4 3 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 66912639 6 10 4 3 4 [18, 264, 65, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1190 (by decide) (by decide) (by decide)) c1885

theorem c1887 : goal 26 66945407 7 12 4 3 4 [114688, 18, 264, 65, 56, 7] :=
  @pairRule 26 66945407 6 11 4 3 4 [114688, 18, 264, 65, 56, 7] 15 16 (by decide) rfl c1886

theorem c1888 : goal 26 66978175 6 9 3 2 4 [131076, 917504, 18, 264, 65, 56, 7] :=
  @splitRule 26 66978175 6 8 3 2 4 [131076, 917504, 18, 264, 65, 56, 7] 288 (by decide +kernel) p1195 (expand (k' := 3) (z' := 2) (w' := 4) p1196 (by decide) (by decide) (by decide))

theorem c1889 : goal 26 66978175 6 10 3 2 4 [917504, 18, 264, 65, 56, 7] :=
  @splitRule 26 66978175 6 9 3 2 4 [917504, 18, 264, 65, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1194 (by decide) (by decide) (by decide)) c1888

theorem c1890 : goal 26 66978175 6 11 4 3 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 66978175 6 10 4 3 4 [18, 264, 65, 56, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1190 (by decide) (by decide) (by decide)) c1889

theorem c1891 : goal 26 66994559 7 11 4 3 4 [147456, 114688, 18, 264, 65, 56, 7] :=
  @pinRule 26 66994559 6 11 4 3 4 [147456, 114688, 18, 264, 65, 56, 7] 14 rfl c1890

theorem c1892 : goal 26 67043711 5 9 4 3 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 67043711 5 8 4 3 4 [18, 264, 65, 56, 7] 96 (by decide +kernel) p1197 (expand (k' := 4) (z' := 3) (w' := 4) p1198 (by decide) (by decide) (by decide))

theorem c1893 : goal 26 67060095 6 10 4 3 4 [147456, 18, 264, 65, 56, 7] :=
  @pairRule 26 67060095 5 9 4 3 4 [147456, 18, 264, 65, 56, 7] 14 17 (by decide) rfl c1892

theorem c1894 : goal 26 67092863 7 11 4 3 4 [98304, 147456, 114688, 18, 264, 65, 56, 7] :=
  @pairRule 26 67092863 6 10 4 3 4 [98304, 147456, 114688, 18, 264, 65, 56, 7] 15 16 (by decide) rfl c1893

theorem c1895 : goal 26 67092863 7 12 4 3 4 [147456, 114688, 18, 264, 65, 56, 7] :=
  @splitRule 26 67092863 7 11 4 3 4 [147456, 114688, 18, 264, 65, 56, 7] 98304 (by decide +kernel) c1891 c1894

theorem c1896 : goal 26 67092863 7 13 4 3 4 [114688, 18, 264, 65, 56, 7] :=
  @splitRule 26 67092863 7 12 4 3 4 [114688, 18, 264, 65, 56, 7] 147456 (by decide +kernel) c1887 c1895

theorem c1897 : goal 26 67092863 7 14 5 4 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 67092863 7 13 5 4 4 [18, 264, 65, 56, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1883 (by decide) (by decide) (by decide)) c1896

theorem c1898 : goal 26 67043707 6 10 2 2 4 [65600, 18, 264, 65, 56, 7] :=
  @splitRule 26 67043707 6 9 2 2 4 [65600, 18, 264, 65, 56, 7] 196608 (by decide +kernel) p1200 p1201

theorem c1899 : goal 26 67043707 6 11 2 2 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 67043707 6 10 2 2 4 [18, 264, 65, 56, 7] 65600 (by decide +kernel) p1199 c1898

theorem c1900 : goal 26 67084671 6 9 4 2 4 [65538, 288, 40964, 18, 264, 65, 56, 7] :=
  @splitRule 26 67084671 6 8 4 2 4 [65538, 288, 40964, 18, 264, 65, 56, 7] 131080 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p1204 (by decide) (by decide) (by decide)) p1205

theorem c1901 : goal 26 67084671 6 10 4 3 4 [288, 40964, 18, 264, 65, 56, 7] :=
  @splitRule 26 67084671 6 9 4 3 4 [288, 40964, 18, 264, 65, 56, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1203 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c1900 (by decide) (by decide) (by decide))

theorem c1902 : goal 26 67084671 6 11 5 4 4 [40964, 18, 264, 65, 56, 7] :=
  @splitRule 26 67084671 6 10 5 4 4 [40964, 18, 264, 65, 56, 7] 288 (by decide +kernel) p1202 (expand (k' := 5) (z' := 4) (w' := 4) c1901 (by decide) (by decide) (by decide))

theorem c1903 : goal 26 67084671 6 12 6 5 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 67084671 6 11 6 5 4 [18, 264, 65, 56, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1899 (by decide) (by decide) (by decide)) c1902

theorem c1904 : goal 26 67088767 7 13 6 5 4 [14336, 18, 264, 65, 56, 7] :=
  @pairRule 26 67088767 6 12 6 5 4 [14336, 18, 264, 65, 56, 7] 12 13 (by decide) rfl c1903

theorem c1905 : goal 26 67092794 5 11 4 3 4 [18, 264, 56] :=
  @splitRule 26 67092794 5 10 4 3 4 [18, 264, 56] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1206 (by decide) (by decide) (by decide)) p1207

theorem c1906 : goal 26 67094842 6 11 4 3 4 [18432, 14336, 18, 264, 56] :=
  @pinRule 26 67094842 5 11 4 3 4 [18432, 14336, 18, 264, 56] 11 rfl c1905

theorem c1907 : goal 26 67107130 6 12 5 3 4 [18432, 14336, 18, 264, 56] :=
  @splitRule 26 67107130 6 11 5 3 4 [18432, 14336, 18, 264, 56] 12288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c1906 (by decide) (by decide) (by decide)) p1208

theorem c1908 : goal 26 67107131 7 12 5 3 4 [18432, 14336, 18, 264, 65, 56, 7] :=
  @pinRule 26 67107131 6 12 5 3 4 [18432, 14336, 18, 264, 65, 56, 7] 0 rfl c1907

theorem c1909 : goal 26 66978143 6 10 3 3 4 [68, 18, 264, 65, 56, 7] :=
  @splitRule 26 66978143 6 9 3 3 4 [68, 18, 264, 65, 56, 7] 1 (by decide +kernel) p1209 p1210

theorem c1910 : goal 26 67060095 6 9 2 2 4 [131328, 81952, 68, 18, 264, 65, 56, 7] :=
  @splitRule 26 67060095 6 8 2 2 4 [131328, 81952, 68, 18, 264, 65, 56, 7] 16392 (by decide +kernel) p1212 p1213

theorem c1911 : goal 26 67060095 6 10 2 2 4 [81952, 68, 18, 264, 65, 56, 7] :=
  @splitRule 26 67060095 6 9 2 2 4 [81952, 68, 18, 264, 65, 56, 7] 131328 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1211 (by decide) (by decide) (by decide)) c1910

theorem c1912 : goal 26 67060095 6 11 4 3 4 [68, 18, 264, 65, 56, 7] :=
  @splitRule 26 67060095 6 10 4 3 4 [68, 18, 264, 65, 56, 7] 81952 (by decide +kernel) c1909 (expand (k' := 3) (z' := 2) (w' := 4) c1911 (by decide) (by decide) (by decide))

theorem c1913 : goal 26 67062143 7 11 4 3 4 [68, 18432, 14336, 18, 264, 65, 56, 7] :=
  @pinRule 26 67062143 6 11 4 3 4 [68, 18432, 14336, 18, 264, 65, 56, 7] 11 rfl c1912

theorem c1914 : goal 26 67023231 6 10 4 3 4 [45056, 68, 18, 264, 65, 56, 7] :=
  @splitRule 26 67023231 6 9 4 3 4 [45056, 68, 18, 264, 65, 56, 7] 33 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1214 (by decide) (by decide) (by decide)) p1215

theorem c1915 : goal 26 67025279 7 10 4 3 4 [45056, 68, 18432, 14336, 18, 264, 65, 56, 7] :=
  @pinRule 26 67025279 6 10 4 3 4 [45056, 68, 18432, 14336, 18, 264, 65, 56, 7] 11 rfl c1914

theorem c1916 : goal 26 67107199 7 10 4 3 4 [81920, 45056, 68, 18432, 14336, 18, 264, 65, 56, 7] :=
  @splitRule 26 67107199 7 9 4 3 4 [81920, 45056, 68, 18432, 14336, 18, 264, 65, 56, 7] 2049 (by decide +kernel) p1216 (expand (k' := 4) (z' := 3) (w' := 4) p1217 (by decide) (by decide) (by decide))

theorem c1917 : goal 26 67107199 7 11 4 3 4 [45056, 68, 18432, 14336, 18, 264, 65, 56, 7] :=
  @splitRule 26 67107199 7 10 4 3 4 [45056, 68, 18432, 14336, 18, 264, 65, 56, 7] 81920 (by decide +kernel) c1915 c1916

theorem c1918 : goal 26 67107199 7 12 5 4 4 [68, 18432, 14336, 18, 264, 65, 56, 7] :=
  @splitRule 26 67107199 7 11 5 4 4 [68, 18432, 14336, 18, 264, 65, 56, 7] 45056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1913 (by decide) (by decide) (by decide)) c1917

theorem c1919 : goal 26 67107199 7 13 5 4 4 [18432, 14336, 18, 264, 65, 56, 7] :=
  @splitRule 26 67107199 7 12 5 4 4 [18432, 14336, 18, 264, 65, 56, 7] 68 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1908 (by decide) (by decide) (by decide)) c1918

theorem c1920 : goal 26 67107199 7 14 6 5 4 [14336, 18, 264, 65, 56, 7] :=
  @splitRule 26 67107199 7 13 6 5 4 [14336, 18, 264, 65, 56, 7] 18432 (by decide +kernel) c1904 (expand (k' := 6) (z' := 5) (w' := 4) c1919 (by decide) (by decide) (by decide))

theorem c1921 : goal 26 67107199 7 15 7 6 4 [18, 264, 65, 56, 7] :=
  @splitRule 26 67107199 7 14 7 6 4 [18, 264, 65, 56, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c1897 (by decide) (by decide) (by decide)) c1920

theorem c1922 : goal 26 67107327 8 15 7 6 4 [18, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67107327 7 15 7 6 4 [18, 640, 264, 192, 65, 56, 7] 7 rfl c1921

theorem c1923 : goal 26 67100695 5 11 5 4 4 [57344, 18, 7] :=
  @splitRule 26 67100695 5 10 5 4 4 [57344, 18, 7] 73728 (by decide +kernel) p1219 p1220

theorem c1924 : goal 26 67100695 5 12 6 5 4 [18, 7] :=
  @splitRule 26 67100695 5 11 6 5 4 [18, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1218 (by decide) (by decide) (by decide)) c1923

theorem c1925 : goal 26 67100703 6 12 6 5 4 [18, 264, 56, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [18, 264, 56, 7] 3 rfl c1924

theorem c1926 : goal 26 66977823 5 10 2 2 4 [18, 56, 7] :=
  @splitRule 26 66977823 5 9 2 2 4 [18, 56, 7] 131073 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1221 (by decide) (by decide) (by decide)) p1222

theorem c1927 : goal 26 67092511 5 10 5 4 4 [114688, 18, 56, 7] :=
  @splitRule 26 67092511 5 9 5 4 4 [114688, 18, 56, 7] 393217 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1223 (by decide) (by decide) (by decide)) p1224

theorem c1928 : goal 26 67092511 5 11 6 5 4 [18, 56, 7] :=
  @splitRule 26 67092511 5 10 6 5 4 [18, 56, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1926 (by decide) (by decide) (by decide)) c1927

theorem c1929 : goal 26 67092767 6 11 6 5 4 [4352, 18, 264, 56, 7] :=
  @pinRule 26 67092767 5 11 6 5 4 [4352, 18, 264, 56, 7] 8 rfl c1928

theorem c1930 : goal 26 67100695 4 10 6 4 4 [18, 7] :=
  @splitRule 26 67100695 4 9 6 4 4 [18, 7] 57344 (by decide +kernel) p1225 (expand (k' := 5) (z' := 3) (w' := 4) p1226 (by decide) (by decide) (by decide))

theorem c1931 : goal 26 67104791 5 10 6 4 4 [12288, 4352, 18, 7] :=
  @pinRule 26 67104791 4 10 6 4 4 [12288, 4352, 18, 7] 12 rfl c1930

theorem c1932 : goal 26 67104799 6 10 6 4 4 [12288, 4352, 18, 264, 56, 7] :=
  @pinRule 26 67104799 5 10 6 4 4 [12288, 4352, 18, 264, 56, 7] 3 rfl c1931

theorem c1933 : goal 26 67100703 4 9 6 4 4 [18, 56, 7] :=
  @splitRule 26 67100703 4 8 6 4 4 [18, 56, 7] 24577 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1227 (by decide) (by decide) (by decide)) p1228

theorem c1934 : goal 26 67104799 5 10 6 4 4 [12288, 18, 56, 7] :=
  @pairRule 26 67104799 4 9 6 4 4 [12288, 18, 56, 7] 12 13 (by decide) rfl c1933

theorem c1935 : goal 26 67105055 6 10 6 4 4 [256, 12288, 4352, 18, 264, 56, 7] :=
  @pinRule 26 67105055 5 10 6 4 4 [256, 12288, 4352, 18, 264, 56, 7] 8 rfl c1934

theorem c1936 : goal 26 67105055 6 11 6 4 4 [12288, 4352, 18, 264, 56, 7] :=
  @splitRule 26 67105055 6 10 6 4 4 [12288, 4352, 18, 264, 56, 7] 256 (by decide +kernel) c1932 c1935

theorem c1937 : goal 26 67105055 6 12 6 5 4 [4352, 18, 264, 56, 7] :=
  @splitRule 26 67105055 6 11 6 5 4 [4352, 18, 264, 56, 7] 12288 (by decide +kernel) c1929 (expand (k' := 6) (z' := 5) (w' := 4) c1936 (by decide) (by decide) (by decide))

theorem c1938 : goal 26 67105055 6 13 6 5 4 [18, 264, 56, 7] :=
  @splitRule 26 67105055 6 12 6 5 4 [18, 264, 56, 7] 4352 (by decide +kernel) c1925 c1937

theorem c1939 : goal 26 67105119 7 13 6 5 4 [18, 264, 192, 65, 56, 7] :=
  @pinRule 26 67105119 6 13 6 5 4 [18, 264, 192, 65, 56, 7] 6 rfl c1938

theorem c1940 : goal 26 67092567 5 11 4 3 4 [18, 65, 7] :=
  @splitRule 26 67092567 5 10 4 3 4 [18, 65, 7] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1229 (by decide) (by decide) (by decide)) p1230

theorem c1941 : goal 26 67092695 6 11 4 3 4 [2176, 18, 192, 65, 7] :=
  @pinRule 26 67092695 5 11 4 3 4 [2176, 18, 192, 65, 7] 7 rfl c1940

theorem c1942 : goal 26 67102913 5 10 4 3 4 [10240, 2176, 192, 65] :=
  @splitRule 26 67102913 5 9 4 3 4 [10240, 2176, 192, 65] 16385 (by decide +kernel) p1231 (expand (k' := 4) (z' := 3) (w' := 4) p1232 (by decide) (by decide) (by decide))

theorem c1943 : goal 26 67102915 6 10 4 3 4 [10240, 2176, 18, 192, 65, 7] :=
  @pinRule 26 67102915 5 10 4 3 4 [10240, 2176, 18, 192, 65, 7] 1 rfl c1942

theorem c1944 : goal 26 67102935 6 9 4 3 4 [16386, 20, 10240, 2176, 18, 192, 65, 7] :=
  @splitRule 26 67102935 6 8 4 3 4 [16386, 20, 10240, 2176, 18, 192, 65, 7] 4 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1234 (by decide) (by decide) (by decide)) p1235

theorem c1945 : goal 26 67102935 6 10 4 3 4 [20, 10240, 2176, 18, 192, 65, 7] :=
  @splitRule 26 67102935 6 9 4 3 4 [20, 10240, 2176, 18, 192, 65, 7] 16386 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1233 (by decide) (by decide) (by decide)) c1944

theorem c1946 : goal 26 67102935 6 11 4 3 4 [10240, 2176, 18, 192, 65, 7] :=
  @splitRule 26 67102935 6 10 4 3 4 [10240, 2176, 18, 192, 65, 7] 20 (by decide +kernel) c1943 c1945

theorem c1947 : goal 26 67102935 6 12 4 3 4 [2176, 18, 192, 65, 7] :=
  @splitRule 26 67102935 6 11 4 3 4 [2176, 18, 192, 65, 7] 10240 (by decide +kernel) c1941 c1946

theorem c1948 : goal 26 67102943 7 12 4 3 4 [2176, 18, 264, 192, 65, 56, 7] :=
  @pinRule 26 67102943 6 12 4 3 4 [2176, 18, 264, 192, 65, 56, 7] 3 rfl c1947

theorem c1949 : goal 26 67105115 6 11 6 4 4 [4352, 18, 264, 65, 56, 7] :=
  @splitRule 26 67105115 6 10 6 4 4 [4352, 18, 264, 65, 56, 7] 2 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p1236 (by decide) (by decide) (by decide)) p1237

theorem c1950 : goal 26 67105243 7 11 6 4 4 [4352, 2176, 18, 264, 192, 65, 56, 7] :=
  @pinRule 26 67105243 6 11 6 4 4 [4352, 2176, 18, 264, 192, 65, 56, 7] 7 rfl c1949

theorem c1951 : goal 26 67102919 5 10 6 4 4 [2052, 2176, 192, 65, 7] :=
  @splitRule 26 67102919 5 9 6 4 4 [2052, 2176, 192, 65, 7] 1 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p1238 (by decide) (by decide) (by decide)) p1239

theorem c1952 : goal 26 67103175 6 10 6 4 4 [2052, 4352, 2176, 264, 192, 65, 7] :=
  @pinRule 26 67103175 5 10 6 4 4 [2052, 4352, 2176, 264, 192, 65, 7] 8 rfl c1951

theorem c1953 : goal 26 67103191 7 10 6 4 4 [2052, 4352, 2176, 18, 264, 192, 65, 56, 7] :=
  @pinRule 26 67103191 6 10 6 4 4 [2052, 4352, 2176, 18, 264, 192, 65, 56, 7] 4 rfl c1952

theorem c1954 : goal 26 67107295 7 9 4 2 4 [8320, 4104, 2052, 4352, 2176, 18, 264, 192, 65, 56, 7] :=
  @splitRule 26 67107295 7 8 4 2 4 [8320, 4104, 2052, 4352, 2176, 18, 264, 192, 65, 56, 7] 64 (by decide +kernel) p1241 p1242

theorem c1955 : goal 26 67107295 7 10 5 3 4 [4104, 2052, 4352, 2176, 18, 264, 192, 65, 56, 7] :=
  @splitRule 26 67107295 7 9 5 3 4 [4104, 2052, 4352, 2176, 18, 264, 192, 65, 56, 7] 8320 (by decide +kernel) p1240 (expand (k' := 5) (z' := 3) (w' := 4) c1954 (by decide) (by decide) (by decide))

theorem c1956 : goal 26 67107295 7 11 6 4 4 [2052, 4352, 2176, 18, 264, 192, 65, 56, 7] :=
  @splitRule 26 67107295 7 10 6 4 4 [2052, 4352, 2176, 18, 264, 192, 65, 56, 7] 4104 (by decide +kernel) c1953 (expand (k' := 6) (z' := 4) (w' := 4) c1955 (by decide) (by decide) (by decide))

theorem c1957 : goal 26 67107295 7 12 6 4 4 [4352, 2176, 18, 264, 192, 65, 56, 7] :=
  @splitRule 26 67107295 7 11 6 4 4 [4352, 2176, 18, 264, 192, 65, 56, 7] 2052 (by decide +kernel) c1950 c1956

theorem c1958 : goal 26 67107295 7 13 6 4 4 [2176, 18, 264, 192, 65, 56, 7] :=
  @splitRule 26 67107295 7 12 6 4 4 [2176, 18, 264, 192, 65, 56, 7] 4352 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c1948 (by decide) (by decide) (by decide)) c1957

theorem c1959 : goal 26 67107295 7 14 6 5 4 [18, 264, 192, 65, 56, 7] :=
  @splitRule 26 67107295 7 13 6 5 4 [18, 264, 192, 65, 56, 7] 2176 (by decide +kernel) c1939 (expand (k' := 6) (z' := 5) (w' := 4) c1958 (by decide) (by decide) (by decide))

theorem c1960 : goal 26 67107807 8 14 6 5 4 [1536, 18, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67107807 7 14 6 5 4 [1536, 18, 640, 264, 192, 65, 56, 7] 9 rfl c1959

theorem c1961 : goal 26 67093816 5 11 4 3 4 [1056, 264, 56] :=
  @splitRule 26 67093816 5 10 4 3 4 [1056, 264, 56] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1243 (by decide) (by decide) (by decide)) p1244

theorem c1962 : goal 26 67094328 6 11 4 3 4 [1056, 1536, 640, 264, 56] :=
  @pinRule 26 67094328 5 11 4 3 4 [1056, 1536, 640, 264, 56] 9 rfl c1961

theorem c1963 : goal 26 67102368 5 10 4 3 4 [8320, 1056, 1536, 640] :=
  @splitRule 26 67102368 5 9 4 3 4 [8320, 1056, 1536, 640] 16416 (by decide +kernel) p1245 (expand (k' := 4) (z' := 3) (w' := 4) p1246 (by decide) (by decide) (by decide))

theorem c1964 : goal 26 67102376 6 10 4 3 4 [8320, 1056, 1536, 640, 264, 56] :=
  @pinRule 26 67102376 5 10 4 3 4 [8320, 1056, 1536, 640, 264, 56] 3 rfl c1963

theorem c1965 : goal 26 67102648 6 9 4 3 4 [16392, 272, 8320, 1056, 1536, 640, 264, 56] :=
  @splitRule 26 67102648 6 8 4 3 4 [16392, 272, 8320, 1056, 1536, 640, 264, 56] 16 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1248 (by decide) (by decide) (by decide)) p1249

theorem c1966 : goal 26 67102648 6 10 4 3 4 [272, 8320, 1056, 1536, 640, 264, 56] :=
  @splitRule 26 67102648 6 9 4 3 4 [272, 8320, 1056, 1536, 640, 264, 56] 16392 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1247 (by decide) (by decide) (by decide)) c1965

theorem c1967 : goal 26 67102648 6 11 4 3 4 [8320, 1056, 1536, 640, 264, 56] :=
  @splitRule 26 67102648 6 10 4 3 4 [8320, 1056, 1536, 640, 264, 56] 272 (by decide +kernel) c1964 c1966

theorem c1968 : goal 26 67102648 6 12 4 3 4 [1056, 1536, 640, 264, 56] :=
  @splitRule 26 67102648 6 11 4 3 4 [1056, 1536, 640, 264, 56] 8320 (by decide +kernel) c1962 c1967

theorem c1969 : goal 26 67102650 7 12 4 3 4 [1056, 1536, 18, 640, 264, 56, 7] :=
  @pinRule 26 67102650 6 12 4 3 4 [1056, 1536, 18, 640, 264, 56, 7] 1 rfl c1968

theorem c1970 : goal 26 67100342 6 9 4 3 4 [2176, 16416, 6148, 1056, 1536, 18, 640, 7] :=
  @splitRule 26 67100342 6 8 4 3 4 [2176, 16416, 6148, 1056, 1536, 18, 640, 7] 32788 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1252 (by decide) (by decide) (by decide)) p1253

theorem c1971 : goal 26 67100342 6 10 4 3 4 [16416, 6148, 1056, 1536, 18, 640, 7] :=
  @splitRule 26 67100342 6 9 4 3 4 [16416, 6148, 1056, 1536, 18, 640, 7] 2176 (by decide +kernel) p1251 c1970

theorem c1972 : goal 26 67100342 6 11 4 3 4 [6148, 1056, 1536, 18, 640, 7] :=
  @splitRule 26 67100342 6 10 4 3 4 [6148, 1056, 1536, 18, 640, 7] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1250 (by decide) (by decide) (by decide)) c1971

theorem c1973 : goal 26 67100350 7 11 4 3 4 [6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @pinRule 26 67100350 6 11 4 3 4 [6148, 1056, 1536, 18, 640, 264, 56, 7] 3 rfl c1972

theorem c1974 : goal 26 67099710 5 9 4 3 4 [18440, 6148, 1056, 18, 56, 7] :=
  @splitRule 26 67099710 5 8 4 3 4 [18440, 6148, 1056, 18, 56, 7] 5120 (by decide +kernel) p1255 (expand (k' := 4) (z' := 3) (w' := 4) p1256 (by decide) (by decide) (by decide))

theorem c1975 : goal 26 67099710 5 10 5 4 4 [6148, 1056, 18, 56, 7] :=
  @splitRule 26 67099710 5 9 5 4 4 [6148, 1056, 18, 56, 7] 18440 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1254 (by decide) (by decide) (by decide)) c1974

theorem c1976 : goal 26 67100222 6 10 5 4 4 [6148, 1056, 1536, 18, 640, 56, 7] :=
  @pinRule 26 67100222 5 10 5 4 4 [6148, 1056, 1536, 18, 640, 56, 7] 9 rfl c1975

theorem c1977 : goal 26 67100478 7 10 5 4 4 [8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @pinRule 26 67100478 6 10 5 4 4 [8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] 8 rfl c1976

theorem c1978 : goal 26 67108780 6 9 5 3 4 [8320, 8448, 6148, 1056, 1536, 640, 264, 56] :=
  @splitRule 26 67108780 6 8 5 3 4 [8320, 8448, 6148, 1056, 1536, 640, 264, 56] 114692 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1257 (by decide) (by decide) (by decide)) p1258

theorem c1979 : goal 26 67108782 7 9 5 3 4 [8320, 8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @pinRule 26 67108782 6 9 5 3 4 [8320, 8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] 1 rfl c1978

theorem c1980 : goal 26 67108782 6 9 5 3 4 [8320, 8448, 6148, 1056, 1536, 640, 264, 7] :=
  @splitRule 26 67108782 6 8 5 3 4 [8320, 8448, 6148, 1056, 1536, 640, 264, 7] 51208 (by decide +kernel) p1259 p1260

theorem c1981 : goal 26 67108798 7 9 5 3 4 [16, 8320, 8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @pinRule 26 67108798 6 9 5 3 4 [16, 8320, 8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] 4 rfl c1980

theorem c1982 : goal 26 67108798 7 10 5 3 4 [8320, 8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @splitRule 26 67108798 7 9 5 3 4 [8320, 8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] 16 (by decide +kernel) c1979 c1981

theorem c1983 : goal 26 67108798 7 11 5 4 4 [8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @splitRule 26 67108798 7 10 5 4 4 [8448, 6148, 1056, 1536, 18, 640, 264, 56, 7] 8320 (by decide +kernel) c1977 (expand (k' := 5) (z' := 4) (w' := 4) c1982 (by decide) (by decide) (by decide))

theorem c1984 : goal 26 67108798 7 12 5 4 4 [6148, 1056, 1536, 18, 640, 264, 56, 7] :=
  @splitRule 26 67108798 7 11 5 4 4 [6148, 1056, 1536, 18, 640, 264, 56, 7] 8448 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1973 (by decide) (by decide) (by decide)) c1983

theorem c1985 : goal 26 67108798 7 13 6 5 4 [1056, 1536, 18, 640, 264, 56, 7] :=
  @splitRule 26 67108798 7 12 6 5 4 [1056, 1536, 18, 640, 264, 56, 7] 6148 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1969 (by decide) (by decide) (by decide)) c1984

theorem c1986 : goal 26 67108862 8 13 6 5 4 [1056, 1536, 18, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67108862 7 13 6 5 4 [1056, 1536, 18, 640, 264, 192, 65, 56, 7] 6 rfl c1985

theorem c1987 : goal 26 67107136 3 10 7 5 4 [] :=
  @splitRule 26 67107136 3 9 7 5 4 [] 6464 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) p1261

theorem c1988 : goal 26 67107144 4 11 7 5 4 [264] :=
  @pairRule 26 67107144 3 10 7 5 4 [264] 3 8 (by decide) rfl c1987

theorem c1989 : goal 26 67107160 5 11 7 5 4 [18, 264, 56] :=
  @pinRule 26 67107160 4 11 7 5 4 [18, 264, 56] 4 rfl c1988

theorem c1990 : goal 26 67092794 5 10 4 3 4 [34, 18, 264, 56] :=
  @splitRule 26 67092794 5 9 4 3 4 [34, 18, 264, 56] 16400 (by decide +kernel) p1262 p1263

theorem c1991 : goal 26 67107194 5 9 4 3 4 [80, 14400, 34, 18, 264, 56] :=
  @splitRule 26 67107194 5 8 4 3 4 [80, 14400, 34, 18, 264, 56] 2304 (by decide +kernel) p1265 (expand (k' := 4) (z' := 3) (w' := 4) p1266 (by decide) (by decide) (by decide))

theorem c1992 : goal 26 67107194 5 10 4 3 4 [14400, 34, 18, 264, 56] :=
  @splitRule 26 67107194 5 9 4 3 4 [14400, 34, 18, 264, 56] 80 (by decide +kernel) p1264 c1991

theorem c1993 : goal 26 67107194 5 11 5 4 4 [34, 18, 264, 56] :=
  @splitRule 26 67107194 5 10 5 4 4 [34, 18, 264, 56] 14400 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c1990 (by decide) (by decide) (by decide)) c1992

theorem c1994 : goal 26 67107194 5 12 7 5 4 [18, 264, 56] :=
  @splitRule 26 67107194 5 11 7 5 4 [18, 264, 56] 34 (by decide +kernel) c1989 (expand (k' := 7) (z' := 5) (w' := 4) c1993 (by decide) (by decide) (by decide))

theorem c1995 : goal 26 67108218 6 12 7 5 4 [1056, 1536, 18, 264, 56] :=
  @pinRule 26 67108218 5 12 7 5 4 [1056, 1536, 18, 264, 56] 10 rfl c1994

theorem c1996 : goal 26 67108346 7 12 7 5 4 [1056, 1536, 18, 640, 264, 192, 56] :=
  @pinRule 26 67108346 6 12 7 5 4 [1056, 1536, 18, 640, 264, 192, 56] 7 rfl c1995

theorem c1997 : goal 26 67106622 6 10 5 3 4 [4098, 516, 1056, 1536, 18, 264, 56] :=
  @splitRule 26 67106622 6 9 5 3 4 [4098, 516, 1056, 1536, 18, 264, 56] 4100 (by decide +kernel) p1268 (expand (k' := 5) (z' := 3) (w' := 4) p1269 (by decide) (by decide) (by decide))

theorem c1998 : goal 26 67106622 6 11 6 4 4 [516, 1056, 1536, 18, 264, 56] :=
  @splitRule 26 67106622 6 10 6 4 4 [516, 1056, 1536, 18, 264, 56] 4098 (by decide +kernel) p1267 (expand (k' := 6) (z' := 4) (w' := 4) c1997 (by decide) (by decide) (by decide))

theorem c1999 : goal 26 67106750 7 11 6 4 4 [516, 1056, 1536, 18, 640, 264, 192, 56] :=
  @pinRule 26 67106750 6 11 6 4 4 [516, 1056, 1536, 18, 640, 264, 192, 56] 7 rfl c1998

theorem c2000 : goal 26 67104740 5 9 5 3 4 [2112, 516, 1056, 1536, 640, 192] :=
  @splitRule 26 67104740 5 8 5 3 4 [2112, 516, 1056, 1536, 640, 192] 32 (by decide +kernel) p1270 p1271

theorem c2001 : goal 26 67104748 6 10 5 3 4 [2112, 516, 1056, 1536, 640, 264, 192] :=
  @pairRule 26 67104748 5 9 5 3 4 [2112, 516, 1056, 1536, 640, 264, 192] 3 8 (by decide) rfl c2000

theorem c2002 : goal 26 67104764 7 10 5 3 4 [2112, 516, 1056, 1536, 18, 640, 264, 192, 56] :=
  @pinRule 26 67104764 6 10 5 3 4 [2112, 516, 1056, 1536, 18, 640, 264, 192, 56] 4 rfl c2001

theorem c2003 : goal 26 67108862 7 9 5 3 4 [260, 4098, 2112, 516, 1056, 1536, 18, 640, 264, 192, 56] :=
  @splitRule 26 67108862 7 8 5 3 4 [260, 4098, 2112, 516, 1056, 1536, 18, 640, 264, 192, 56] 20 (by decide +kernel) p1273 (expand (k' := 5) (z' := 3) (w' := 4) p1274 (by decide) (by decide) (by decide))

theorem c2004 : goal 26 67108862 7 10 5 3 4 [4098, 2112, 516, 1056, 1536, 18, 640, 264, 192, 56] :=
  @splitRule 26 67108862 7 9 5 3 4 [4098, 2112, 516, 1056, 1536, 18, 640, 264, 192, 56] 260 (by decide +kernel) p1272 c2003

theorem c2005 : goal 26 67108862 7 11 5 3 4 [2112, 516, 1056, 1536, 18, 640, 264, 192, 56] :=
  @splitRule 26 67108862 7 10 5 3 4 [2112, 516, 1056, 1536, 18, 640, 264, 192, 56] 4098 (by decide +kernel) c2002 c2004

theorem c2006 : goal 26 67108862 7 12 6 4 4 [516, 1056, 1536, 18, 640, 264, 192, 56] :=
  @splitRule 26 67108862 7 11 6 4 4 [516, 1056, 1536, 18, 640, 264, 192, 56] 2112 (by decide +kernel) c1999 (expand (k' := 6) (z' := 4) (w' := 4) c2005 (by decide) (by decide) (by decide))

theorem c2007 : goal 26 67108862 7 13 7 5 4 [1056, 1536, 18, 640, 264, 192, 56] :=
  @splitRule 26 67108862 7 12 7 5 4 [1056, 1536, 18, 640, 264, 192, 56] 516 (by decide +kernel) c1996 (expand (k' := 7) (z' := 5) (w' := 4) c2006 (by decide) (by decide) (by decide))

theorem c2008 : goal 26 67108863 8 13 7 5 4 [1, 1056, 1536, 18, 640, 264, 192, 65, 56, 7] :=
  @pinRule 26 67108863 7 13 7 5 4 [1, 1056, 1536, 18, 640, 264, 192, 65, 56, 7] 0 rfl c2007

theorem c2009 : goal 26 67108863 8 14 7 5 4 [1056, 1536, 18, 640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 13 7 5 4 [1056, 1536, 18, 640, 264, 192, 65, 56, 7] 1 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1986 (by decide) (by decide) (by decide)) c2008

theorem c2010 : goal 26 67108863 8 15 7 5 4 [1536, 18, 640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [1536, 18, 640, 264, 192, 65, 56, 7] 1056 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1960 (by decide) (by decide) (by decide)) c2009

theorem c2011 : goal 26 67108863 8 16 7 6 4 [18, 640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 15 7 6 4 [18, 640, 264, 192, 65, 56, 7] 1536 (by decide +kernel) c1922 (expand (k' := 7) (z' := 6) (w' := 4) c2010 (by decide) (by decide) (by decide))

theorem c2012 : goal 26 67108863 8 17 7 7 4 [640, 264, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 16 7 7 4 [640, 264, 192, 65, 56, 7] 18 (by decide +kernel) c1880 (expand (k' := 7) (z' := 7) (w' := 4) c2011 (by decide) (by decide) (by decide))

theorem c2013 : goal 26 67108863 8 18 7 7 4 [264, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 17 7 7 4 [264, 192, 65, 56, 7] 640 (by decide +kernel) c1797 c2012

theorem c2014 : goal 26 67108863 8 19 7 7 4 [192, 65, 56, 7] :=
  @splitRule 26 67108863 8 18 7 7 4 [192, 65, 56, 7] 264 (by decide +kernel) c1711 c2013

theorem c2015 : goal 26 67092551 5 12 4 3 4 [65, 7] :=
  @splitRule 26 67092551 5 11 4 3 4 [65, 7] 16386 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1276 (by decide) (by decide) (by decide)) p1277

theorem c2016 : goal 26 67100743 6 13 4 3 4 [24576, 65, 7] :=
  @pairRule 26 67100743 5 12 4 3 4 [24576, 65, 7] 13 14 (by decide) rfl c2015

theorem c2017 : goal 26 67100743 6 14 4 3 4 [65, 7] :=
  @splitRule 26 67100743 6 13 4 3 4 [65, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1275 (by decide) (by decide) (by decide)) c2016

theorem c2018 : goal 26 67096647 5 11 5 4 4 [53248, 65, 7] :=
  @splitRule 26 67096647 5 10 5 4 4 [53248, 65, 7] 69632 (by decide +kernel) p1279 p1280

theorem c2019 : goal 26 67096647 5 12 6 5 4 [65, 7] :=
  @splitRule 26 67096647 5 11 6 5 4 [65, 7] 53248 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1278 (by decide) (by decide) (by decide)) c2018

theorem c2020 : goal 26 67098695 6 13 6 5 4 [7168, 65, 7] :=
  @pairRule 26 67098695 5 12 6 5 4 [7168, 65, 7] 11 12 (by decide) rfl c2019

theorem c2021 : goal 26 66993223 6 9 3 2 4 [131076, 917504, 2050, 9216, 7168, 65, 7] :=
  @splitRule 26 66993223 6 8 3 2 4 [131076, 917504, 2050, 9216, 7168, 65, 7] 12288 (by decide +kernel) p1284 (expand (k' := 3) (z' := 2) (w' := 4) p1285 (by decide) (by decide) (by decide))

theorem c2022 : goal 26 66993223 6 10 3 2 4 [917504, 2050, 9216, 7168, 65, 7] :=
  @splitRule 26 66993223 6 9 3 2 4 [917504, 2050, 9216, 7168, 65, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1283 (by decide) (by decide) (by decide)) c2021

theorem c2023 : goal 26 66993223 6 11 4 3 4 [2050, 9216, 7168, 65, 7] :=
  @splitRule 26 66993223 6 10 4 3 4 [2050, 9216, 7168, 65, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1282 (by decide) (by decide) (by decide)) c2022

theorem c2024 : goal 26 66993223 6 12 4 3 4 [9216, 7168, 65, 7] :=
  @splitRule 26 66993223 6 11 4 3 4 [9216, 7168, 65, 7] 2050 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1281 (by decide) (by decide) (by decide)) c2023

theorem c2025 : goal 26 67105798 5 10 4 3 4 [147456, 114688, 9216, 7168] :=
  @splitRule 26 67105798 5 9 4 3 4 [147456, 114688, 9216, 7168] 36864 (by decide +kernel) p678 (expand (k' := 4) (z' := 3) (w' := 4) p1287 (by decide) (by decide) (by decide))

theorem c2026 : goal 26 67105799 6 10 4 3 4 [147456, 114688, 9216, 7168, 65, 7] :=
  @pinRule 26 67105799 5 10 4 3 4 [147456, 114688, 9216, 7168, 65, 7] 0 rfl c2025

theorem c2027 : goal 26 67107911 6 9 4 3 4 [40960, 2112, 147456, 114688, 9216, 7168, 65, 7] :=
  @splitRule 26 67107911 6 8 4 3 4 [40960, 2112, 147456, 114688, 9216, 7168, 65, 7] 131074 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1289 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p1290 (by decide) (by decide) (by decide))

theorem c2028 : goal 26 67107911 6 10 4 3 4 [2112, 147456, 114688, 9216, 7168, 65, 7] :=
  @splitRule 26 67107911 6 9 4 3 4 [2112, 147456, 114688, 9216, 7168, 65, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1288 (by decide) (by decide) (by decide)) c2027

theorem c2029 : goal 26 67107911 6 11 4 3 4 [147456, 114688, 9216, 7168, 65, 7] :=
  @splitRule 26 67107911 6 10 4 3 4 [147456, 114688, 9216, 7168, 65, 7] 2112 (by decide +kernel) c2026 c2028

theorem c2030 : goal 26 67107911 6 12 5 4 4 [114688, 9216, 7168, 65, 7] :=
  @splitRule 26 67107911 6 11 5 4 4 [114688, 9216, 7168, 65, 7] 147456 (by decide +kernel) p1286 (expand (k' := 5) (z' := 4) (w' := 4) c2029 (by decide) (by decide) (by decide))

theorem c2031 : goal 26 67107911 6 13 6 5 4 [9216, 7168, 65, 7] :=
  @splitRule 26 67107911 6 12 6 5 4 [9216, 7168, 65, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c2024 (by decide) (by decide) (by decide)) c2030

theorem c2032 : goal 26 67107911 6 14 6 5 4 [7168, 65, 7] :=
  @splitRule 26 67107911 6 13 6 5 4 [7168, 65, 7] 9216 (by decide +kernel) c2020 c2031

theorem c2033 : goal 26 67107911 6 15 7 6 4 [65, 7] :=
  @splitRule 26 67107911 6 14 7 6 4 [65, 7] 7168 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c2017 (by decide) (by decide) (by decide)) c2032

theorem c2034 : goal 26 67108039 7 15 7 6 4 [384, 192, 65, 7] :=
  @pinRule 26 67108039 6 15 7 6 4 [384, 192, 65, 7] 7 rfl c2033

theorem c2035 : goal 26 67076295 5 10 2 2 4 [32770, 192, 65, 7] :=
  @splitRule 26 67076295 5 9 2 2 4 [32770, 192, 65, 7] 65664 (by decide +kernel) p1291 p1292

theorem c2036 : goal 26 67076295 5 11 2 2 4 [192, 65, 7] :=
  @splitRule 26 67076295 5 10 2 2 4 [192, 65, 7] 32770 (by decide +kernel) p1014 c2035

theorem c2037 : goal 26 67092679 6 12 2 2 4 [49152, 192, 65, 7] :=
  @pairRule 26 67092679 5 11 2 2 4 [49152, 192, 65, 7] 14 15 (by decide) rfl c2036

theorem c2038 : goal 26 67092679 6 13 2 2 4 [192, 65, 7] :=
  @splitRule 26 67092679 6 12 2 2 4 [192, 65, 7] 49152 (by decide +kernel) c1634 c2037

theorem c2039 : goal 26 67084487 5 10 5 4 4 [106496, 192, 65, 7] :=
  @splitRule 26 67084487 5 9 5 4 4 [106496, 192, 65, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1025 (by decide) (by decide) (by decide)) p1293

theorem c2040 : goal 26 67084487 5 11 6 5 4 [192, 65, 7] :=
  @splitRule 26 67084487 5 10 6 5 4 [192, 65, 7] 106496 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1632 (by decide) (by decide) (by decide)) c2039

theorem c2041 : goal 26 67088583 6 12 6 5 4 [14336, 192, 65, 7] :=
  @pairRule 26 67088583 5 11 6 5 4 [14336, 192, 65, 7] 12 13 (by decide) rfl c2040

theorem c2042 : goal 26 67092679 5 10 5 4 4 [114688, 192, 65, 7] :=
  @splitRule 26 67092679 5 9 5 4 4 [114688, 192, 65, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1028 (by decide) (by decide) (by decide)) p1049

theorem c2043 : goal 26 67092679 5 11 6 5 4 [192, 65, 7] :=
  @splitRule 26 67092679 5 10 6 5 4 [192, 65, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1632 (by decide) (by decide) (by decide)) c2042

theorem c2044 : goal 26 67094727 6 11 6 5 4 [18432, 14336, 192, 65, 7] :=
  @pinRule 26 67094727 5 11 6 5 4 [18432, 14336, 192, 65, 7] 11 rfl c2043

theorem c2045 : goal 26 67102919 5 10 6 4 4 [18432, 192, 65, 7] :=
  @pairRule 26 67102919 4 9 6 4 4 [18432, 192, 65, 7] 11 14 (by decide) rfl c1694

theorem c2046 : goal 26 67107015 6 11 6 4 4 [12288, 18432, 14336, 192, 65, 7] :=
  @pairRule 26 67107015 5 10 6 4 4 [12288, 18432, 14336, 192, 65, 7] 12 13 (by decide) rfl c2045

theorem c2047 : goal 26 67107015 6 12 6 5 4 [18432, 14336, 192, 65, 7] :=
  @splitRule 26 67107015 6 11 6 5 4 [18432, 14336, 192, 65, 7] 12288 (by decide +kernel) c2044 (expand (k' := 6) (z' := 5) (w' := 4) c2046 (by decide) (by decide) (by decide))

theorem c2048 : goal 26 67107015 6 13 6 5 4 [14336, 192, 65, 7] :=
  @splitRule 26 67107015 6 12 6 5 4 [14336, 192, 65, 7] 18432 (by decide +kernel) c2041 c2047

theorem c2049 : goal 26 67107015 6 14 7 6 4 [192, 65, 7] :=
  @splitRule 26 67107015 6 13 7 6 4 [192, 65, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c2038 (by decide) (by decide) (by decide)) c2048

theorem c2050 : goal 26 67107271 7 14 7 6 4 [288, 384, 192, 65, 7] :=
  @pinRule 26 67107271 6 14 7 6 4 [288, 384, 192, 65, 7] 8 rfl c2049

theorem c2051 : goal 26 67100743 5 12 6 5 4 [65, 7] :=
  @splitRule 26 67100743 5 11 6 5 4 [65, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1294 (by decide) (by decide) (by decide)) c1685

theorem c2052 : goal 26 67100871 6 12 6 5 4 [384, 192, 65, 7] :=
  @pinRule 26 67100871 5 12 6 5 4 [384, 192, 65, 7] 7 rfl c2051

theorem c2053 : goal 26 67092935 6 11 6 5 4 [4352, 384, 192, 65, 7] :=
  @pinRule 26 67092935 5 11 6 5 4 [4352, 384, 192, 65, 7] 8 rfl c2043

theorem c2054 : goal 26 67104839 5 10 6 4 4 [12288, 4352, 65, 7] :=
  @pinRule 26 67104839 4 10 6 4 4 [12288, 4352, 65, 7] 12 rfl c1691

theorem c2055 : goal 26 67104967 6 10 6 4 4 [12288, 4352, 384, 192, 65, 7] :=
  @pinRule 26 67104967 5 10 6 4 4 [12288, 4352, 384, 192, 65, 7] 7 rfl c2054

theorem c2056 : goal 26 67104967 5 10 6 4 4 [12288, 192, 65, 7] :=
  @pairRule 26 67104967 4 9 6 4 4 [12288, 192, 65, 7] 12 13 (by decide) rfl c1694

theorem c2057 : goal 26 67105223 6 10 6 4 4 [256, 12288, 4352, 384, 192, 65, 7] :=
  @pinRule 26 67105223 5 10 6 4 4 [256, 12288, 4352, 384, 192, 65, 7] 8 rfl c2056

theorem c2058 : goal 26 67105223 6 11 6 4 4 [12288, 4352, 384, 192, 65, 7] :=
  @splitRule 26 67105223 6 10 6 4 4 [12288, 4352, 384, 192, 65, 7] 256 (by decide +kernel) c2055 c2057

theorem c2059 : goal 26 67105223 6 12 6 5 4 [4352, 384, 192, 65, 7] :=
  @splitRule 26 67105223 6 11 6 5 4 [4352, 384, 192, 65, 7] 12288 (by decide +kernel) c2053 (expand (k' := 6) (z' := 5) (w' := 4) c2058 (by decide) (by decide) (by decide))

theorem c2060 : goal 26 67105223 6 13 6 5 4 [384, 192, 65, 7] :=
  @splitRule 26 67105223 6 12 6 5 4 [384, 192, 65, 7] 4352 (by decide +kernel) c2052 c2059

theorem c2061 : goal 26 67105255 7 13 6 5 4 [1056, 288, 384, 192, 65, 7] :=
  @pinRule 26 67105255 6 13 6 5 4 [1056, 288, 384, 192, 65, 7] 5 rfl c2060

theorem c2062 : goal 26 67107015 5 10 4 3 4 [49154, 14336, 192, 65, 7] :=
  @splitRule 26 67107015 5 9 4 3 4 [49154, 14336, 192, 65, 7] 2052 (by decide +kernel) p1296 p1297

theorem c2063 : goal 26 67107015 5 11 5 4 4 [14336, 192, 65, 7] :=
  @splitRule 26 67107015 5 10 5 4 4 [14336, 192, 65, 7] 49154 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1295 (by decide) (by decide) (by decide)) c2062

theorem c2064 : goal 26 67107015 5 12 7 5 4 [192, 65, 7] :=
  @splitRule 26 67107015 5 11 7 5 4 [192, 65, 7] 14336 (by decide +kernel) c2043 (expand (k' := 6) (z' := 4) (w' := 4) c2063 (by decide) (by decide) (by decide))

theorem c2065 : goal 26 67108039 6 12 7 5 4 [3072, 1056, 192, 65, 7] :=
  @pinRule 26 67108039 5 12 7 5 4 [3072, 1056, 192, 65, 7] 10 rfl c2064

theorem c2066 : goal 26 67108295 7 12 7 5 4 [3072, 1056, 288, 384, 192, 65, 7] :=
  @pinRule 26 67108295 6 12 7 5 4 [3072, 1056, 288, 384, 192, 65, 7] 8 rfl c2065

theorem c2067 : goal 26 67076551 5 10 5 4 4 [384, 192, 65, 7] :=
  @splitRule 26 67076551 5 9 5 4 4 [384, 192, 65, 7] 33024 (by decide +kernel) p1298 p1299

theorem c2068 : goal 26 67107271 5 9 5 3 4 [66, 30720, 384, 192, 65, 7] :=
  @splitRule 26 67107271 5 8 5 3 4 [66, 30720, 384, 192, 65, 7] 2052 (by decide +kernel) p1301 (expand (k' := 5) (z' := 3) (w' := 4) p1302 (by decide) (by decide) (by decide))

theorem c2069 : goal 26 67107271 5 10 6 4 4 [30720, 384, 192, 65, 7] :=
  @splitRule 26 67107271 5 9 6 4 4 [30720, 384, 192, 65, 7] 66 (by decide +kernel) p1300 (expand (k' := 6) (z' := 4) (w' := 4) c2068 (by decide) (by decide) (by decide))

theorem c2070 : goal 26 67107271 5 11 7 5 4 [384, 192, 65, 7] :=
  @splitRule 26 67107271 5 10 7 5 4 [384, 192, 65, 7] 30720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c2067 (by decide) (by decide) (by decide)) c2069

theorem c2071 : goal 26 67108295 6 12 7 5 4 [3072, 384, 192, 65, 7] :=
  @pairRule 26 67108295 5 11 7 5 4 [3072, 384, 192, 65, 7] 10 11 (by decide) rfl c2070

theorem c2072 : goal 26 67108327 7 12 7 5 4 [32, 3072, 1056, 288, 384, 192, 65, 7] :=
  @pinRule 26 67108327 6 12 7 5 4 [32, 3072, 1056, 288, 384, 192, 65, 7] 5 rfl c2071

theorem c2073 : goal 26 67108327 7 13 7 5 4 [3072, 1056, 288, 384, 192, 65, 7] :=
  @splitRule 26 67108327 7 12 7 5 4 [3072, 1056, 288, 384, 192, 65, 7] 32 (by decide +kernel) c2066 c2072

theorem c2074 : goal 26 67108327 7 14 7 5 4 [1056, 288, 384, 192, 65, 7] :=
  @splitRule 26 67108327 7 13 7 5 4 [1056, 288, 384, 192, 65, 7] 3072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2061 (by decide) (by decide) (by decide)) c2073

theorem c2075 : goal 26 67108327 7 15 7 6 4 [288, 384, 192, 65, 7] :=
  @splitRule 26 67108327 7 14 7 6 4 [288, 384, 192, 65, 7] 1056 (by decide +kernel) c2050 (expand (k' := 7) (z' := 6) (w' := 4) c2074 (by decide) (by decide) (by decide))

theorem c2076 : goal 26 67108327 7 16 7 6 4 [384, 192, 65, 7] :=
  @splitRule 26 67108327 7 15 7 6 4 [384, 192, 65, 7] 288 (by decide +kernel) c2034 c2075

theorem c2077 : goal 26 67108343 8 17 7 6 4 [384, 192, 65, 56, 7] :=
  @pairRule 26 67108343 7 16 7 6 4 [384, 192, 65, 56, 7] 4 5 (by decide) rfl c2076

theorem c2078 : goal 26 67077096 6 12 3 3 4 [520, 384, 192, 56] :=
  @splitRule 26 67077096 6 11 3 3 4 [520, 384, 192, 56] 98304 (by decide +kernel) p1304 (expand (k' := 3) (z' := 3) (w' := 4) p1305 (by decide) (by decide) (by decide))

theorem c2079 : goal 26 67093480 7 13 3 3 4 [49152, 520, 384, 192, 56] :=
  @pairRule 26 67093480 6 12 3 3 4 [49152, 520, 384, 192, 56] 14 15 (by decide) rfl c2078

theorem c2080 : goal 26 67093480 7 14 3 3 4 [520, 384, 192, 56] :=
  @splitRule 26 67093480 7 13 3 3 4 [520, 384, 192, 56] 49152 (by decide +kernel) p1303 c2079

theorem c2081 : goal 26 66993128 7 9 2 1 4 [524800, 4160, 264192, 131104, 14336, 520, 384, 192, 56] :=
  @splitRule 26 66993128 7 8 2 1 4 [524800, 4160, 264192, 131104, 14336, 520, 384, 192, 56] 8448 (by decide +kernel) p1310 p1311

theorem c2082 : goal 26 66993128 7 10 2 2 4 [4160, 264192, 131104, 14336, 520, 384, 192, 56] :=
  @splitRule 26 66993128 7 9 2 2 4 [4160, 264192, 131104, 14336, 520, 384, 192, 56] 524800 (by decide +kernel) p1309 (expand (k' := 2) (z' := 2) (w' := 4) c2081 (by decide) (by decide) (by decide))

theorem c2083 : goal 26 66993128 7 11 3 3 4 [264192, 131104, 14336, 520, 384, 192, 56] :=
  @splitRule 26 66993128 7 10 3 3 4 [264192, 131104, 14336, 520, 384, 192, 56] 4160 (by decide +kernel) p1308 (expand (k' := 3) (z' := 3) (w' := 4) c2082 (by decide) (by decide) (by decide))

theorem c2084 : goal 26 66993128 7 12 3 3 4 [131104, 14336, 520, 384, 192, 56] :=
  @splitRule 26 66993128 7 11 3 3 4 [131104, 14336, 520, 384, 192, 56] 264192 (by decide +kernel) p1307 c2083

theorem c2085 : goal 26 66993128 7 13 3 3 4 [14336, 520, 384, 192, 56] :=
  @splitRule 26 66993128 7 12 3 3 4 [14336, 520, 384, 192, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1306 (by decide) (by decide) (by decide)) c2084

theorem c2086 : goal 26 66714560 6 10 2 1 4 [526336, 576, 114688, 14336, 384, 192] :=
  @splitRule 26 66714560 6 9 2 1 4 [526336, 576, 114688, 14336, 384, 192] 1064960 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p1314 (by decide) (by decide) (by decide)) p1315

theorem c2087 : goal 26 66714560 6 11 2 1 4 [576, 114688, 14336, 384, 192] :=
  @splitRule 26 66714560 6 10 2 1 4 [576, 114688, 14336, 384, 192] 526336 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p1313 (by decide) (by decide) (by decide)) c2086

theorem c2088 : goal 26 66714560 6 12 2 1 4 [114688, 14336, 384, 192] :=
  @splitRule 26 66714560 6 11 2 1 4 [114688, 14336, 384, 192] 576 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p1312 (by decide) (by decide) (by decide)) c2087

theorem c2089 : goal 26 66714568 7 12 2 1 4 [114688, 14336, 520, 384, 192, 56] :=
  @pinRule 26 66714568 6 12 2 1 4 [114688, 14336, 520, 384, 192, 56] 3 rfl c2088

theorem c2090 : goal 26 65403880 7 10 2 2 4 [2097664, 393248, 114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 65403880 7 9 2 2 4 [2097664, 393248, 114688, 14336, 520, 384, 192, 56] 262208 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1317 (by decide) (by decide) (by decide)) p1318

theorem c2091 : goal 26 65403880 7 11 2 2 4 [393248, 114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 65403880 7 10 2 2 4 [393248, 114688, 14336, 520, 384, 192, 56] 2097664 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1316 (by decide) (by decide) (by decide)) c2090

theorem c2092 : goal 26 67101480 5 9 3 3 4 [1703936, 393248, 114688, 520, 56] :=
  @splitRule 26 67101480 5 8 3 3 4 [1703936, 393248, 114688, 520, 56] 288 (by decide +kernel) p1319 (expand (k' := 3) (z' := 3) (w' := 4) p1320 (by decide) (by decide) (by decide))

theorem c2093 : goal 26 67105576 6 10 3 3 4 [1703936, 393248, 114688, 14336, 520, 56] :=
  @pairRule 26 67105576 5 9 3 3 4 [1703936, 393248, 114688, 14336, 520, 56] 12 13 (by decide) rfl c2092

theorem c2094 : goal 26 67105704 7 10 3 3 4 [1703936, 393248, 114688, 14336, 520, 384, 192, 56] :=
  @pinRule 26 67105704 6 10 3 3 4 [1703936, 393248, 114688, 14336, 520, 384, 192, 56] 7 rfl c2093

theorem c2095 : goal 26 67107816 7 9 3 2 4 [20480, 2112, 1703936, 393248, 114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 67107816 7 8 3 2 4 [20480, 2112, 1703936, 393248, 114688, 14336, 520, 384, 192, 56] 262176 (by decide +kernel) p1322 p1323

theorem c2096 : goal 26 67107816 7 10 3 3 4 [2112, 1703936, 393248, 114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 67107816 7 9 3 3 4 [2112, 1703936, 393248, 114688, 14336, 520, 384, 192, 56] 20480 (by decide +kernel) p1321 (expand (k' := 3) (z' := 3) (w' := 4) c2095 (by decide) (by decide) (by decide))

theorem c2097 : goal 26 67107816 7 11 3 3 4 [1703936, 393248, 114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 67107816 7 10 3 3 4 [1703936, 393248, 114688, 14336, 520, 384, 192, 56] 2112 (by decide +kernel) c2094 c2096

theorem c2098 : goal 26 67107816 7 12 4 4 4 [393248, 114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 67107816 7 11 4 4 4 [393248, 114688, 14336, 520, 384, 192, 56] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c2091 (by decide) (by decide) (by decide)) c2097

theorem c2099 : goal 26 67107816 7 13 5 5 4 [114688, 14336, 520, 384, 192, 56] :=
  @splitRule 26 67107816 7 12 5 5 4 [114688, 14336, 520, 384, 192, 56] 393248 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c2089 (by decide) (by decide) (by decide)) c2098

theorem c2100 : goal 26 67107816 7 14 6 6 4 [14336, 520, 384, 192, 56] :=
  @splitRule 26 67107816 7 13 6 6 4 [14336, 520, 384, 192, 56] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c2085 (by decide) (by decide) (by decide)) c2099

theorem c2101 : goal 26 67107816 7 15 7 7 4 [520, 384, 192, 56] :=
  @splitRule 26 67107816 7 14 7 7 4 [520, 384, 192, 56] 14336 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c2080 (by decide) (by decide) (by decide)) c2100

theorem c2102 : goal 26 67107817 8 15 7 7 4 [520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67107817 7 15 7 7 4 [520, 384, 192, 65, 56, 7] 0 rfl c2101

theorem c2103 : goal 26 67077741 7 10 3 3 4 [132096, 65600, 32800, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67077741 7 9 3 3 4 [132096, 65600, 32800, 1028, 520, 65, 56, 7] 327680 (by decide +kernel) p1327 (expand (k' := 3) (z' := 3) (w' := 4) p1328 (by decide) (by decide) (by decide))

theorem c2104 : goal 26 67077741 7 11 3 3 4 [65600, 32800, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67077741 7 10 3 3 4 [65600, 32800, 1028, 520, 65, 56, 7] 132096 (by decide +kernel) p1326 c2103

theorem c2105 : goal 26 67077741 7 12 3 3 4 [32800, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67077741 7 11 3 3 4 [32800, 1028, 520, 65, 56, 7] 65600 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1325 (by decide) (by decide) (by decide)) c2104

theorem c2106 : goal 26 67077741 7 13 3 3 4 [1028, 520, 65, 56, 7] :=
  @splitRule 26 67077741 7 12 3 3 4 [1028, 520, 65, 56, 7] 32800 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1324 (by decide) (by decide) (by decide)) c2105

theorem c2107 : goal 26 67061357 6 9 3 2 4 [262208, 212992, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67061357 6 8 3 2 4 [262208, 212992, 1028, 520, 65, 56, 7] 1573888 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1331 (by decide) (by decide) (by decide)) p1332

theorem c2108 : goal 26 67061357 6 10 3 2 4 [212992, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67061357 6 9 3 2 4 [212992, 1028, 520, 65, 56, 7] 262208 (by decide +kernel) p1330 c2107

theorem c2109 : goal 26 67061357 6 11 4 3 4 [1028, 520, 65, 56, 7] :=
  @splitRule 26 67061357 6 10 4 3 4 [1028, 520, 65, 56, 7] 212992 (by decide +kernel) p1329 c2108

theorem c2110 : goal 26 67069549 7 12 4 3 4 [28672, 1028, 520, 65, 56, 7] :=
  @pairRule 26 67069549 6 11 4 3 4 [28672, 1028, 520, 65, 56, 7] 13 14 (by decide) rfl c2109

theorem c2111 : goal 26 67098181 6 9 3 2 4 [262208, 197120, 36864, 28672, 1028, 65, 7] :=
  @splitRule 26 67098181 6 8 3 2 4 [262208, 197120, 36864, 28672, 1028, 65, 7] 1573888 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1334 (by decide) (by decide) (by decide)) p1335

theorem c2112 : goal 26 67098181 6 10 3 2 4 [197120, 36864, 28672, 1028, 65, 7] :=
  @splitRule 26 67098181 6 9 3 2 4 [197120, 36864, 28672, 1028, 65, 7] 262208 (by decide +kernel) p1333 c2111

theorem c2113 : goal 26 67098181 6 11 4 3 4 [36864, 28672, 1028, 65, 7] :=
  @splitRule 26 67098181 6 10 4 3 4 [36864, 28672, 1028, 65, 7] 197120 (by decide +kernel) p1155 c2112

theorem c2114 : goal 26 67098189 7 11 4 3 4 [36864, 28672, 1028, 520, 65, 56, 7] :=
  @pinRule 26 67098189 6 11 4 3 4 [36864, 28672, 1028, 520, 65, 56, 7] 3 rfl c2113

theorem c2115 : goal 26 67106413 7 9 3 2 4 [393728, 65600, 8224, 36864, 28672, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67106413 7 8 3 2 4 [393728, 65600, 8224, 36864, 28672, 1028, 520, 65, 56, 7] 33792 (by decide +kernel) p1338 (expand (k' := 3) (z' := 2) (w' := 4) p1339 (by decide) (by decide) (by decide))

theorem c2116 : goal 26 67106413 7 10 4 3 4 [65600, 8224, 36864, 28672, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67106413 7 9 4 3 4 [65600, 8224, 36864, 28672, 1028, 520, 65, 56, 7] 393728 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1337 (by decide) (by decide) (by decide)) c2115

theorem c2117 : goal 26 67106413 7 11 4 3 4 [8224, 36864, 28672, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67106413 7 10 4 3 4 [8224, 36864, 28672, 1028, 520, 65, 56, 7] 65600 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1336 (by decide) (by decide) (by decide)) c2116

theorem c2118 : goal 26 67106413 7 12 4 3 4 [36864, 28672, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67106413 7 11 4 3 4 [36864, 28672, 1028, 520, 65, 56, 7] 8224 (by decide +kernel) c2114 c2117

theorem c2119 : goal 26 67106413 7 13 4 3 4 [28672, 1028, 520, 65, 56, 7] :=
  @splitRule 26 67106413 7 12 4 3 4 [28672, 1028, 520, 65, 56, 7] 36864 (by decide +kernel) c2110 c2118

theorem c2120 : goal 26 67106413 7 14 5 4 4 [1028, 520, 65, 56, 7] :=
  @splitRule 26 67106413 7 13 5 4 4 [1028, 520, 65, 56, 7] 28672 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c2106 (by decide) (by decide) (by decide)) c2119

theorem c2121 : goal 26 67106541 8 14 5 4 4 [1028, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67106541 7 14 5 4 4 [1028, 520, 384, 192, 65, 56, 7] 7 rfl c2120

theorem c2122 : goal 26 67103616 5 10 4 3 4 [33280, 25088, 2304, 384] :=
  @splitRule 26 67103616 5 9 4 3 4 [33280, 25088, 2304, 384] 8320 (by decide +kernel) p1342 (expand (k' := 4) (z' := 3) (w' := 4) p1343 (by decide) (by decide) (by decide))

theorem c2123 : goal 26 67103616 5 11 4 3 4 [25088, 2304, 384] :=
  @splitRule 26 67103616 5 10 4 3 4 [25088, 2304, 384] 33280 (by decide +kernel) p1341 c2122

theorem c2124 : goal 26 67103616 5 12 5 4 4 [2304, 384] :=
  @splitRule 26 67103616 5 11 5 4 4 [2304, 384] 25088 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1340 (by decide) (by decide) (by decide)) c2123

theorem c2125 : goal 26 67103624 6 12 5 4 4 [2304, 520, 384, 56] :=
  @pinRule 26 67103624 5 12 5 4 4 [2304, 520, 384, 56] 3 rfl c2124

theorem c2126 : goal 26 67083816 5 9 3 3 4 [394240, 100352, 5152, 520, 56] :=
  @splitRule 26 67083816 5 8 3 3 4 [394240, 100352, 5152, 520, 56] 524320 (by decide +kernel) p1346 (expand (k' := 3) (z' := 3) (w' := 4) p1347 (by decide) (by decide) (by decide))

theorem c2127 : goal 26 67083816 5 10 4 4 4 [100352, 5152, 520, 56] :=
  @splitRule 26 67083816 5 9 4 4 4 [100352, 5152, 520, 56] 394240 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1345 (by decide) (by decide) (by decide)) c2126

theorem c2128 : goal 26 67083816 5 11 5 5 4 [5152, 520, 56] :=
  @splitRule 26 67083816 5 10 5 5 4 [5152, 520, 56] 100352 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) p1344 (by decide) (by decide) (by decide)) c2127

theorem c2129 : goal 26 67084072 6 11 5 5 4 [5152, 2304, 520, 384, 56] :=
  @pinRule 26 67084072 5 11 5 5 4 [5152, 2304, 520, 384, 56] 8 rfl c2128

theorem c2130 : goal 26 67009952 5 9 3 3 4 [401408, 24704, 5152, 2304, 384] :=
  @splitRule 26 67009952 5 8 3 3 4 [401408, 24704, 5152, 2304, 384] 524416 (by decide +kernel) p1349 (expand (k' := 3) (z' := 3) (w' := 4) p1350 (by decide) (by decide) (by decide))

theorem c2131 : goal 26 67009952 5 10 4 4 4 [24704, 5152, 2304, 384] :=
  @splitRule 26 67009952 5 9 4 4 4 [24704, 5152, 2304, 384] 401408 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1348 (by decide) (by decide) (by decide)) c2130

theorem c2132 : goal 26 67009960 6 10 4 4 4 [24704, 5152, 2304, 520, 384, 56] :=
  @pinRule 26 67009960 5 10 4 4 4 [24704, 5152, 2304, 520, 384, 56] 3 rfl c2131

theorem c2133 : goal 26 67105448 5 9 4 3 4 [98816, 24704, 5152, 520, 56] :=
  @splitRule 26 67105448 5 8 4 3 4 [98816, 24704, 5152, 520, 56] 397312 (by decide +kernel) p1351 (expand (k' := 3) (z' := 2) (w' := 4) p1352 (by decide) (by decide) (by decide))

theorem c2134 : goal 26 67105704 6 9 4 3 4 [98816, 24704, 5152, 2304, 520, 384, 56] :=
  @pinRule 26 67105704 5 9 4 3 4 [98816, 24704, 5152, 2304, 520, 384, 56] 8 rfl c2133

theorem c2135 : goal 26 67108776 6 9 4 3 4 [3072, 98816, 24704, 5152, 2304, 520, 384, 56] :=
  @splitRule 26 67108776 6 8 4 3 4 [3072, 98816, 24704, 5152, 2304, 520, 384, 56] 1024 (by decide +kernel) p1353 (expand (k' := 4) (z' := 3) (w' := 4) p1354 (by decide) (by decide) (by decide))

theorem c2136 : goal 26 67108776 6 10 4 3 4 [98816, 24704, 5152, 2304, 520, 384, 56] :=
  @splitRule 26 67108776 6 9 4 3 4 [98816, 24704, 5152, 2304, 520, 384, 56] 3072 (by decide +kernel) c2134 c2135

theorem c2137 : goal 26 67108776 6 11 5 4 4 [24704, 5152, 2304, 520, 384, 56] :=
  @splitRule 26 67108776 6 10 5 4 4 [24704, 5152, 2304, 520, 384, 56] 98816 (by decide +kernel) c2132 c2136

theorem c2138 : goal 26 67108776 6 12 6 5 4 [5152, 2304, 520, 384, 56] :=
  @splitRule 26 67108776 6 11 6 5 4 [5152, 2304, 520, 384, 56] 24704 (by decide +kernel) c2129 c2137

theorem c2139 : goal 26 67108776 6 13 7 6 4 [2304, 520, 384, 56] :=
  @splitRule 26 67108776 6 12 7 6 4 [2304, 520, 384, 56] 5152 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c2125 (by decide) (by decide) (by decide)) c2138

theorem c2140 : goal 26 67108840 7 13 7 6 4 [2304, 520, 384, 192, 65, 56] :=
  @pinRule 26 67108840 6 13 7 6 4 [2304, 520, 384, 192, 65, 56] 6 rfl c2139

theorem c2141 : goal 26 67108844 8 13 7 6 4 [2304, 1028, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67108844 7 13 7 6 4 [2304, 1028, 520, 384, 192, 65, 56, 7] 2 rfl c2140

theorem c2142 : goal 26 67107368 4 9 6 4 4 [30720, 520, 56] :=
  @splitRule 26 67107368 4 8 6 4 4 [30720, 520, 56] 229408 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1356 (by decide) (by decide) (by decide)) p1357

theorem c2143 : goal 26 67107368 4 10 7 5 4 [520, 56] :=
  @splitRule 26 67107368 4 9 7 5 4 [520, 56] 30720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p1355 (by decide) (by decide) (by decide)) c2142

theorem c2144 : goal 26 67107624 5 11 7 5 4 [2304, 520, 56] :=
  @pairRule 26 67107624 4 10 7 5 4 [2304, 520, 56] 8 11 (by decide) rfl c2143

theorem c2145 : goal 26 67107752 6 11 7 5 4 [2304, 520, 384, 192, 56] :=
  @pinRule 26 67107752 5 11 7 5 4 [2304, 520, 384, 192, 56] 7 rfl c2144

theorem c2146 : goal 26 67107712 4 9 6 4 4 [29184, 2304, 384] :=
  @splitRule 26 67107712 4 8 6 4 4 [29184, 2304, 384] 229504 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1359 (by decide) (by decide) (by decide)) p1360

theorem c2147 : goal 26 67107712 4 10 7 5 4 [2304, 384] :=
  @splitRule 26 67107712 4 9 7 5 4 [2304, 384] 29184 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p1358 (by decide) (by decide) (by decide)) c2146

theorem c2148 : goal 26 67107776 5 10 7 5 4 [1088, 2304, 384, 192] :=
  @pinRule 26 67107776 4 10 7 5 4 [1088, 2304, 384, 192] 6 rfl c2147

theorem c2149 : goal 26 67107784 6 10 7 5 4 [1088, 2304, 520, 384, 192, 56] :=
  @pinRule 26 67107784 5 10 7 5 4 [1088, 2304, 520, 384, 192, 56] 3 rfl c2148

theorem c2150 : goal 26 67107776 4 9 6 4 4 [2304, 384, 192] :=
  @splitRule 26 67107776 4 8 6 4 4 [2304, 384, 192] 4672 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1361 (by decide) (by decide) (by decide)) p1362

theorem c2151 : goal 26 67108800 5 9 6 4 4 [1056, 1088, 2304, 384, 192] :=
  @pinRule 26 67108800 4 9 6 4 4 [1056, 1088, 2304, 384, 192] 10 rfl c2150

theorem c2152 : goal 26 67108808 6 9 6 4 4 [1056, 1088, 2304, 520, 384, 192, 56] :=
  @pinRule 26 67108808 5 9 6 4 4 [1056, 1088, 2304, 520, 384, 192, 56] 3 rfl c2151

theorem c2153 : goal 26 67108840 6 10 6 4 4 [1056, 1088, 2304, 520, 384, 192, 56] :=
  @splitRule 26 67108840 6 9 6 4 4 [1056, 1088, 2304, 520, 384, 192, 56] 32 (by decide +kernel) c2152 (expand (k' := 6) (z' := 4) (w' := 4) p1363 (by decide) (by decide) (by decide))

theorem c2154 : goal 26 67108840 6 11 7 5 4 [1088, 2304, 520, 384, 192, 56] :=
  @splitRule 26 67108840 6 10 7 5 4 [1088, 2304, 520, 384, 192, 56] 1056 (by decide +kernel) c2149 (expand (k' := 7) (z' := 5) (w' := 4) c2153 (by decide) (by decide) (by decide))

theorem c2155 : goal 26 67108840 6 12 7 5 4 [2304, 520, 384, 192, 56] :=
  @splitRule 26 67108840 6 11 7 5 4 [2304, 520, 384, 192, 56] 1088 (by decide +kernel) c2145 c2154

theorem c2156 : goal 26 67108844 7 13 7 5 4 [2304, 1028, 520, 384, 192, 56] :=
  @pairRule 26 67108844 6 12 7 5 4 [2304, 1028, 520, 384, 192, 56] 2 10 (by decide) rfl c2155

theorem c2157 : goal 26 67108845 8 13 7 5 4 [1, 2304, 1028, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67108845 7 13 7 5 4 [1, 2304, 1028, 520, 384, 192, 65, 56, 7] 0 rfl c2156

theorem c2158 : goal 26 67108845 8 14 7 6 4 [2304, 1028, 520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108845 8 13 7 6 4 [2304, 1028, 520, 384, 192, 65, 56, 7] 1 (by decide +kernel) c2141 (expand (k' := 7) (z' := 6) (w' := 4) c2157 (by decide) (by decide) (by decide))

theorem c2159 : goal 26 67108845 8 15 7 6 4 [1028, 520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108845 8 14 7 6 4 [1028, 520, 384, 192, 65, 56, 7] 2304 (by decide +kernel) (expand (k' := 7) (z' := 6) (w' := 4) c2121 (by decide) (by decide) (by decide)) c2158

theorem c2160 : goal 26 67108845 8 16 7 7 4 [520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108845 8 15 7 7 4 [520, 384, 192, 65, 56, 7] 1028 (by decide +kernel) c2102 (expand (k' := 7) (z' := 7) (w' := 4) c2159 (by decide) (by decide) (by decide))

theorem c2161 : goal 26 66847359 6 11 3 3 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 66847359 6 10 3 3 4 [18, 520, 65, 56, 7] 64 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1365 (by decide) (by decide) (by decide)) p1366

theorem c2162 : goal 26 66978431 7 12 3 3 4 [393216, 18, 520, 65, 56, 7] :=
  @pairRule 26 66978431 6 11 3 3 4 [393216, 18, 520, 65, 56, 7] 17 18 (by decide) rfl c2161

theorem c2163 : goal 26 66978431 7 13 3 3 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 66978431 7 12 3 3 4 [18, 520, 65, 56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1364 (by decide) (by decide) (by decide)) c2162

theorem c2164 : goal 26 66912895 6 9 3 2 4 [65540, 851968, 18, 520, 65, 56, 7] :=
  @splitRule 26 66912895 6 8 3 2 4 [65540, 851968, 18, 520, 65, 56, 7] 544 (by decide +kernel) p1369 (expand (k' := 3) (z' := 2) (w' := 4) p1370 (by decide) (by decide) (by decide))

theorem c2165 : goal 26 66912895 6 10 3 2 4 [851968, 18, 520, 65, 56, 7] :=
  @splitRule 26 66912895 6 9 3 2 4 [851968, 18, 520, 65, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1368 (by decide) (by decide) (by decide)) c2164

theorem c2166 : goal 26 66912895 6 11 4 3 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 66912895 6 10 4 3 4 [18, 520, 65, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1367 (by decide) (by decide) (by decide)) c2165

theorem c2167 : goal 26 66945663 7 12 4 3 4 [114688, 18, 520, 65, 56, 7] :=
  @pairRule 26 66945663 6 11 4 3 4 [114688, 18, 520, 65, 56, 7] 15 16 (by decide) rfl c2166

theorem c2168 : goal 26 66978431 6 9 3 2 4 [131076, 917504, 18, 520, 65, 56, 7] :=
  @splitRule 26 66978431 6 8 3 2 4 [131076, 917504, 18, 520, 65, 56, 7] 544 (by decide +kernel) p1372 (expand (k' := 3) (z' := 2) (w' := 4) p1373 (by decide) (by decide) (by decide))

theorem c2169 : goal 26 66978431 6 10 3 2 4 [917504, 18, 520, 65, 56, 7] :=
  @splitRule 26 66978431 6 9 3 2 4 [917504, 18, 520, 65, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1371 (by decide) (by decide) (by decide)) c2168

theorem c2170 : goal 26 66978431 6 11 4 3 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 66978431 6 10 4 3 4 [18, 520, 65, 56, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1367 (by decide) (by decide) (by decide)) c2169

theorem c2171 : goal 26 66994815 7 11 4 3 4 [147456, 114688, 18, 520, 65, 56, 7] :=
  @pinRule 26 66994815 6 11 4 3 4 [147456, 114688, 18, 520, 65, 56, 7] 14 rfl c2170

theorem c2172 : goal 26 67043967 5 9 4 3 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 67043967 5 8 4 3 4 [18, 520, 65, 56, 7] 96 (by decide +kernel) p1374 (expand (k' := 4) (z' := 3) (w' := 4) p1375 (by decide) (by decide) (by decide))

theorem c2173 : goal 26 67060351 6 10 4 3 4 [147456, 18, 520, 65, 56, 7] :=
  @pairRule 26 67060351 5 9 4 3 4 [147456, 18, 520, 65, 56, 7] 14 17 (by decide) rfl c2172

theorem c2174 : goal 26 67093119 7 11 4 3 4 [98304, 147456, 114688, 18, 520, 65, 56, 7] :=
  @pairRule 26 67093119 6 10 4 3 4 [98304, 147456, 114688, 18, 520, 65, 56, 7] 15 16 (by decide) rfl c2173

theorem c2175 : goal 26 67093119 7 12 4 3 4 [147456, 114688, 18, 520, 65, 56, 7] :=
  @splitRule 26 67093119 7 11 4 3 4 [147456, 114688, 18, 520, 65, 56, 7] 98304 (by decide +kernel) c2171 c2174

theorem c2176 : goal 26 67093119 7 13 4 3 4 [114688, 18, 520, 65, 56, 7] :=
  @splitRule 26 67093119 7 12 4 3 4 [114688, 18, 520, 65, 56, 7] 147456 (by decide +kernel) c2167 c2175

theorem c2177 : goal 26 67093119 7 14 5 4 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 67093119 7 13 5 4 4 [18, 520, 65, 56, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c2163 (by decide) (by decide) (by decide)) c2176

theorem c2178 : goal 26 67043963 6 10 2 2 4 [65600, 18, 520, 65, 56, 7] :=
  @splitRule 26 67043963 6 9 2 2 4 [65600, 18, 520, 65, 56, 7] 196608 (by decide +kernel) p1377 p1378

theorem c2179 : goal 26 67043963 6 11 2 2 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 67043963 6 10 2 2 4 [18, 520, 65, 56, 7] 65600 (by decide +kernel) p1376 c2178

theorem c2180 : goal 26 67084927 6 9 4 2 4 [65538, 544, 40964, 18, 520, 65, 56, 7] :=
  @splitRule 26 67084927 6 8 4 2 4 [65538, 544, 40964, 18, 520, 65, 56, 7] 131080 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p1381 (by decide) (by decide) (by decide)) p1382

theorem c2181 : goal 26 67084927 6 10 4 3 4 [544, 40964, 18, 520, 65, 56, 7] :=
  @splitRule 26 67084927 6 9 4 3 4 [544, 40964, 18, 520, 65, 56, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1380 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c2180 (by decide) (by decide) (by decide))

theorem c2182 : goal 26 67084927 6 11 5 4 4 [40964, 18, 520, 65, 56, 7] :=
  @splitRule 26 67084927 6 10 5 4 4 [40964, 18, 520, 65, 56, 7] 544 (by decide +kernel) p1379 (expand (k' := 5) (z' := 4) (w' := 4) c2181 (by decide) (by decide) (by decide))

theorem c2183 : goal 26 67084927 6 12 6 5 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 67084927 6 11 6 5 4 [18, 520, 65, 56, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c2179 (by decide) (by decide) (by decide)) c2182

theorem c2184 : goal 26 67089023 7 13 6 5 4 [14336, 18, 520, 65, 56, 7] :=
  @pairRule 26 67089023 6 12 6 5 4 [14336, 18, 520, 65, 56, 7] 12 13 (by decide) rfl c2183

theorem c2185 : goal 26 67093050 5 11 4 3 4 [18, 520, 56] :=
  @splitRule 26 67093050 5 10 4 3 4 [18, 520, 56] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1383 (by decide) (by decide) (by decide)) p1384

theorem c2186 : goal 26 67095098 6 11 4 3 4 [18432, 14336, 18, 520, 56] :=
  @pinRule 26 67095098 5 11 4 3 4 [18432, 14336, 18, 520, 56] 11 rfl c2185

theorem c2187 : goal 26 67107386 6 12 5 3 4 [18432, 14336, 18, 520, 56] :=
  @splitRule 26 67107386 6 11 5 3 4 [18432, 14336, 18, 520, 56] 12288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c2186 (by decide) (by decide) (by decide)) p1385

theorem c2188 : goal 26 67107387 7 12 5 3 4 [18432, 14336, 18, 520, 65, 56, 7] :=
  @pinRule 26 67107387 6 12 5 3 4 [18432, 14336, 18, 520, 65, 56, 7] 0 rfl c2187

theorem c2189 : goal 26 66978399 6 10 3 3 4 [68, 18, 520, 65, 56, 7] :=
  @splitRule 26 66978399 6 9 3 3 4 [68, 18, 520, 65, 56, 7] 1 (by decide +kernel) p1386 p1387

theorem c2190 : goal 26 67060351 6 9 2 2 4 [131584, 81952, 68, 18, 520, 65, 56, 7] :=
  @splitRule 26 67060351 6 8 2 2 4 [131584, 81952, 68, 18, 520, 65, 56, 7] 16392 (by decide +kernel) p1389 p1390

theorem c2191 : goal 26 67060351 6 10 2 2 4 [81952, 68, 18, 520, 65, 56, 7] :=
  @splitRule 26 67060351 6 9 2 2 4 [81952, 68, 18, 520, 65, 56, 7] 131584 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1388 (by decide) (by decide) (by decide)) c2190

theorem c2192 : goal 26 67060351 6 11 4 3 4 [68, 18, 520, 65, 56, 7] :=
  @splitRule 26 67060351 6 10 4 3 4 [68, 18, 520, 65, 56, 7] 81952 (by decide +kernel) c2189 (expand (k' := 3) (z' := 2) (w' := 4) c2191 (by decide) (by decide) (by decide))

theorem c2193 : goal 26 67062399 7 11 4 3 4 [68, 18432, 14336, 18, 520, 65, 56, 7] :=
  @pinRule 26 67062399 6 11 4 3 4 [68, 18432, 14336, 18, 520, 65, 56, 7] 11 rfl c2192

theorem c2194 : goal 26 67023487 6 10 4 3 4 [45056, 68, 18, 520, 65, 56, 7] :=
  @splitRule 26 67023487 6 9 4 3 4 [45056, 68, 18, 520, 65, 56, 7] 33 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1391 (by decide) (by decide) (by decide)) p1392

theorem c2195 : goal 26 67025535 7 10 4 3 4 [45056, 68, 18432, 14336, 18, 520, 65, 56, 7] :=
  @pinRule 26 67025535 6 10 4 3 4 [45056, 68, 18432, 14336, 18, 520, 65, 56, 7] 11 rfl c2194

theorem c2196 : goal 26 67107455 7 10 4 3 4 [81920, 45056, 68, 18432, 14336, 18, 520, 65, 56, 7] :=
  @splitRule 26 67107455 7 9 4 3 4 [81920, 45056, 68, 18432, 14336, 18, 520, 65, 56, 7] 2049 (by decide +kernel) p1393 (expand (k' := 4) (z' := 3) (w' := 4) p1394 (by decide) (by decide) (by decide))

theorem c2197 : goal 26 67107455 7 11 4 3 4 [45056, 68, 18432, 14336, 18, 520, 65, 56, 7] :=
  @splitRule 26 67107455 7 10 4 3 4 [45056, 68, 18432, 14336, 18, 520, 65, 56, 7] 81920 (by decide +kernel) c2195 c2196

theorem c2198 : goal 26 67107455 7 12 5 4 4 [68, 18432, 14336, 18, 520, 65, 56, 7] :=
  @splitRule 26 67107455 7 11 5 4 4 [68, 18432, 14336, 18, 520, 65, 56, 7] 45056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c2193 (by decide) (by decide) (by decide)) c2197

theorem c2199 : goal 26 67107455 7 13 5 4 4 [18432, 14336, 18, 520, 65, 56, 7] :=
  @splitRule 26 67107455 7 12 5 4 4 [18432, 14336, 18, 520, 65, 56, 7] 68 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c2188 (by decide) (by decide) (by decide)) c2198

theorem c2200 : goal 26 67107455 7 14 6 5 4 [14336, 18, 520, 65, 56, 7] :=
  @splitRule 26 67107455 7 13 6 5 4 [14336, 18, 520, 65, 56, 7] 18432 (by decide +kernel) c2184 (expand (k' := 6) (z' := 5) (w' := 4) c2199 (by decide) (by decide) (by decide))

theorem c2201 : goal 26 67107455 7 15 7 6 4 [18, 520, 65, 56, 7] :=
  @splitRule 26 67107455 7 14 7 6 4 [18, 520, 65, 56, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c2177 (by decide) (by decide) (by decide)) c2200

theorem c2202 : goal 26 67107583 8 15 7 6 4 [18, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67107583 7 15 7 6 4 [18, 520, 384, 192, 65, 56, 7] 7 rfl c2201

theorem c2203 : goal 26 67100695 5 12 6 5 4 [18, 7] :=
  @splitRule 26 67100695 5 11 6 5 4 [18, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1395 (by decide) (by decide) (by decide)) c1923

theorem c2204 : goal 26 67100703 6 12 6 5 4 [18, 520, 56, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [18, 520, 56, 7] 3 rfl c2203

theorem c2205 : goal 26 67092511 5 10 5 4 4 [114688, 18, 56, 7] :=
  @splitRule 26 67092511 5 9 5 4 4 [114688, 18, 56, 7] 393217 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1396 (by decide) (by decide) (by decide)) p1397

theorem c2206 : goal 26 67092511 5 11 6 5 4 [18, 56, 7] :=
  @splitRule 26 67092511 5 10 6 5 4 [18, 56, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1926 (by decide) (by decide) (by decide)) c2205

theorem c2207 : goal 26 67093023 6 11 6 5 4 [4608, 18, 520, 56, 7] :=
  @pinRule 26 67093023 5 11 6 5 4 [4608, 18, 520, 56, 7] 9 rfl c2206

theorem c2208 : goal 26 67104791 5 10 6 4 4 [12288, 4608, 18, 7] :=
  @pinRule 26 67104791 4 10 6 4 4 [12288, 4608, 18, 7] 12 rfl c1930

theorem c2209 : goal 26 67104799 6 10 6 4 4 [12288, 4608, 18, 520, 56, 7] :=
  @pinRule 26 67104799 5 10 6 4 4 [12288, 4608, 18, 520, 56, 7] 3 rfl c2208

theorem c2210 : goal 26 67105311 6 10 6 4 4 [512, 12288, 4608, 18, 520, 56, 7] :=
  @pinRule 26 67105311 5 10 6 4 4 [512, 12288, 4608, 18, 520, 56, 7] 9 rfl c1934

theorem c2211 : goal 26 67105311 6 11 6 4 4 [12288, 4608, 18, 520, 56, 7] :=
  @splitRule 26 67105311 6 10 6 4 4 [12288, 4608, 18, 520, 56, 7] 512 (by decide +kernel) c2209 c2210

theorem c2212 : goal 26 67105311 6 12 6 5 4 [4608, 18, 520, 56, 7] :=
  @splitRule 26 67105311 6 11 6 5 4 [4608, 18, 520, 56, 7] 12288 (by decide +kernel) c2207 (expand (k' := 6) (z' := 5) (w' := 4) c2211 (by decide) (by decide) (by decide))

theorem c2213 : goal 26 67105311 6 13 6 5 4 [18, 520, 56, 7] :=
  @splitRule 26 67105311 6 12 6 5 4 [18, 520, 56, 7] 4608 (by decide +kernel) c2204 c2212

theorem c2214 : goal 26 67105375 7 13 6 5 4 [18, 520, 192, 65, 56, 7] :=
  @pinRule 26 67105375 6 13 6 5 4 [18, 520, 192, 65, 56, 7] 6 rfl c2213

theorem c2215 : goal 26 67092567 5 11 4 3 4 [18, 65, 7] :=
  @splitRule 26 67092567 5 10 4 3 4 [18, 65, 7] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1398 (by decide) (by decide) (by decide)) p1230

theorem c2216 : goal 26 67092695 6 11 4 3 4 [2176, 18, 192, 65, 7] :=
  @pinRule 26 67092695 5 11 4 3 4 [2176, 18, 192, 65, 7] 7 rfl c2215

theorem c2217 : goal 26 67102935 6 12 4 3 4 [2176, 18, 192, 65, 7] :=
  @splitRule 26 67102935 6 11 4 3 4 [2176, 18, 192, 65, 7] 10240 (by decide +kernel) c2216 c1946

theorem c2218 : goal 26 67102943 7 12 4 3 4 [2176, 18, 520, 192, 65, 56, 7] :=
  @pinRule 26 67102943 6 12 4 3 4 [2176, 18, 520, 192, 65, 56, 7] 3 rfl c2217

theorem c2219 : goal 26 67105371 6 11 6 4 4 [4608, 18, 520, 65, 56, 7] :=
  @splitRule 26 67105371 6 10 6 4 4 [4608, 18, 520, 65, 56, 7] 2 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p1399 (by decide) (by decide) (by decide)) p1400

theorem c2220 : goal 26 67105499 7 11 6 4 4 [4608, 2176, 18, 520, 192, 65, 56, 7] :=
  @pinRule 26 67105499 6 11 6 4 4 [4608, 2176, 18, 520, 192, 65, 56, 7] 7 rfl c2219

theorem c2221 : goal 26 67103431 6 10 6 4 4 [2052, 4608, 2176, 520, 192, 65, 7] :=
  @pinRule 26 67103431 5 10 6 4 4 [2052, 4608, 2176, 520, 192, 65, 7] 9 rfl c1951

theorem c2222 : goal 26 67103447 7 10 6 4 4 [2052, 4608, 2176, 18, 520, 192, 65, 56, 7] :=
  @pinRule 26 67103447 6 10 6 4 4 [2052, 4608, 2176, 18, 520, 192, 65, 56, 7] 4 rfl c2221

theorem c2223 : goal 26 67107551 7 9 4 2 4 [8320, 4104, 2052, 4608, 2176, 18, 520, 192, 65, 56, 7] :=
  @splitRule 26 67107551 7 8 4 2 4 [8320, 4104, 2052, 4608, 2176, 18, 520, 192, 65, 56, 7] 64 (by decide +kernel) p1402 p1403

theorem c2224 : goal 26 67107551 7 10 5 3 4 [4104, 2052, 4608, 2176, 18, 520, 192, 65, 56, 7] :=
  @splitRule 26 67107551 7 9 5 3 4 [4104, 2052, 4608, 2176, 18, 520, 192, 65, 56, 7] 8320 (by decide +kernel) p1401 (expand (k' := 5) (z' := 3) (w' := 4) c2223 (by decide) (by decide) (by decide))

theorem c2225 : goal 26 67107551 7 11 6 4 4 [2052, 4608, 2176, 18, 520, 192, 65, 56, 7] :=
  @splitRule 26 67107551 7 10 6 4 4 [2052, 4608, 2176, 18, 520, 192, 65, 56, 7] 4104 (by decide +kernel) c2222 (expand (k' := 6) (z' := 4) (w' := 4) c2224 (by decide) (by decide) (by decide))

theorem c2226 : goal 26 67107551 7 12 6 4 4 [4608, 2176, 18, 520, 192, 65, 56, 7] :=
  @splitRule 26 67107551 7 11 6 4 4 [4608, 2176, 18, 520, 192, 65, 56, 7] 2052 (by decide +kernel) c2220 c2225

theorem c2227 : goal 26 67107551 7 13 6 4 4 [2176, 18, 520, 192, 65, 56, 7] :=
  @splitRule 26 67107551 7 12 6 4 4 [2176, 18, 520, 192, 65, 56, 7] 4608 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c2218 (by decide) (by decide) (by decide)) c2226

theorem c2228 : goal 26 67107551 7 14 6 5 4 [18, 520, 192, 65, 56, 7] :=
  @splitRule 26 67107551 7 13 6 5 4 [18, 520, 192, 65, 56, 7] 2176 (by decide +kernel) c2214 (expand (k' := 6) (z' := 5) (w' := 4) c2227 (by decide) (by decide) (by decide))

theorem c2229 : goal 26 67107807 8 14 6 5 4 [1280, 18, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67107807 7 14 6 5 4 [1280, 18, 520, 384, 192, 65, 56, 7] 8 rfl c2228

theorem c2230 : goal 26 67094072 5 11 4 3 4 [1056, 520, 56] :=
  @splitRule 26 67094072 5 10 4 3 4 [1056, 520, 56] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1404 (by decide) (by decide) (by decide)) p1405

theorem c2231 : goal 26 67094328 6 11 4 3 4 [1056, 1280, 520, 384, 56] :=
  @pinRule 26 67094328 5 11 4 3 4 [1056, 1280, 520, 384, 56] 8 rfl c2230

theorem c2232 : goal 26 67102112 5 10 4 3 4 [8320, 1056, 1280, 384] :=
  @splitRule 26 67102112 5 9 4 3 4 [8320, 1056, 1280, 384] 16416 (by decide +kernel) p1406 (expand (k' := 4) (z' := 3) (w' := 4) p1407 (by decide) (by decide) (by decide))

theorem c2233 : goal 26 67102120 6 10 4 3 4 [8320, 1056, 1280, 520, 384, 56] :=
  @pinRule 26 67102120 5 10 4 3 4 [8320, 1056, 1280, 520, 384, 56] 3 rfl c2232

theorem c2234 : goal 26 67102648 6 9 4 3 4 [16392, 528, 8320, 1056, 1280, 520, 384, 56] :=
  @splitRule 26 67102648 6 8 4 3 4 [16392, 528, 8320, 1056, 1280, 520, 384, 56] 16 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1409 (by decide) (by decide) (by decide)) p1410

theorem c2235 : goal 26 67102648 6 10 4 3 4 [528, 8320, 1056, 1280, 520, 384, 56] :=
  @splitRule 26 67102648 6 9 4 3 4 [528, 8320, 1056, 1280, 520, 384, 56] 16392 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1408 (by decide) (by decide) (by decide)) c2234

theorem c2236 : goal 26 67102648 6 11 4 3 4 [8320, 1056, 1280, 520, 384, 56] :=
  @splitRule 26 67102648 6 10 4 3 4 [8320, 1056, 1280, 520, 384, 56] 528 (by decide +kernel) c2233 c2235

theorem c2237 : goal 26 67102648 6 12 4 3 4 [1056, 1280, 520, 384, 56] :=
  @splitRule 26 67102648 6 11 4 3 4 [1056, 1280, 520, 384, 56] 8320 (by decide +kernel) c2231 c2236

theorem c2238 : goal 26 67102650 7 12 4 3 4 [1056, 1280, 18, 520, 384, 56, 7] :=
  @pinRule 26 67102650 6 12 4 3 4 [1056, 1280, 18, 520, 384, 56, 7] 1 rfl c2237

theorem c2239 : goal 26 67100086 6 9 4 3 4 [2176, 16416, 6148, 1056, 1280, 18, 384, 7] :=
  @splitRule 26 67100086 6 8 4 3 4 [2176, 16416, 6148, 1056, 1280, 18, 384, 7] 32788 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1413 (by decide) (by decide) (by decide)) p1414

theorem c2240 : goal 26 67100086 6 10 4 3 4 [16416, 6148, 1056, 1280, 18, 384, 7] :=
  @splitRule 26 67100086 6 9 4 3 4 [16416, 6148, 1056, 1280, 18, 384, 7] 2176 (by decide +kernel) p1412 c2239

theorem c2241 : goal 26 67100086 6 11 4 3 4 [6148, 1056, 1280, 18, 384, 7] :=
  @splitRule 26 67100086 6 10 4 3 4 [6148, 1056, 1280, 18, 384, 7] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1411 (by decide) (by decide) (by decide)) c2240

theorem c2242 : goal 26 67100094 7 11 4 3 4 [6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @pinRule 26 67100094 6 11 4 3 4 [6148, 1056, 1280, 18, 520, 384, 56, 7] 3 rfl c2241

theorem c2243 : goal 26 67099710 5 9 4 3 4 [18440, 6148, 1056, 18, 56, 7] :=
  @splitRule 26 67099710 5 8 4 3 4 [18440, 6148, 1056, 18, 56, 7] 5120 (by decide +kernel) p1415 (expand (k' := 4) (z' := 3) (w' := 4) p1256 (by decide) (by decide) (by decide))

theorem c2244 : goal 26 67099710 5 10 5 4 4 [6148, 1056, 18, 56, 7] :=
  @splitRule 26 67099710 5 9 5 4 4 [6148, 1056, 18, 56, 7] 18440 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1254 (by decide) (by decide) (by decide)) c2243

theorem c2245 : goal 26 67100222 6 10 5 4 4 [8704, 6148, 1056, 18, 520, 56, 7] :=
  @pinRule 26 67100222 5 10 5 4 4 [8704, 6148, 1056, 18, 520, 56, 7] 9 rfl c2244

theorem c2246 : goal 26 67100478 7 10 5 4 4 [8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @pinRule 26 67100478 6 10 5 4 4 [8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] 8 rfl c2245

theorem c2247 : goal 26 67108780 6 9 5 3 4 [8320, 8704, 6148, 1056, 1280, 520, 384, 56] :=
  @splitRule 26 67108780 6 8 5 3 4 [8320, 8704, 6148, 1056, 1280, 520, 384, 56] 114692 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1416 (by decide) (by decide) (by decide)) p1417

theorem c2248 : goal 26 67108782 7 9 5 3 4 [8320, 8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @pinRule 26 67108782 6 9 5 3 4 [8320, 8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] 1 rfl c2247

theorem c2249 : goal 26 67108782 6 9 5 3 4 [8320, 8704, 6148, 1056, 1280, 520, 384, 7] :=
  @splitRule 26 67108782 6 8 5 3 4 [8320, 8704, 6148, 1056, 1280, 520, 384, 7] 51208 (by decide +kernel) p1418 p1419

theorem c2250 : goal 26 67108798 7 9 5 3 4 [16, 8320, 8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @pinRule 26 67108798 6 9 5 3 4 [16, 8320, 8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] 4 rfl c2249

theorem c2251 : goal 26 67108798 7 10 5 3 4 [8320, 8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @splitRule 26 67108798 7 9 5 3 4 [8320, 8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] 16 (by decide +kernel) c2248 c2250

theorem c2252 : goal 26 67108798 7 11 5 4 4 [8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @splitRule 26 67108798 7 10 5 4 4 [8704, 6148, 1056, 1280, 18, 520, 384, 56, 7] 8320 (by decide +kernel) c2246 (expand (k' := 5) (z' := 4) (w' := 4) c2251 (by decide) (by decide) (by decide))

theorem c2253 : goal 26 67108798 7 12 5 4 4 [6148, 1056, 1280, 18, 520, 384, 56, 7] :=
  @splitRule 26 67108798 7 11 5 4 4 [6148, 1056, 1280, 18, 520, 384, 56, 7] 8704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c2242 (by decide) (by decide) (by decide)) c2252

theorem c2254 : goal 26 67108798 7 13 6 5 4 [1056, 1280, 18, 520, 384, 56, 7] :=
  @splitRule 26 67108798 7 12 6 5 4 [1056, 1280, 18, 520, 384, 56, 7] 6148 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c2238 (by decide) (by decide) (by decide)) c2253

theorem c2255 : goal 26 67108862 8 13 6 5 4 [1056, 1280, 18, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67108862 7 13 6 5 4 [1056, 1280, 18, 520, 384, 192, 65, 56, 7] 6 rfl c2254

theorem c2256 : goal 26 67107392 3 10 7 5 4 [] :=
  @splitRule 26 67107392 3 9 7 5 4 [] 6720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) p1420

theorem c2257 : goal 26 67107400 4 11 7 5 4 [520] :=
  @pairRule 26 67107400 3 10 7 5 4 [520] 3 9 (by decide) rfl c2256

theorem c2258 : goal 26 67107416 5 11 7 5 4 [18, 520, 56] :=
  @pinRule 26 67107416 4 11 7 5 4 [18, 520, 56] 4 rfl c2257

theorem c2259 : goal 26 67093050 5 10 4 3 4 [34, 18, 520, 56] :=
  @splitRule 26 67093050 5 9 4 3 4 [34, 18, 520, 56] 16400 (by decide +kernel) p1421 p1422

theorem c2260 : goal 26 67107450 5 9 4 3 4 [80, 14400, 34, 18, 520, 56] :=
  @splitRule 26 67107450 5 8 4 3 4 [80, 14400, 34, 18, 520, 56] 2560 (by decide +kernel) p1424 (expand (k' := 4) (z' := 3) (w' := 4) p1425 (by decide) (by decide) (by decide))

theorem c2261 : goal 26 67107450 5 10 4 3 4 [14400, 34, 18, 520, 56] :=
  @splitRule 26 67107450 5 9 4 3 4 [14400, 34, 18, 520, 56] 80 (by decide +kernel) p1423 c2260

theorem c2262 : goal 26 67107450 5 11 5 4 4 [34, 18, 520, 56] :=
  @splitRule 26 67107450 5 10 5 4 4 [34, 18, 520, 56] 14400 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c2259 (by decide) (by decide) (by decide)) c2261

theorem c2263 : goal 26 67107450 5 12 7 5 4 [18, 520, 56] :=
  @splitRule 26 67107450 5 11 7 5 4 [18, 520, 56] 34 (by decide +kernel) c2258 (expand (k' := 7) (z' := 5) (w' := 4) c2262 (by decide) (by decide) (by decide))

theorem c2264 : goal 26 67108474 6 12 7 5 4 [1056, 1280, 18, 520, 56] :=
  @pinRule 26 67108474 5 12 7 5 4 [1056, 1280, 18, 520, 56] 10 rfl c2263

theorem c2265 : goal 26 67108602 7 12 7 5 4 [1056, 1280, 18, 520, 384, 192, 56] :=
  @pinRule 26 67108602 6 12 7 5 4 [1056, 1280, 18, 520, 384, 192, 56] 7 rfl c2264

theorem c2266 : goal 26 67106622 6 10 5 3 4 [4098, 260, 1056, 1280, 18, 520, 56] :=
  @splitRule 26 67106622 6 9 5 3 4 [4098, 260, 1056, 1280, 18, 520, 56] 4100 (by decide +kernel) p1427 (expand (k' := 5) (z' := 3) (w' := 4) p1428 (by decide) (by decide) (by decide))

theorem c2267 : goal 26 67106622 6 11 6 4 4 [260, 1056, 1280, 18, 520, 56] :=
  @splitRule 26 67106622 6 10 6 4 4 [260, 1056, 1280, 18, 520, 56] 4098 (by decide +kernel) p1426 (expand (k' := 6) (z' := 4) (w' := 4) c2266 (by decide) (by decide) (by decide))

theorem c2268 : goal 26 67106750 7 11 6 4 4 [260, 1056, 1280, 18, 520, 384, 192, 56] :=
  @pinRule 26 67106750 6 11 6 4 4 [260, 1056, 1280, 18, 520, 384, 192, 56] 7 rfl c2267

theorem c2269 : goal 26 67104740 5 9 5 3 4 [2112, 260, 1056, 1280, 384, 192] :=
  @splitRule 26 67104740 5 8 5 3 4 [2112, 260, 1056, 1280, 384, 192] 32 (by decide +kernel) p1429 p1430

theorem c2270 : goal 26 67104748 6 10 5 3 4 [2112, 260, 1056, 1280, 520, 384, 192] :=
  @pairRule 26 67104748 5 9 5 3 4 [2112, 260, 1056, 1280, 520, 384, 192] 3 9 (by decide) rfl c2269

theorem c2271 : goal 26 67104764 7 10 5 3 4 [2112, 260, 1056, 1280, 18, 520, 384, 192, 56] :=
  @pinRule 26 67104764 6 10 5 3 4 [2112, 260, 1056, 1280, 18, 520, 384, 192, 56] 4 rfl c2270

theorem c2272 : goal 26 67108862 7 9 5 3 4 [516, 4098, 2112, 260, 1056, 1280, 18, 520, 384, 192, 56] :=
  @splitRule 26 67108862 7 8 5 3 4 [516, 4098, 2112, 260, 1056, 1280, 18, 520, 384, 192, 56] 20 (by decide +kernel) p1432 (expand (k' := 5) (z' := 3) (w' := 4) p1433 (by decide) (by decide) (by decide))

theorem c2273 : goal 26 67108862 7 10 5 3 4 [4098, 2112, 260, 1056, 1280, 18, 520, 384, 192, 56] :=
  @splitRule 26 67108862 7 9 5 3 4 [4098, 2112, 260, 1056, 1280, 18, 520, 384, 192, 56] 516 (by decide +kernel) p1431 c2272

theorem c2274 : goal 26 67108862 7 11 5 3 4 [2112, 260, 1056, 1280, 18, 520, 384, 192, 56] :=
  @splitRule 26 67108862 7 10 5 3 4 [2112, 260, 1056, 1280, 18, 520, 384, 192, 56] 4098 (by decide +kernel) c2271 c2273

theorem c2275 : goal 26 67108862 7 12 6 4 4 [260, 1056, 1280, 18, 520, 384, 192, 56] :=
  @splitRule 26 67108862 7 11 6 4 4 [260, 1056, 1280, 18, 520, 384, 192, 56] 2112 (by decide +kernel) c2268 (expand (k' := 6) (z' := 4) (w' := 4) c2274 (by decide) (by decide) (by decide))

theorem c2276 : goal 26 67108862 7 13 7 5 4 [1056, 1280, 18, 520, 384, 192, 56] :=
  @splitRule 26 67108862 7 12 7 5 4 [1056, 1280, 18, 520, 384, 192, 56] 260 (by decide +kernel) c2265 (expand (k' := 7) (z' := 5) (w' := 4) c2275 (by decide) (by decide) (by decide))

theorem c2277 : goal 26 67108863 8 13 7 5 4 [1, 1056, 1280, 18, 520, 384, 192, 65, 56, 7] :=
  @pinRule 26 67108863 7 13 7 5 4 [1, 1056, 1280, 18, 520, 384, 192, 65, 56, 7] 0 rfl c2276

theorem c2278 : goal 26 67108863 8 14 7 5 4 [1056, 1280, 18, 520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 13 7 5 4 [1056, 1280, 18, 520, 384, 192, 65, 56, 7] 1 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2255 (by decide) (by decide) (by decide)) c2277

theorem c2279 : goal 26 67108863 8 15 7 5 4 [1280, 18, 520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [1280, 18, 520, 384, 192, 65, 56, 7] 1056 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2229 (by decide) (by decide) (by decide)) c2278

theorem c2280 : goal 26 67108863 8 16 7 6 4 [18, 520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 15 7 6 4 [18, 520, 384, 192, 65, 56, 7] 1280 (by decide +kernel) c2202 (expand (k' := 7) (z' := 6) (w' := 4) c2279 (by decide) (by decide) (by decide))

theorem c2281 : goal 26 67108863 8 17 7 7 4 [520, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 16 7 7 4 [520, 384, 192, 65, 56, 7] 18 (by decide +kernel) c2160 (expand (k' := 7) (z' := 7) (w' := 4) c2280 (by decide) (by decide) (by decide))

theorem c2282 : goal 26 67108863 8 18 7 7 4 [384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 17 7 7 4 [384, 192, 65, 56, 7] 520 (by decide +kernel) (expand (k' := 7) (z' := 7) (w' := 4) c2077 (by decide) (by decide) (by decide)) c2281

theorem c2283 : goal 26 67088583 6 12 6 5 4 [12320, 192, 65, 7] :=
  @pairRule 26 67088583 5 11 6 5 4 [12320, 192, 65, 7] 12 13 (by decide) rfl c2040

theorem c2284 : goal 26 67092711 6 11 6 5 4 [16416, 12320, 192, 65, 7] :=
  @pinRule 26 67092711 5 11 6 5 4 [16416, 12320, 192, 65, 7] 5 rfl c2043

theorem c2285 : goal 26 67100903 5 10 6 4 4 [16416, 192, 65, 7] :=
  @pairRule 26 67100903 4 9 6 4 4 [16416, 192, 65, 7] 5 14 (by decide) rfl c1694

theorem c2286 : goal 26 67104999 6 11 6 4 4 [12288, 16416, 12320, 192, 65, 7] :=
  @pairRule 26 67104999 5 10 6 4 4 [12288, 16416, 12320, 192, 65, 7] 12 13 (by decide) rfl c2285

theorem c2287 : goal 26 67104999 6 12 6 5 4 [16416, 12320, 192, 65, 7] :=
  @splitRule 26 67104999 6 11 6 5 4 [16416, 12320, 192, 65, 7] 12288 (by decide +kernel) c2284 (expand (k' := 6) (z' := 5) (w' := 4) c2286 (by decide) (by decide) (by decide))

theorem c2288 : goal 26 67104999 6 13 6 5 4 [12320, 192, 65, 7] :=
  @splitRule 26 67104999 6 12 6 5 4 [12320, 192, 65, 7] 16416 (by decide +kernel) c2283 c2287

theorem c2289 : goal 26 67104999 6 14 7 6 4 [192, 65, 7] :=
  @splitRule 26 67104999 6 13 7 6 4 [192, 65, 7] 12320 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c2038 (by decide) (by decide) (by decide)) c2288

theorem c2290 : goal 26 67105015 7 15 7 6 4 [192, 65, 56, 7] :=
  @pairRule 26 67105015 6 14 7 6 4 [192, 65, 56, 7] 4 5 (by decide) rfl c2289

theorem c2291 : goal 26 67094588 5 11 5 4 4 [49156, 2056, 56] :=
  @splitRule 26 67094588 5 10 5 4 4 [49156, 2056, 56] 65540 (by decide +kernel) p1435 p1436

theorem c2292 : goal 26 67094588 5 12 6 5 4 [2056, 56] :=
  @splitRule 26 67094588 5 11 6 5 4 [2056, 56] 49156 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1434 (by decide) (by decide) (by decide)) c2291

theorem c2293 : goal 26 67094590 6 13 6 5 4 [2056, 56, 7] :=
  @pairRule 26 67094590 5 12 6 5 4 [2056, 56, 7] 1 2 (by decide) rfl c2292

theorem c2294 : goal 26 66988095 6 9 3 2 4 [131076, 917504, 18, 8193, 2056, 56, 7] :=
  @splitRule 26 66988095 6 8 3 2 4 [131076, 917504, 18, 8193, 2056, 56, 7] 2080 (by decide +kernel) p1440 (expand (k' := 3) (z' := 2) (w' := 4) p1441 (by decide) (by decide) (by decide))

theorem c2295 : goal 26 66988095 6 10 3 2 4 [917504, 18, 8193, 2056, 56, 7] :=
  @splitRule 26 66988095 6 9 3 2 4 [917504, 18, 8193, 2056, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1439 (by decide) (by decide) (by decide)) c2294

theorem c2296 : goal 26 66988095 6 11 4 3 4 [18, 8193, 2056, 56, 7] :=
  @splitRule 26 66988095 6 10 4 3 4 [18, 8193, 2056, 56, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1438 (by decide) (by decide) (by decide)) c2295

theorem c2297 : goal 26 66988095 6 12 4 3 4 [8193, 2056, 56, 7] :=
  @splitRule 26 66988095 6 11 4 3 4 [8193, 2056, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1437 (by decide) (by decide) (by decide)) c2296

theorem c2298 : goal 26 67102783 6 9 4 3 4 [40960, 2050, 147456, 114688, 8193, 2056, 56, 7] :=
  @splitRule 26 67102783 6 8 4 3 4 [40960, 2050, 147456, 114688, 8193, 2056, 56, 7] 131088 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1445 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p1446 (by decide) (by decide) (by decide))

theorem c2299 : goal 26 67102783 6 10 4 3 4 [2050, 147456, 114688, 8193, 2056, 56, 7] :=
  @splitRule 26 67102783 6 9 4 3 4 [2050, 147456, 114688, 8193, 2056, 56, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1444 (by decide) (by decide) (by decide)) c2298

theorem c2300 : goal 26 67102783 6 11 4 3 4 [147456, 114688, 8193, 2056, 56, 7] :=
  @splitRule 26 67102783 6 10 4 3 4 [147456, 114688, 8193, 2056, 56, 7] 2050 (by decide +kernel) p1443 c2299

theorem c2301 : goal 26 67102783 6 12 5 4 4 [114688, 8193, 2056, 56, 7] :=
  @splitRule 26 67102783 6 11 5 4 4 [114688, 8193, 2056, 56, 7] 147456 (by decide +kernel) p1442 (expand (k' := 5) (z' := 4) (w' := 4) c2300 (by decide) (by decide) (by decide))

theorem c2302 : goal 26 67102783 6 13 6 5 4 [8193, 2056, 56, 7] :=
  @splitRule 26 67102783 6 12 6 5 4 [8193, 2056, 56, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c2297 (by decide) (by decide) (by decide)) c2301

theorem c2303 : goal 26 67102783 6 14 6 5 4 [2056, 56, 7] :=
  @splitRule 26 67102783 6 13 6 5 4 [2056, 56, 7] 8193 (by decide +kernel) c2293 c2302

theorem c2304 : goal 26 67102847 7 14 6 5 4 [2056, 192, 65, 56, 7] :=
  @pinRule 26 67102847 6 14 6 5 4 [2056, 192, 65, 56, 7] 6 rfl c2303

theorem c2305 : goal 26 67100871 6 12 6 5 4 [4224, 192, 65, 7] :=
  @pinRule 26 67100871 5 12 6 5 4 [4224, 192, 65, 7] 7 rfl c2051

theorem c2306 : goal 26 67096775 6 11 6 5 4 [6144, 4224, 192, 65, 7] :=
  @pinRule 26 67096775 5 11 6 5 4 [6144, 4224, 192, 65, 7] 12 rfl c2043

theorem c2307 : goal 26 67107015 6 12 6 5 4 [6144, 4224, 192, 65, 7] :=
  @splitRule 26 67107015 6 11 6 5 4 [6144, 4224, 192, 65, 7] 10240 (by decide +kernel) c2306 (expand (k' := 6) (z' := 5) (w' := 4) c1697 (by decide) (by decide) (by decide))

theorem c2308 : goal 26 67107015 6 13 6 5 4 [4224, 192, 65, 7] :=
  @splitRule 26 67107015 6 12 6 5 4 [4224, 192, 65, 7] 6144 (by decide +kernel) c2305 c2307

theorem c2309 : goal 26 67107023 7 13 6 5 4 [4224, 2056, 192, 65, 56, 7] :=
  @pinRule 26 67107023 6 13 6 5 4 [4224, 2056, 192, 65, 56, 7] 3 rfl c2308

theorem c2310 : goal 26 67107047 5 9 5 3 4 [66, 26656, 4224, 192, 65, 7] :=
  @splitRule 26 67107047 5 8 5 3 4 [66, 26656, 4224, 192, 65, 7] 36 (by decide +kernel) p1448 (expand (k' := 5) (z' := 3) (w' := 4) p1449 (by decide) (by decide) (by decide))

theorem c2311 : goal 26 67107047 5 10 6 4 4 [26656, 4224, 192, 65, 7] :=
  @splitRule 26 67107047 5 9 6 4 4 [26656, 4224, 192, 65, 7] 66 (by decide +kernel) p1447 (expand (k' := 6) (z' := 4) (w' := 4) c2310 (by decide) (by decide) (by decide))

theorem c2312 : goal 26 67107047 5 11 7 5 4 [4224, 192, 65, 7] :=
  @splitRule 26 67107047 5 10 7 5 4 [4224, 192, 65, 7] 26656 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c1701 (by decide) (by decide) (by decide)) c2311

theorem c2313 : goal 26 67107055 6 12 7 5 4 [4224, 2056, 192, 65, 7] :=
  @pairRule 26 67107055 5 11 7 5 4 [4224, 2056, 192, 65, 7] 3 11 (by decide) rfl c2312

theorem c2314 : goal 26 67107071 7 13 7 5 4 [48, 4224, 2056, 192, 65, 56, 7] :=
  @pairRule 26 67107071 6 12 7 5 4 [48, 4224, 2056, 192, 65, 56, 7] 4 5 (by decide) rfl c2313

theorem c2315 : goal 26 67107071 7 14 7 5 4 [4224, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 7 13 7 5 4 [4224, 2056, 192, 65, 56, 7] 48 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2309 (by decide) (by decide) (by decide)) c2314

theorem c2316 : goal 26 67107071 7 15 7 5 4 [2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 7 14 7 5 4 [2056, 192, 65, 56, 7] 4224 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2304 (by decide) (by decide) (by decide)) c2315

theorem c2317 : goal 26 67107071 7 16 7 6 4 [192, 65, 56, 7] :=
  @splitRule 26 67107071 7 15 7 6 4 [192, 65, 56, 7] 2056 (by decide +kernel) c2290 (expand (k' := 7) (z' := 6) (w' := 4) c2316 (by decide) (by decide) (by decide))

theorem c2318 : goal 26 67107327 8 16 7 6 4 [768, 384, 192, 65, 56, 7] :=
  @pinRule 26 67107327 7 16 7 6 4 [768, 384, 192, 65, 56, 7] 8 rfl c2317

theorem c2319 : goal 26 67092935 6 11 6 5 4 [288, 384, 192, 65, 7] :=
  @pinRule 26 67092935 5 11 6 5 4 [288, 384, 192, 65, 7] 8 rfl c2043

theorem c2320 : goal 26 67100871 5 10 6 4 4 [384, 192, 65, 7] :=
  @pinRule 26 67100871 4 10 6 4 4 [384, 192, 65, 7] 7 rfl c1691

theorem c2321 : goal 26 67100903 6 10 6 4 4 [8224, 288, 384, 192, 65, 7] :=
  @pinRule 26 67100903 5 10 6 4 4 [8224, 288, 384, 192, 65, 7] 5 rfl c2320

theorem c2322 : goal 26 67100903 5 10 6 4 4 [8224, 192, 65, 7] :=
  @pairRule 26 67100903 4 9 6 4 4 [8224, 192, 65, 7] 5 13 (by decide) rfl c1694

theorem c2323 : goal 26 67101159 6 10 6 4 4 [256, 8224, 288, 384, 192, 65, 7] :=
  @pinRule 26 67101159 5 10 6 4 4 [256, 8224, 288, 384, 192, 65, 7] 8 rfl c2322

theorem c2324 : goal 26 67101159 6 11 6 4 4 [8224, 288, 384, 192, 65, 7] :=
  @splitRule 26 67101159 6 10 6 4 4 [8224, 288, 384, 192, 65, 7] 256 (by decide +kernel) c2321 c2323

theorem c2325 : goal 26 67101159 6 12 6 5 4 [288, 384, 192, 65, 7] :=
  @splitRule 26 67101159 6 11 6 5 4 [288, 384, 192, 65, 7] 8224 (by decide +kernel) c2319 (expand (k' := 6) (z' := 5) (w' := 4) c2324 (by decide) (by decide) (by decide))

theorem c2326 : goal 26 67101159 6 13 6 5 4 [384, 192, 65, 7] :=
  @splitRule 26 67101159 6 12 6 5 4 [384, 192, 65, 7] 288 (by decide +kernel) c2052 c2325

theorem c2327 : goal 26 67101175 7 14 6 5 4 [384, 192, 65, 56, 7] :=
  @pairRule 26 67101175 6 13 6 5 4 [384, 192, 65, 56, 7] 4 5 (by decide) rfl c2326

theorem c2328 : goal 26 67105231 7 13 6 5 4 [4104, 384, 192, 65, 56, 7] :=
  @pinRule 26 67105231 6 13 6 5 4 [4104, 384, 192, 65, 56, 7] 3 rfl c2060

theorem c2329 : goal 26 67105255 5 9 5 3 4 [66, 28704, 384, 192, 65, 7] :=
  @splitRule 26 67105255 5 8 5 3 4 [66, 28704, 384, 192, 65, 7] 36 (by decide +kernel) p1451 (expand (k' := 5) (z' := 3) (w' := 4) p1452 (by decide) (by decide) (by decide))

theorem c2330 : goal 26 67105255 5 10 6 4 4 [28704, 384, 192, 65, 7] :=
  @splitRule 26 67105255 5 9 6 4 4 [28704, 384, 192, 65, 7] 66 (by decide +kernel) p1450 (expand (k' := 6) (z' := 4) (w' := 4) c2329 (by decide) (by decide) (by decide))

theorem c2331 : goal 26 67105255 5 11 7 5 4 [384, 192, 65, 7] :=
  @splitRule 26 67105255 5 10 7 5 4 [384, 192, 65, 7] 28704 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c2067 (by decide) (by decide) (by decide)) c2330

theorem c2332 : goal 26 67105263 6 12 7 5 4 [4104, 384, 192, 65, 7] :=
  @pairRule 26 67105263 5 11 7 5 4 [4104, 384, 192, 65, 7] 3 12 (by decide) rfl c2331

theorem c2333 : goal 26 67105279 7 13 7 5 4 [48, 4104, 384, 192, 65, 56, 7] :=
  @pairRule 26 67105279 6 12 7 5 4 [48, 4104, 384, 192, 65, 56, 7] 4 5 (by decide) rfl c2332

theorem c2334 : goal 26 67105279 7 14 7 5 4 [4104, 384, 192, 65, 56, 7] :=
  @splitRule 26 67105279 7 13 7 5 4 [4104, 384, 192, 65, 56, 7] 48 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2328 (by decide) (by decide) (by decide)) c2333

theorem c2335 : goal 26 67105279 7 15 7 5 4 [384, 192, 65, 56, 7] :=
  @splitRule 26 67105279 7 14 7 5 4 [384, 192, 65, 56, 7] 4104 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2327 (by decide) (by decide) (by decide)) c2334

theorem c2336 : goal 26 67105791 8 15 7 5 4 [1536, 768, 384, 192, 65, 56, 7] :=
  @pinRule 26 67105791 7 15 7 5 4 [1536, 768, 384, 192, 65, 56, 7] 9 rfl c2335

theorem c2337 : goal 26 67104999 5 10 4 3 4 [49154, 12320, 192, 65, 7] :=
  @splitRule 26 67104999 5 9 4 3 4 [49154, 12320, 192, 65, 7] 36 (by decide +kernel) p1454 p1455

theorem c2338 : goal 26 67104999 5 11 5 4 4 [12320, 192, 65, 7] :=
  @splitRule 26 67104999 5 10 5 4 4 [12320, 192, 65, 7] 49154 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1453 (by decide) (by decide) (by decide)) c2337

theorem c2339 : goal 26 67104999 5 12 7 5 4 [192, 65, 7] :=
  @splitRule 26 67104999 5 11 7 5 4 [192, 65, 7] 12320 (by decide +kernel) c2043 (expand (k' := 6) (z' := 4) (w' := 4) c2338 (by decide) (by decide) (by decide))

theorem c2340 : goal 26 67105015 6 13 7 5 4 [192, 65, 56, 7] :=
  @pairRule 26 67105015 5 12 7 5 4 [192, 65, 56, 7] 4 5 (by decide) rfl c2339

theorem c2341 : goal 26 67080389 5 9 4 3 4 [129, 4100, 192, 65, 7] :=
  @splitRule 26 67080389 5 8 4 3 4 [129, 4100, 192, 65, 7] 491520 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1458 (by decide) (by decide) (by decide)) p1459

theorem c2342 : goal 26 67080397 6 9 4 3 4 [129, 4100, 2056, 192, 65, 56, 7] :=
  @pinRule 26 67080397 5 9 4 3 4 [129, 4100, 2056, 192, 65, 56, 7] 3 rfl c2341

theorem c2343 : goal 26 67107053 6 10 6 4 4 [129, 4100, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107053 6 9 6 4 4 [129, 4100, 2056, 192, 65, 56, 7] 26656 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c2342 (by decide) (by decide) (by decide)) p1460

theorem c2344 : goal 26 67107053 6 11 6 4 4 [4100, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107053 6 10 6 4 4 [4100, 2056, 192, 65, 56, 7] 129 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p1457 (by decide) (by decide) (by decide)) c2343

theorem c2345 : goal 26 67107053 6 12 6 4 4 [2056, 192, 65, 56, 7] :=
  @splitRule 26 67107053 6 11 6 4 4 [2056, 192, 65, 56, 7] 4100 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p1456 (by decide) (by decide) (by decide)) c2344

theorem c2346 : goal 26 67043543 5 10 2 2 4 [18, 192, 65, 7] :=
  @splitRule 26 67043543 5 9 2 2 4 [18, 192, 65, 7] 65664 (by decide +kernel) p1461 p1462

theorem c2347 : goal 26 67043551 6 10 2 2 4 [18, 2056, 192, 65, 56, 7] :=
  @pinRule 26 67043551 5 10 2 2 4 [18, 2056, 192, 65, 56, 7] 3 rfl c2346

theorem c2348 : goal 26 67078367 6 11 4 3 4 [18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67078367 6 10 4 3 4 [18, 2056, 192, 65, 56, 7] 34816 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c2347 (by decide) (by decide) (by decide)) p1463

theorem c2349 : goal 26 67107035 6 10 4 3 4 [28704, 18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107035 6 9 4 3 4 [28704, 18, 2056, 192, 65, 56, 7] 129 (by decide +kernel) p1464 (expand (k' := 4) (z' := 3) (w' := 4) p1465 (by decide) (by decide) (by decide))

theorem c2350 : goal 26 67107071 6 9 4 2 4 [17, 36, 28704, 18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 8 4 2 4 [17, 36, 28704, 18, 2056, 192, 65, 56, 7] 2048 (by decide +kernel) p1467 p1468

theorem c2351 : goal 26 67107071 6 10 5 3 4 [36, 28704, 18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 9 5 3 4 [36, 28704, 18, 2056, 192, 65, 56, 7] 17 (by decide +kernel) p1466 (expand (k' := 5) (z' := 3) (w' := 4) c2350 (by decide) (by decide) (by decide))

theorem c2352 : goal 26 67107071 6 11 5 3 4 [28704, 18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 10 5 3 4 [28704, 18, 2056, 192, 65, 56, 7] 36 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c2349 (by decide) (by decide) (by decide)) c2351

theorem c2353 : goal 26 67107071 6 12 6 4 4 [18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 11 6 4 4 [18, 2056, 192, 65, 56, 7] 28704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c2348 (by decide) (by decide) (by decide)) c2352

theorem c2354 : goal 26 67107071 6 13 6 4 4 [2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 12 6 4 4 [2056, 192, 65, 56, 7] 18 (by decide +kernel) c2345 c2353

theorem c2355 : goal 26 67107071 6 14 7 5 4 [192, 65, 56, 7] :=
  @splitRule 26 67107071 6 13 7 5 4 [192, 65, 56, 7] 2056 (by decide +kernel) c2340 (expand (k' := 7) (z' := 5) (w' := 4) c2354 (by decide) (by decide) (by decide))

theorem c2356 : goal 26 67108095 7 14 7 5 4 [3072, 1536, 192, 65, 56, 7] :=
  @pinRule 26 67108095 6 14 7 5 4 [3072, 1536, 192, 65, 56, 7] 10 rfl c2355

theorem c2357 : goal 26 67108351 8 14 7 5 4 [3072, 1536, 768, 384, 192, 65, 56, 7] :=
  @pinRule 26 67108351 7 14 7 5 4 [3072, 1536, 768, 384, 192, 65, 56, 7] 8 rfl c2356

theorem c2358 : goal 26 67105248 4 9 6 4 4 [28704, 384, 192] :=
  @splitRule 26 67105248 4 8 6 4 4 [28704, 384, 192] 229440 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1470 (by decide) (by decide) (by decide)) p1471

theorem c2359 : goal 26 67105248 4 10 7 5 4 [384, 192] :=
  @splitRule 26 67105248 4 9 7 5 4 [384, 192] 28704 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p1469 (by decide) (by decide) (by decide)) c2358

theorem c2360 : goal 26 67105264 5 11 7 5 4 [384, 192, 56] :=
  @pairRule 26 67105264 4 10 7 5 4 [384, 192, 56] 4 5 (by decide) rfl c2359

theorem c2361 : goal 26 67105072 3 10 7 5 4 [] :=
  @splitRule 26 67105072 3 9 7 5 4 [] 4400 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) p1472

theorem c2362 : goal 26 67105200 4 10 7 5 4 [384, 192] :=
  @pinRule 26 67105200 3 10 7 5 4 [384, 192] 7 rfl c2361

theorem c2363 : goal 26 67105208 5 10 7 5 4 [2056, 384, 192, 56] :=
  @pinRule 26 67105208 4 10 7 5 4 [2056, 384, 192, 56] 3 rfl c2362

theorem c2364 : goal 26 67107320 5 10 6 4 4 [2112, 2056, 384, 192, 56] :=
  @splitRule 26 67107320 5 9 6 4 4 [2112, 2056, 384, 192, 56] 64 (by decide +kernel) p1473 (expand (k' := 6) (z' := 4) (w' := 4) p1474 (by decide) (by decide) (by decide))

theorem c2365 : goal 26 67107320 5 11 7 5 4 [2056, 384, 192, 56] :=
  @splitRule 26 67107320 5 10 7 5 4 [2056, 384, 192, 56] 2112 (by decide +kernel) c2363 (expand (k' := 7) (z' := 5) (w' := 4) c2364 (by decide) (by decide) (by decide))

theorem c2366 : goal 26 67107320 5 12 7 5 4 [384, 192, 56] :=
  @splitRule 26 67107320 5 11 7 5 4 [384, 192, 56] 2056 (by decide +kernel) c2360 c2365

theorem c2367 : goal 26 67107321 6 12 7 5 4 [384, 192, 65, 56, 7] :=
  @pinRule 26 67107321 5 12 7 5 4 [384, 192, 65, 56, 7] 0 rfl c2366

theorem c2368 : goal 26 67105249 4 9 6 4 4 [384, 192, 65] :=
  @splitRule 26 67105249 4 8 6 4 4 [384, 192, 65] 4129 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1475 (by decide) (by decide) (by decide)) p1476

theorem c2369 : goal 26 67105265 5 10 6 4 4 [384, 192, 65, 56] :=
  @pairRule 26 67105265 4 9 6 4 4 [384, 192, 65, 56] 4 5 (by decide) rfl c2368

theorem c2370 : goal 26 67107325 5 9 5 3 4 [12289, 2060, 384, 192, 65, 56] :=
  @splitRule 26 67107325 5 8 5 3 4 [12289, 2060, 384, 192, 65, 56] 68 (by decide +kernel) p1478 (expand (k' := 5) (z' := 3) (w' := 4) p1479 (by decide) (by decide) (by decide))

theorem c2371 : goal 26 67107325 5 10 6 4 4 [2060, 384, 192, 65, 56] :=
  @splitRule 26 67107325 5 9 6 4 4 [2060, 384, 192, 65, 56] 12289 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1477 (by decide) (by decide) (by decide)) c2370

theorem c2372 : goal 26 67107325 5 11 7 5 4 [384, 192, 65, 56] :=
  @splitRule 26 67107325 5 10 7 5 4 [384, 192, 65, 56] 2060 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c2369 (by decide) (by decide) (by decide)) c2371

theorem c2373 : goal 26 67107327 6 12 7 5 4 [6, 384, 192, 65, 56, 7] :=
  @pairRule 26 67107327 5 11 7 5 4 [6, 384, 192, 65, 56, 7] 1 2 (by decide) rfl c2372

theorem c2374 : goal 26 67107327 6 13 7 5 4 [384, 192, 65, 56, 7] :=
  @splitRule 26 67107327 6 12 7 5 4 [384, 192, 65, 56, 7] 6 (by decide +kernel) c2367 c2373

theorem c2375 : goal 26 67108351 7 14 7 5 4 [3072, 384, 192, 65, 56, 7] :=
  @pairRule 26 67108351 6 13 7 5 4 [3072, 384, 192, 65, 56, 7] 10 11 (by decide) rfl c2374

theorem c2376 : goal 26 67108863 8 14 7 5 4 [512, 3072, 1536, 768, 384, 192, 65, 56, 7] :=
  @pinRule 26 67108863 7 14 7 5 4 [512, 3072, 1536, 768, 384, 192, 65, 56, 7] 9 rfl c2375

theorem c2377 : goal 26 67108863 8 15 7 5 4 [3072, 1536, 768, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [3072, 1536, 768, 384, 192, 65, 56, 7] 512 (by decide +kernel) c2357 c2376

theorem c2378 : goal 26 67108863 8 16 7 5 4 [1536, 768, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 15 7 5 4 [1536, 768, 384, 192, 65, 56, 7] 3072 (by decide +kernel) c2336 c2377

theorem c2379 : goal 26 67108863 8 17 7 6 4 [768, 384, 192, 65, 56, 7] :=
  @splitRule 26 67108863 8 16 7 6 4 [768, 384, 192, 65, 56, 7] 1536 (by decide +kernel) c2318 (expand (k' := 7) (z' := 6) (w' := 4) c2378 (by decide) (by decide) (by decide))

theorem c2380 : goal 26 67100871 4 9 6 4 4 [192, 65, 7] :=
  @splitRule 26 67100871 4 8 6 4 4 [192, 65, 7] 24578 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1031 (by decide) (by decide) (by decide)) p1480

theorem c2381 : goal 26 67100903 5 10 6 4 4 [8224, 192, 65, 7] :=
  @pairRule 26 67100903 4 9 6 4 4 [8224, 192, 65, 7] 5 13 (by decide) rfl c2380

theorem c2382 : goal 26 67101159 6 10 6 4 4 [256, 8224, 288, 384, 192, 65, 7] :=
  @pinRule 26 67101159 5 10 6 4 4 [256, 8224, 288, 384, 192, 65, 7] 8 rfl c2381

theorem c2383 : goal 26 67101159 6 11 6 4 4 [8224, 288, 384, 192, 65, 7] :=
  @splitRule 26 67101159 6 10 6 4 4 [8224, 288, 384, 192, 65, 7] 256 (by decide +kernel) c2321 c2382

theorem c2384 : goal 26 67101159 6 12 6 5 4 [288, 384, 192, 65, 7] :=
  @splitRule 26 67101159 6 11 6 5 4 [288, 384, 192, 65, 7] 8224 (by decide +kernel) c2319 (expand (k' := 6) (z' := 5) (w' := 4) c2383 (by decide) (by decide) (by decide))

theorem c2385 : goal 26 67101159 6 13 6 5 4 [384, 192, 65, 7] :=
  @splitRule 26 67101159 6 12 6 5 4 [384, 192, 65, 7] 288 (by decide +kernel) c2052 c2384

theorem c2386 : goal 26 67101175 7 14 6 5 4 [384, 192, 65, 56, 7] :=
  @pairRule 26 67101175 6 13 6 5 4 [384, 192, 65, 56, 7] 4 5 (by decide) rfl c2385

theorem c2387 : goal 26 67104967 5 10 6 4 4 [12288, 192, 65, 7] :=
  @pairRule 26 67104967 4 9 6 4 4 [12288, 192, 65, 7] 12 13 (by decide) rfl c2380

theorem c2388 : goal 26 67105223 6 10 6 4 4 [256, 12288, 4352, 384, 192, 65, 7] :=
  @pinRule 26 67105223 5 10 6 4 4 [256, 12288, 4352, 384, 192, 65, 7] 8 rfl c2387

theorem c2389 : goal 26 67105223 6 11 6 4 4 [12288, 4352, 384, 192, 65, 7] :=
  @splitRule 26 67105223 6 10 6 4 4 [12288, 4352, 384, 192, 65, 7] 256 (by decide +kernel) c2055 c2388

theorem c2390 : goal 26 67105223 6 12 6 5 4 [4352, 384, 192, 65, 7] :=
  @splitRule 26 67105223 6 11 6 5 4 [4352, 384, 192, 65, 7] 12288 (by decide +kernel) c2053 (expand (k' := 6) (z' := 5) (w' := 4) c2389 (by decide) (by decide) (by decide))

theorem c2391 : goal 26 67105223 6 13 6 5 4 [384, 192, 65, 7] :=
  @splitRule 26 67105223 6 12 6 5 4 [384, 192, 65, 7] 4352 (by decide +kernel) c2052 c2390

theorem c2392 : goal 26 67105231 7 13 6 5 4 [4104, 384, 192, 65, 56, 7] :=
  @pinRule 26 67105231 6 13 6 5 4 [4104, 384, 192, 65, 56, 7] 3 rfl c2391

theorem c2393 : goal 26 67105279 7 14 7 5 4 [4104, 384, 192, 65, 56, 7] :=
  @splitRule 26 67105279 7 13 7 5 4 [4104, 384, 192, 65, 56, 7] 48 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2392 (by decide) (by decide) (by decide)) c2333

theorem c2394 : goal 26 67105279 7 15 7 5 4 [384, 192, 65, 56, 7] :=
  @splitRule 26 67105279 7 14 7 5 4 [384, 192, 65, 56, 7] 4104 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c2386 (by decide) (by decide) (by decide)) c2393

theorem c2395 : goal 26 67105791 8 15 7 5 4 [1536, 768, 384, 192, 65, 56, 7] :=
  @pinRule 26 67105791 7 15 7 5 4 [1536, 768, 384, 192, 65, 56, 7] 9 rfl c2394

theorem c2396 : goal 26 67107071 6 10 5 3 4 [36, 28704, 18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 9 5 3 4 [36, 28704, 18, 2056, 192, 65, 56, 7] 17 (by decide +kernel) p1481 (expand (k' := 5) (z' := 3) (w' := 4) c2350 (by decide) (by decide) (by decide))

theorem c2397 : goal 26 67107071 6 11 5 3 4 [28704, 18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 10 5 3 4 [28704, 18, 2056, 192, 65, 56, 7] 36 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c2349 (by decide) (by decide) (by decide)) c2396

theorem c2398 : goal 26 67107071 6 12 6 4 4 [18, 2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 11 6 4 4 [18, 2056, 192, 65, 56, 7] 28704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c2348 (by decide) (by decide) (by decide)) c2397

theorem c2399 : goal 26 67107071 6 13 6 4 4 [2056, 192, 65, 56, 7] :=
  @splitRule 26 67107071 6 12 6 4 4 [2056, 192, 65, 56, 7] 18 (by decide +kernel) c2345 c2398

end HHW.Budget.Joint.TightProof
