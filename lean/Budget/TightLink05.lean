import Budget.TightLink04

namespace HHW.Budget.Joint.TightProof

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c3000 : goal 26 67106815 7 11 6 3 4 [1032, 4100, 130, 8256, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 10 6 3 4 [1032, 4100, 130, 8256, 1536, 513, 448, 56, 7] 2 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) p1853 (by decide) (by decide) (by decide)) c2999

theorem c3001 : goal 26 67106815 7 12 6 3 4 [4100, 130, 8256, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 11 6 3 4 [4100, 130, 8256, 1536, 513, 448, 56, 7] 1032 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) c2996 (by decide) (by decide) (by decide)) c3000

theorem c3002 : goal 26 67108863 8 12 6 3 4 [2048, 4100, 130, 8256, 6144, 2056, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67108863 7 12 6 3 4 [2048, 4100, 130, 8256, 6144, 2056, 1536, 513, 448, 56, 7] 11 rfl c3001

theorem c3003 : goal 26 67108863 8 13 6 4 4 [4100, 130, 8256, 6144, 2056, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 6 4 4 [4100, 130, 8256, 6144, 2056, 1536, 513, 448, 56, 7] 2048 (by decide +kernel) c2993 (expand (k' := 6) (z' := 4) (w' := 4) c3002 (by decide) (by decide) (by decide))

theorem c3004 : goal 26 67108863 8 14 6 4 4 [130, 8256, 6144, 2056, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 6 4 4 [130, 8256, 6144, 2056, 1536, 513, 448, 56, 7] 4100 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c2983 (by decide) (by decide) (by decide)) c3003

theorem c3005 : goal 26 67108863 8 15 6 4 4 [8256, 6144, 2056, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 6 4 4 [8256, 6144, 2056, 1536, 513, 448, 56, 7] 130 (by decide +kernel) c2963 c3004

theorem c3006 : goal 26 67108863 8 16 6 5 4 [6144, 2056, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 6 5 4 [6144, 2056, 1536, 513, 448, 56, 7] 8256 (by decide +kernel) c2932 (expand (k' := 6) (z' := 5) (w' := 4) c3005 (by decide) (by decide) (by decide))

theorem c3007 : goal 26 67108863 8 17 6 6 4 [2056, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 16 6 6 4 [2056, 1536, 513, 448, 56, 7] 6144 (by decide +kernel) c2904 (expand (k' := 6) (z' := 6) (w' := 4) c3006 (by decide) (by decide) (by decide))

theorem c3008 : goal 26 67108863 8 18 6 6 4 [1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 17 6 6 4 [1536, 513, 448, 56, 7] 2056 (by decide +kernel) c2860 c3007

theorem c3009 : goal 26 67093255 5 11 5 4 4 [49408, 513, 7] :=
  @splitRule 26 67093255 5 10 5 4 4 [49408, 513, 7] 65792 (by decide +kernel) p1857 p1858

theorem c3010 : goal 26 67093255 5 12 6 5 4 [513, 7] :=
  @splitRule 26 67093255 5 11 6 5 4 [513, 7] 49408 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p1856 (by decide) (by decide) (by decide)) c3009

theorem c3011 : goal 26 67093383 6 13 6 5 4 [513, 448, 7] :=
  @pairRule 26 67093383 5 12 6 5 4 [513, 448, 7] 7 8 (by decide) rfl c3010

theorem c3012 : goal 26 66978791 6 12 4 3 4 [96, 513, 448, 7] :=
  @splitRule 26 66978791 6 11 4 3 4 [96, 513, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1859 (by decide) (by decide) (by decide)) c2616

theorem c3013 : goal 26 67093381 5 10 4 3 4 [147456, 114688, 513, 7] :=
  @splitRule 26 67093381 5 9 4 3 4 [147456, 114688, 513, 7] 32772 (by decide +kernel) p1861 (expand (k' := 4) (z' := 3) (w' := 4) p1862 (by decide) (by decide) (by decide))

theorem c3014 : goal 26 67093445 6 10 4 3 4 [147456, 114688, 96, 513, 448, 7] :=
  @pinRule 26 67093445 5 10 4 3 4 [147456, 114688, 96, 513, 448, 7] 6 rfl c3013

theorem c3015 : goal 26 67093479 6 9 4 3 4 [33280, 34, 147456, 114688, 96, 513, 448, 7] :=
  @splitRule 26 67093479 6 8 4 3 4 [33280, 34, 147456, 114688, 96, 513, 448, 7] 131200 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1864 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p1865 (by decide) (by decide) (by decide))

theorem c3016 : goal 26 67093479 6 10 4 3 4 [34, 147456, 114688, 96, 513, 448, 7] :=
  @splitRule 26 67093479 6 9 4 3 4 [34, 147456, 114688, 96, 513, 448, 7] 33280 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1863 (by decide) (by decide) (by decide)) c3015

theorem c3017 : goal 26 67093479 6 11 4 3 4 [147456, 114688, 96, 513, 448, 7] :=
  @splitRule 26 67093479 6 10 4 3 4 [147456, 114688, 96, 513, 448, 7] 34 (by decide +kernel) c3014 c3016

theorem c3018 : goal 26 67093479 6 12 5 4 4 [114688, 96, 513, 448, 7] :=
  @splitRule 26 67093479 6 11 5 4 4 [114688, 96, 513, 448, 7] 147456 (by decide +kernel) p1860 (expand (k' := 5) (z' := 4) (w' := 4) c3017 (by decide) (by decide) (by decide))

theorem c3019 : goal 26 67093479 6 13 6 5 4 [96, 513, 448, 7] :=
  @splitRule 26 67093479 6 12 6 5 4 [96, 513, 448, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c3012 (by decide) (by decide) (by decide)) c3018

theorem c3020 : goal 26 67093479 6 14 6 5 4 [513, 448, 7] :=
  @splitRule 26 67093479 6 13 6 5 4 [513, 448, 7] 96 (by decide +kernel) c3011 c3019

theorem c3021 : goal 26 67093495 7 15 6 5 4 [513, 448, 56, 7] :=
  @pairRule 26 67093495 6 14 6 5 4 [513, 448, 56, 7] 4 5 (by decide) rfl c3020

theorem c3022 : goal 26 66986989 7 9 2 1 4 [524800, 160, 262208, 131076, 8200, 513, 448, 56, 7] :=
  @splitRule 26 66986989 7 8 2 1 4 [524800, 160, 262208, 131076, 8200, 513, 448, 56, 7] 8448 (by decide +kernel) p1870 p1871

theorem c3023 : goal 26 66986989 7 10 2 2 4 [160, 262208, 131076, 8200, 513, 448, 56, 7] :=
  @splitRule 26 66986989 7 9 2 2 4 [160, 262208, 131076, 8200, 513, 448, 56, 7] 524800 (by decide +kernel) p1869 (expand (k' := 2) (z' := 2) (w' := 4) c3022 (by decide) (by decide) (by decide))

theorem c3024 : goal 26 66986989 7 11 3 3 4 [262208, 131076, 8200, 513, 448, 56, 7] :=
  @splitRule 26 66986989 7 10 3 3 4 [262208, 131076, 8200, 513, 448, 56, 7] 160 (by decide +kernel) p1868 (expand (k' := 3) (z' := 3) (w' := 4) c3023 (by decide) (by decide) (by decide))

theorem c3025 : goal 26 66986989 7 12 3 3 4 [131076, 8200, 513, 448, 56, 7] :=
  @splitRule 26 66986989 7 11 3 3 4 [131076, 8200, 513, 448, 56, 7] 262208 (by decide +kernel) p1867 c3024

theorem c3026 : goal 26 66986989 7 13 3 3 4 [8200, 513, 448, 56, 7] :=
  @splitRule 26 66986989 7 12 3 3 4 [8200, 513, 448, 56, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1866 (by decide) (by decide) (by decide)) c3025

theorem c3027 : goal 26 66708456 6 9 2 1 4 [1064960, 524352, 544, 114688, 8200, 448, 56] :=
  @splitRule 26 66708456 6 8 2 1 4 [1064960, 524352, 544, 114688, 8200, 448, 56] 557056 (by decide +kernel) p1875 (expand (k' := 2) (z' := 1) (w' := 4) p1876 (by decide) (by decide) (by decide))

theorem c3028 : goal 26 66708456 6 10 2 1 4 [524352, 544, 114688, 8200, 448, 56] :=
  @splitRule 26 66708456 6 9 2 1 4 [524352, 544, 114688, 8200, 448, 56] 1064960 (by decide +kernel) p1874 c3027

theorem c3029 : goal 26 66708456 6 11 2 1 4 [544, 114688, 8200, 448, 56] :=
  @splitRule 26 66708456 6 10 2 1 4 [544, 114688, 8200, 448, 56] 524352 (by decide +kernel) p1873 c3028

theorem c3030 : goal 26 66708456 6 12 2 2 4 [114688, 8200, 448, 56] :=
  @splitRule 26 66708456 6 11 2 2 4 [114688, 8200, 448, 56] 544 (by decide +kernel) p1872 (expand (k' := 2) (z' := 2) (w' := 4) c3029 (by decide) (by decide) (by decide))

theorem c3031 : goal 26 66708457 7 12 2 2 4 [114688, 8200, 513, 448, 56, 7] :=
  @pinRule 26 66708457 6 12 2 2 4 [114688, 8200, 513, 448, 56, 7] 0 rfl c3030

theorem c3032 : goal 26 65397741 7 10 2 2 4 [2097664, 393220, 114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 65397741 7 9 2 2 4 [2097664, 393220, 114688, 8200, 513, 448, 56, 7] 262176 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1878 (by decide) (by decide) (by decide)) p1879

theorem c3033 : goal 26 65397741 7 11 2 2 4 [393220, 114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 65397741 7 10 2 2 4 [393220, 114688, 8200, 513, 448, 56, 7] 2097664 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1877 (by decide) (by decide) (by decide)) c3032

theorem c3034 : goal 26 67101445 5 9 3 3 4 [1703936, 393220, 114688, 513, 7] :=
  @splitRule 26 67101445 5 8 3 3 4 [1703936, 393220, 114688, 513, 7] 260 (by decide +kernel) p1880 (expand (k' := 3) (z' := 3) (w' := 4) p1881 (by decide) (by decide) (by decide))

theorem c3035 : goal 26 67101573 6 10 3 3 4 [1703936, 393220, 114688, 513, 448, 7] :=
  @pairRule 26 67101573 5 9 3 3 4 [1703936, 393220, 114688, 513, 448, 7] 7 8 (by decide) rfl c3034

theorem c3036 : goal 26 67101581 7 10 3 3 4 [1703936, 393220, 114688, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67101581 6 10 3 3 4 [1703936, 393220, 114688, 8200, 513, 448, 56, 7] 3 rfl c3035

theorem c3037 : goal 26 67101677 7 9 3 2 4 [16512, 96, 1703936, 393220, 114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101677 7 8 3 2 4 [16512, 96, 1703936, 393220, 114688, 8200, 513, 448, 56, 7] 262148 (by decide +kernel) p1883 p1884

theorem c3038 : goal 26 67101677 7 10 3 3 4 [96, 1703936, 393220, 114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101677 7 9 3 3 4 [96, 1703936, 393220, 114688, 8200, 513, 448, 56, 7] 16512 (by decide +kernel) p1882 (expand (k' := 3) (z' := 3) (w' := 4) c3037 (by decide) (by decide) (by decide))

theorem c3039 : goal 26 67101677 7 11 3 3 4 [1703936, 393220, 114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101677 7 10 3 3 4 [1703936, 393220, 114688, 8200, 513, 448, 56, 7] 96 (by decide +kernel) c3036 c3038

theorem c3040 : goal 26 67101677 7 12 4 4 4 [393220, 114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101677 7 11 4 4 4 [393220, 114688, 8200, 513, 448, 56, 7] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c3033 (by decide) (by decide) (by decide)) c3039

theorem c3041 : goal 26 67101677 7 13 5 5 4 [114688, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101677 7 12 5 5 4 [114688, 8200, 513, 448, 56, 7] 393220 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c3031 (by decide) (by decide) (by decide)) c3040

theorem c3042 : goal 26 67101677 7 14 6 6 4 [8200, 513, 448, 56, 7] :=
  @splitRule 26 67101677 7 13 6 6 4 [8200, 513, 448, 56, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c3026 (by decide) (by decide) (by decide)) c3041

theorem c3043 : goal 26 67052091 6 10 2 2 4 [66048, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67052091 6 9 2 2 4 [66048, 18, 8200, 513, 56, 7] 196608 (by decide +kernel) p1886 p1887

theorem c3044 : goal 26 67052091 6 11 2 2 4 [18, 8200, 513, 56, 7] :=
  @splitRule 26 67052091 6 10 2 2 4 [18, 8200, 513, 56, 7] 66048 (by decide +kernel) p1885 c3043

theorem c3045 : goal 26 67085119 6 9 4 2 4 [65538, 8224, 33028, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67085119 6 8 4 2 4 [65538, 8224, 33028, 18, 8200, 513, 56, 7] 131080 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p1890 (by decide) (by decide) (by decide)) p1891

theorem c3046 : goal 26 67085119 6 10 4 3 4 [8224, 33028, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67085119 6 9 4 3 4 [8224, 33028, 18, 8200, 513, 56, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1889 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c3045 (by decide) (by decide) (by decide))

theorem c3047 : goal 26 67085119 6 11 5 4 4 [33028, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67085119 6 10 5 4 4 [33028, 18, 8200, 513, 56, 7] 8224 (by decide +kernel) p1888 (expand (k' := 5) (z' := 4) (w' := 4) c3046 (by decide) (by decide) (by decide))

theorem c3048 : goal 26 67085119 6 12 6 5 4 [18, 8200, 513, 56, 7] :=
  @splitRule 26 67085119 6 11 6 5 4 [18, 8200, 513, 56, 7] 33028 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c3044 (by decide) (by decide) (by decide)) c3047

theorem c3049 : goal 26 67085247 7 13 6 5 4 [18, 8200, 513, 448, 56, 7] :=
  @pairRule 26 67085247 6 12 6 5 4 [18, 8200, 513, 448, 56, 7] 7 8 (by decide) rfl c3048

theorem c3050 : goal 26 67100730 5 11 4 3 4 [18, 8200, 56] :=
  @splitRule 26 67100730 5 10 4 3 4 [18, 8200, 56] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1892 (by decide) (by decide) (by decide)) p1893

theorem c3051 : goal 26 67100794 6 11 4 3 4 [16448, 18, 8200, 448, 56] :=
  @pinRule 26 67100794 5 11 4 3 4 [16448, 18, 8200, 448, 56] 6 rfl c3050

theorem c3052 : goal 26 67101178 6 12 5 3 4 [16448, 18, 8200, 448, 56] :=
  @splitRule 26 67101178 6 11 5 3 4 [16448, 18, 8200, 448, 56] 384 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c3051 (by decide) (by decide) (by decide)) p1894

theorem c3053 : goal 26 67101179 7 12 5 3 4 [16448, 18, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67101179 6 12 5 3 4 [16448, 18, 8200, 513, 448, 56, 7] 0 rfl c3052

theorem c3054 : goal 26 66986527 6 10 3 3 4 [516, 18, 8200, 513, 56, 7] :=
  @splitRule 26 66986527 6 9 3 3 4 [516, 18, 8200, 513, 56, 7] 1 (by decide +kernel) p1895 p1896

theorem c3055 : goal 26 67068479 6 9 2 2 4 [139264, 81952, 516, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67068479 6 8 2 2 4 [139264, 81952, 516, 18, 8200, 513, 56, 7] 16392 (by decide +kernel) p1898 p1899

theorem c3056 : goal 26 67068479 6 10 2 2 4 [81952, 516, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67068479 6 9 2 2 4 [81952, 516, 18, 8200, 513, 56, 7] 139264 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1897 (by decide) (by decide) (by decide)) c3055

theorem c3057 : goal 26 67068479 6 11 4 3 4 [516, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67068479 6 10 4 3 4 [516, 18, 8200, 513, 56, 7] 81952 (by decide +kernel) c3054 (expand (k' := 3) (z' := 2) (w' := 4) c3056 (by decide) (by decide) (by decide))

theorem c3058 : goal 26 67068543 7 11 4 3 4 [516, 16448, 18, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67068543 6 11 4 3 4 [516, 16448, 18, 8200, 513, 448, 56, 7] 6 rfl c3057

theorem c3059 : goal 26 67019711 6 10 4 3 4 [33152, 516, 18, 8200, 513, 56, 7] :=
  @splitRule 26 67019711 6 9 4 3 4 [33152, 516, 18, 8200, 513, 56, 7] 33 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1900 (by decide) (by decide) (by decide)) p1901

theorem c3060 : goal 26 67019775 7 10 4 3 4 [33152, 516, 16448, 18, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67019775 6 10 4 3 4 [33152, 516, 16448, 18, 8200, 513, 448, 56, 7] 6 rfl c3059

theorem c3061 : goal 26 67101695 7 10 4 3 4 [81920, 33152, 516, 16448, 18, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 7 9 4 3 4 [81920, 33152, 516, 16448, 18, 8200, 513, 448, 56, 7] 65 (by decide +kernel) p1902 (expand (k' := 4) (z' := 3) (w' := 4) p1903 (by decide) (by decide) (by decide))

theorem c3062 : goal 26 67101695 7 11 4 3 4 [33152, 516, 16448, 18, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 7 10 4 3 4 [33152, 516, 16448, 18, 8200, 513, 448, 56, 7] 81920 (by decide +kernel) c3060 c3061

theorem c3063 : goal 26 67101695 7 12 5 4 4 [516, 16448, 18, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 7 11 5 4 4 [516, 16448, 18, 8200, 513, 448, 56, 7] 33152 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3058 (by decide) (by decide) (by decide)) c3062

theorem c3064 : goal 26 67101695 7 13 5 4 4 [16448, 18, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 7 12 5 4 4 [16448, 18, 8200, 513, 448, 56, 7] 516 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3053 (by decide) (by decide) (by decide)) c3063

theorem c3065 : goal 26 67101695 7 14 6 5 4 [18, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 7 13 6 5 4 [18, 8200, 513, 448, 56, 7] 16448 (by decide +kernel) c3049 (expand (k' := 6) (z' := 5) (w' := 4) c3064 (by decide) (by decide) (by decide))

theorem c3066 : goal 26 67101695 7 15 6 6 4 [8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 7 14 6 6 4 [8200, 513, 448, 56, 7] 18 (by decide +kernel) c3042 (expand (k' := 6) (z' := 6) (w' := 4) c3065 (by decide) (by decide) (by decide))

theorem c3067 : goal 26 67101695 7 16 6 6 4 [513, 448, 56, 7] :=
  @splitRule 26 67101695 7 15 6 6 4 [513, 448, 56, 7] 8200 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c3021 (by decide) (by decide) (by decide)) c3066

theorem c3068 : goal 26 67102719 8 16 6 6 4 [3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67102719 7 16 6 6 4 [3072, 1536, 513, 448, 56, 7] 10 rfl c3067

theorem c3069 : goal 26 66979335 5 10 2 2 4 [1536, 513, 7] :=
  @splitRule 26 66979335 5 9 2 2 4 [1536, 513, 7] 131074 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1732 (by decide) (by decide) (by decide)) p1904

theorem c3070 : goal 26 67094023 5 10 5 4 4 [114688, 1536, 513, 7] :=
  @splitRule 26 67094023 5 9 5 4 4 [114688, 1536, 513, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1905 (by decide) (by decide) (by decide)) p1763

theorem c3071 : goal 26 67094023 5 11 6 5 4 [1536, 513, 7] :=
  @splitRule 26 67094023 5 10 6 5 4 [1536, 513, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c3069 (by decide) (by decide) (by decide)) c3070

theorem c3072 : goal 26 67096071 6 11 6 5 4 [6144, 3072, 1536, 513, 7] :=
  @pinRule 26 67096071 5 11 6 5 4 [6144, 3072, 1536, 513, 7] 11 rfl c3071

theorem c3073 : goal 26 67093255 4 10 6 4 4 [513, 7] :=
  @splitRule 26 67093255 4 9 6 4 4 [513, 7] 49408 (by decide +kernel) p1764 (expand (k' := 5) (z' := 3) (w' := 4) p1906 (by decide) (by decide) (by decide))

theorem c3074 : goal 26 67097351 5 10 6 4 4 [4352, 6144, 513, 7] :=
  @pinRule 26 67097351 4 10 6 4 4 [4352, 6144, 513, 7] 12 rfl c3073

theorem c3075 : goal 26 67098375 6 10 6 4 4 [4352, 6144, 3072, 1536, 513, 7] :=
  @pinRule 26 67098375 5 10 6 4 4 [4352, 6144, 3072, 1536, 513, 7] 10 rfl c3074

theorem c3076 : goal 26 67098119 4 9 6 4 4 [1536, 513, 7] :=
  @splitRule 26 67098119 4 8 6 4 4 [1536, 513, 7] 20482 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1766 (by decide) (by decide) (by decide)) p1907

theorem c3077 : goal 26 67098375 5 10 6 4 4 [4352, 1536, 513, 7] :=
  @pairRule 26 67098375 4 9 6 4 4 [4352, 1536, 513, 7] 8 12 (by decide) rfl c3076

theorem c3078 : goal 26 67100423 6 10 6 4 4 [2048, 4352, 6144, 3072, 1536, 513, 7] :=
  @pinRule 26 67100423 5 10 6 4 4 [2048, 4352, 6144, 3072, 1536, 513, 7] 11 rfl c3077

theorem c3079 : goal 26 67100423 6 11 6 4 4 [4352, 6144, 3072, 1536, 513, 7] :=
  @splitRule 26 67100423 6 10 6 4 4 [4352, 6144, 3072, 1536, 513, 7] 2048 (by decide +kernel) c3075 c3078

theorem c3080 : goal 26 67100423 6 12 6 5 4 [6144, 3072, 1536, 513, 7] :=
  @splitRule 26 67100423 6 11 6 5 4 [6144, 3072, 1536, 513, 7] 4352 (by decide +kernel) c3072 (expand (k' := 6) (z' := 5) (w' := 4) c3079 (by decide) (by decide) (by decide))

theorem c3081 : goal 26 67100551 7 13 6 5 4 [6144, 3072, 1536, 513, 448, 7] :=
  @pairRule 26 67100551 6 12 6 5 4 [6144, 3072, 1536, 513, 448, 7] 7 8 (by decide) rfl c3080

theorem c3082 : goal 26 67084128 6 9 3 2 4 [262656, 229376, 96, 6144, 3072, 1536, 448] :=
  @splitRule 26 67084128 6 8 3 2 4 [262656, 229376, 96, 6144, 3072, 1536, 448] 1576960 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p1910 (by decide) (by decide) (by decide)) p1911

theorem c3083 : goal 26 67084128 6 10 3 2 4 [229376, 96, 6144, 3072, 1536, 448] :=
  @splitRule 26 67084128 6 9 3 2 4 [229376, 96, 6144, 3072, 1536, 448] 262656 (by decide +kernel) p1909 c3082

theorem c3084 : goal 26 67084128 6 11 4 3 4 [96, 6144, 3072, 1536, 448] :=
  @splitRule 26 67084128 6 10 4 3 4 [96, 6144, 3072, 1536, 448] 229376 (by decide +kernel) p1908 c3083

theorem c3085 : goal 26 67084129 7 11 4 3 4 [96, 6144, 3072, 1536, 513, 448, 7] :=
  @pinRule 26 67084129 6 11 4 3 4 [96, 6144, 3072, 1536, 513, 448, 7] 0 rfl c3084

theorem c3086 : goal 26 67067397 6 10 3 3 4 [16388, 6144, 3072, 1536, 513, 7] :=
  @splitRule 26 67067397 6 9 3 3 4 [16388, 6144, 3072, 1536, 513, 7] 69632 (by decide +kernel) p1912 p1913

theorem c3087 : goal 26 67067461 7 10 3 3 4 [16388, 96, 6144, 3072, 1536, 513, 448, 7] :=
  @pinRule 26 67067461 6 10 3 3 4 [16388, 96, 6144, 3072, 1536, 513, 448, 7] 6 rfl c3086

theorem c3088 : goal 26 67100517 7 10 4 3 4 [33056, 16388, 96, 6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100517 7 9 4 3 4 [33056, 16388, 96, 6144, 3072, 1536, 513, 448, 7] 5120 (by decide +kernel) p1914 (expand (k' := 4) (z' := 3) (w' := 4) p1915 (by decide) (by decide) (by decide))

theorem c3089 : goal 26 67100517 7 11 5 4 4 [16388, 96, 6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100517 7 10 5 4 4 [16388, 96, 6144, 3072, 1536, 513, 448, 7] 33056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3087 (by decide) (by decide) (by decide)) c3088

theorem c3090 : goal 26 67100517 7 12 5 4 4 [96, 6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100517 7 11 5 4 4 [96, 6144, 3072, 1536, 513, 448, 7] 16388 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3085 (by decide) (by decide) (by decide)) c3089

theorem c3091 : goal 26 67100517 6 10 5 3 4 [33, 96, 6144, 3072, 1536, 513, 448] :=
  @splitRule 26 67100517 6 9 5 3 4 [33, 96, 6144, 3072, 1536, 513, 448] 32 (by decide +kernel) p1917 p1918

theorem c3092 : goal 26 67100517 6 11 5 4 4 [96, 6144, 3072, 1536, 513, 448] :=
  @splitRule 26 67100517 6 10 5 4 4 [96, 6144, 3072, 1536, 513, 448] 33 (by decide +kernel) p1916 (expand (k' := 5) (z' := 4) (w' := 4) c3091 (by decide) (by decide) (by decide))

theorem c3093 : goal 26 67100519 7 11 5 4 4 [130, 96, 6144, 3072, 1536, 513, 448, 7] :=
  @pinRule 26 67100519 6 11 5 4 4 [130, 96, 6144, 3072, 1536, 513, 448, 7] 1 rfl c3092

theorem c3094 : goal 26 67100487 5 10 6 4 4 [6144, 3072, 1536, 513, 7] :=
  @splitRule 26 67100487 5 9 6 4 4 [6144, 3072, 1536, 513, 7] 1024 (by decide +kernel) p1919 (expand (k' := 6) (z' := 4) (w' := 4) p1920 (by decide) (by decide) (by decide))

theorem c3095 : goal 26 67100519 6 11 6 4 4 [96, 6144, 3072, 1536, 513, 7] :=
  @pairRule 26 67100519 5 10 6 4 4 [96, 6144, 3072, 1536, 513, 7] 5 6 (by decide) rfl c3094

theorem c3096 : goal 26 67100647 7 11 6 4 4 [128, 130, 96, 6144, 3072, 1536, 513, 448, 7] :=
  @pinRule 26 67100647 6 11 6 4 4 [128, 130, 96, 6144, 3072, 1536, 513, 448, 7] 7 rfl c3095

theorem c3097 : goal 26 67100647 7 12 6 4 4 [130, 96, 6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100647 7 11 6 4 4 [130, 96, 6144, 3072, 1536, 513, 448, 7] 128 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c3093 (by decide) (by decide) (by decide)) c3096

theorem c3098 : goal 26 67100647 7 13 6 4 4 [96, 6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100647 7 12 6 4 4 [96, 6144, 3072, 1536, 513, 448, 7] 130 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c3090 (by decide) (by decide) (by decide)) c3097

theorem c3099 : goal 26 67100647 7 14 6 5 4 [6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100647 7 13 6 5 4 [6144, 3072, 1536, 513, 448, 7] 96 (by decide +kernel) c3081 (expand (k' := 6) (z' := 5) (w' := 4) c3098 (by decide) (by decide) (by decide))

theorem c3100 : goal 26 67100663 8 15 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] :=
  @pairRule 26 67100663 7 14 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] 4 5 (by decide) rfl c3099

theorem c3101 : goal 26 67084335 5 11 4 3 4 [8200, 56, 7] :=
  @splitRule 26 67084335 5 10 4 3 4 [8200, 56, 7] 32769 (by decide +kernel) p1921 p1922

theorem c3102 : goal 26 67084847 6 11 4 3 4 [8200, 1536, 513, 56, 7] :=
  @pinRule 26 67084847 5 11 4 3 4 [8200, 1536, 513, 56, 7] 9 rfl c3101

theorem c3103 : goal 26 67086127 6 11 5 4 4 [1280, 8200, 1536, 513, 56, 7] :=
  @splitRule 26 67086127 6 10 5 4 4 [1280, 8200, 1536, 513, 56, 7] 512 (by decide +kernel) p1923 (expand (k' := 5) (z' := 4) (w' := 4) p1924 (by decide) (by decide) (by decide))

theorem c3104 : goal 26 67086127 6 12 5 4 4 [8200, 1536, 513, 56, 7] :=
  @splitRule 26 67086127 6 11 5 4 4 [8200, 1536, 513, 56, 7] 1280 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3102 (by decide) (by decide) (by decide)) c3103

theorem c3105 : goal 26 67086255 7 13 5 4 4 [8200, 1536, 513, 448, 56, 7] :=
  @pairRule 26 67086255 6 12 5 4 4 [8200, 1536, 513, 448, 56, 7] 7 8 (by decide) rfl c3104

theorem c3106 : goal 26 67102213 5 11 4 4 4 [1536, 513, 7] :=
  @splitRule 26 67102213 5 10 4 4 4 [1536, 513, 7] 57344 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1734 (by decide) (by decide) (by decide)) p1925

theorem c3107 : goal 26 67102277 6 11 4 4 4 [16448, 1536, 513, 448, 7] :=
  @pinRule 26 67102277 5 11 4 4 4 [16448, 1536, 513, 448, 7] 6 rfl c3106

theorem c3108 : goal 26 67102285 7 11 4 4 4 [16448, 8200, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67102285 6 11 4 4 4 [16448, 8200, 1536, 513, 448, 56, 7] 3 rfl c3107

theorem c3109 : goal 26 67102573 7 10 4 3 4 [32772, 288, 16448, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102573 7 9 4 3 4 [32772, 288, 16448, 8200, 1536, 513, 448, 56, 7] 204800 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1927 (by decide) (by decide) (by decide)) p1928

theorem c3110 : goal 26 67102573 7 11 4 3 4 [288, 16448, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102573 7 10 4 3 4 [288, 16448, 8200, 1536, 513, 448, 56, 7] 32772 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p1926 (by decide) (by decide) (by decide)) c3109

theorem c3111 : goal 26 67102573 7 12 4 4 4 [16448, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102573 7 11 4 4 4 [16448, 8200, 1536, 513, 448, 56, 7] 288 (by decide +kernel) c3108 (expand (k' := 4) (z' := 4) (w' := 4) c3110 (by decide) (by decide) (by decide))

theorem c3112 : goal 26 67101032 5 10 4 4 4 [16448, 8200, 448, 56] :=
  @splitRule 26 67101032 5 9 4 4 4 [16448, 8200, 448, 56] 229376 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1929 (by decide) (by decide) (by decide)) p1930

theorem c3113 : goal 26 67101544 6 10 4 4 4 [16448, 8200, 1536, 513, 448, 56] :=
  @pinRule 26 67101544 5 10 4 4 4 [16448, 8200, 1536, 513, 448, 56] 9 rfl c3112

theorem c3114 : goal 26 67102573 6 11 5 4 4 [16448, 8200, 1536, 513, 448, 56] :=
  @splitRule 26 67102573 6 10 5 4 4 [16448, 8200, 1536, 513, 448, 56] 1029 (by decide +kernel) c3113 p1931

theorem c3115 : goal 26 67102575 7 11 5 4 4 [130, 16448, 8200, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67102575 6 11 5 4 4 [130, 16448, 8200, 1536, 513, 448, 56, 7] 1 rfl c3114

theorem c3116 : goal 26 67102511 5 10 4 3 4 [8200, 1536, 513, 56, 7] :=
  @splitRule 26 67102511 5 9 4 3 4 [8200, 1536, 513, 56, 7] 1056 (by decide +kernel) p1932 p1933

theorem c3117 : goal 26 67102575 6 11 4 3 4 [16448, 8200, 1536, 513, 56, 7] :=
  @pairRule 26 67102575 5 10 4 3 4 [16448, 8200, 1536, 513, 56, 7] 6 14 (by decide) rfl c3116

theorem c3118 : goal 26 67102703 7 11 4 3 4 [128, 130, 16448, 8200, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67102703 6 11 4 3 4 [128, 130, 16448, 8200, 1536, 513, 448, 56, 7] 7 rfl c3117

theorem c3119 : goal 26 67102703 7 12 5 4 4 [130, 16448, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102703 7 11 5 4 4 [130, 16448, 8200, 1536, 513, 448, 56, 7] 128 (by decide +kernel) c3115 (expand (k' := 5) (z' := 4) (w' := 4) c3118 (by decide) (by decide) (by decide))

theorem c3120 : goal 26 67102703 7 13 5 4 4 [16448, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102703 7 12 5 4 4 [16448, 8200, 1536, 513, 448, 56, 7] 130 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3111 (by decide) (by decide) (by decide)) c3119

theorem c3121 : goal 26 67102703 7 14 5 4 4 [8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102703 7 13 5 4 4 [8200, 1536, 513, 448, 56, 7] 16448 (by decide +kernel) c3105 c3120

theorem c3122 : goal 26 67104751 8 14 5 4 4 [8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67104751 7 14 5 4 4 [8200, 6144, 3072, 1536, 513, 448, 56, 7] 11 rfl c3121

theorem c3123 : goal 26 67102982 3 9 5 4 4 [2310] :=
  @splitRule 26 67102982 3 8 5 4 4 [2310] 24578 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1934 (by decide) (by decide) (by decide)) p1935

theorem c3124 : goal 26 67102982 3 10 6 5 4 [] :=
  @splitRule 26 67102982 3 9 6 5 4 [] 2310 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) c3123

theorem c3125 : goal 26 67104006 4 10 6 5 4 [3072, 1536] :=
  @pinRule 26 67104006 3 10 6 5 4 [3072, 1536] 10 rfl c3124

theorem c3126 : goal 26 67104007 5 10 6 5 4 [3072, 1536, 513, 7] :=
  @pinRule 26 67104007 4 10 6 5 4 [3072, 1536, 513, 7] 0 rfl c3125

theorem c3127 : goal 26 67104519 5 11 6 5 4 [3072, 1536, 513, 7] :=
  @splitRule 26 67104519 5 10 6 5 4 [3072, 1536, 513, 7] 512 (by decide +kernel) c3126 (expand (k' := 6) (z' := 5) (w' := 4) p1936 (by decide) (by decide) (by decide))

theorem c3128 : goal 26 67108615 6 11 6 5 4 [4112, 6144, 3072, 1536, 513, 7] :=
  @pinRule 26 67108615 5 11 6 5 4 [4112, 6144, 3072, 1536, 513, 7] 12 rfl c3127

theorem c3129 : goal 26 67108623 7 11 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 56, 7] :=
  @pinRule 26 67108623 6 11 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 56, 7] 3 rfl c3128

theorem c3130 : goal 26 67108615 5 10 6 4 4 [6144, 3072, 1536, 513, 7] :=
  @splitRule 26 67108615 5 9 6 4 4 [6144, 3072, 1536, 513, 7] 1024 (by decide +kernel) p1937 (expand (k' := 6) (z' := 4) (w' := 4) p1938 (by decide) (by decide) (by decide))

theorem c3131 : goal 26 67108623 6 11 6 4 4 [8200, 6144, 3072, 1536, 513, 7] :=
  @pairRule 26 67108623 5 10 6 4 4 [8200, 6144, 3072, 1536, 513, 7] 3 13 (by decide) rfl c3130

theorem c3132 : goal 26 67108639 7 11 6 4 4 [16, 4112, 8200, 6144, 3072, 1536, 513, 56, 7] :=
  @pinRule 26 67108639 6 11 6 4 4 [16, 4112, 8200, 6144, 3072, 1536, 513, 56, 7] 4 rfl c3131

theorem c3133 : goal 26 67108639 7 12 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 56, 7] :=
  @splitRule 26 67108639 7 11 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 56, 7] 16 (by decide +kernel) c3129 (expand (k' := 6) (z' := 5) (w' := 4) c3132 (by decide) (by decide) (by decide))

theorem c3134 : goal 26 67108767 8 13 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pairRule 26 67108767 7 12 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] 7 8 (by decide) rfl c3133

theorem c3135 : goal 26 67093007 5 10 5 4 4 [8200, 513, 56, 7] :=
  @pinRule 26 67093007 4 10 5 4 4 [8200, 513, 56, 7] 3 rfl c1189

theorem c3136 : goal 26 67101471 5 11 6 4 4 [8200, 513, 56, 7] :=
  @splitRule 26 67101471 5 10 6 4 4 [8200, 513, 56, 7] 8464 (by decide +kernel) c3135 p1939

theorem c3137 : goal 26 67101535 6 11 6 4 4 [96, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67101535 5 11 6 4 4 [96, 8200, 513, 448, 56, 7] 6 rfl c3136

theorem c3138 : goal 26 67084520 5 9 4 3 4 [160, 96, 8200, 448, 56] :=
  @splitRule 26 67084520 5 8 4 3 4 [160, 96, 8200, 448, 56] 491520 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1940 (by decide) (by decide) (by decide)) p1941

theorem c3139 : goal 26 67100926 5 10 5 3 4 [160, 96, 8200, 448, 56] :=
  @splitRule 26 67100926 5 9 5 3 4 [160, 96, 8200, 448, 56] 16406 (by decide +kernel) c3138 (expand (k' := 4) (z' := 2) (w' := 4) p1942 (by decide) (by decide) (by decide))

theorem c3140 : goal 26 67100927 6 10 5 3 4 [160, 96, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67100927 5 10 5 3 4 [160, 96, 8200, 513, 448, 56, 7] 0 rfl c3139

theorem c3141 : goal 26 67101695 6 9 6 3 4 [192, 768, 160, 96, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 8 6 3 4 [192, 768, 160, 96, 8200, 513, 448, 56, 7] 24592 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p1944 (by decide) (by decide) (by decide)) p1945

theorem c3142 : goal 26 67101695 6 10 6 3 4 [768, 160, 96, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 9 6 3 4 [768, 160, 96, 8200, 513, 448, 56, 7] 192 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) p1943 (by decide) (by decide) (by decide)) c3141

theorem c3143 : goal 26 67101695 6 11 6 3 4 [160, 96, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 10 6 3 4 [160, 96, 8200, 513, 448, 56, 7] 768 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) c3140 (by decide) (by decide) (by decide)) c3142

theorem c3144 : goal 26 67101695 6 12 6 4 4 [96, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 11 6 4 4 [96, 8200, 513, 448, 56, 7] 160 (by decide +kernel) c3137 (expand (k' := 6) (z' := 4) (w' := 4) c3143 (by decide) (by decide) (by decide))

theorem c3145 : goal 26 67105791 7 12 6 4 4 [96, 4112, 8200, 6144, 513, 448, 56, 7] :=
  @pinRule 26 67105791 6 12 6 4 4 [96, 4112, 8200, 6144, 513, 448, 56, 7] 12 rfl c3144

theorem c3146 : goal 26 67106815 8 12 6 4 4 [96, 4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67106815 7 12 6 4 4 [96, 4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] 10 rfl c3145

theorem c3147 : goal 26 67086311 5 10 5 3 4 [96, 1536, 513, 448, 7] :=
  @splitRule 26 67086311 5 9 5 3 4 [96, 1536, 513, 448, 7] 34 (by decide +kernel) p1946 p1947

theorem c3148 : goal 26 67086319 6 11 5 3 4 [96, 8200, 1536, 513, 448, 7] :=
  @pairRule 26 67086319 5 10 5 3 4 [96, 8200, 1536, 513, 448, 7] 3 13 (by decide) rfl c3147

theorem c3149 : goal 26 67086335 7 11 5 3 4 [96, 4112, 8200, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67086335 6 11 5 3 4 [96, 4112, 8200, 1536, 513, 448, 56, 7] 4 rfl c3148

theorem c3150 : goal 26 67098519 5 10 4 3 4 [20480, 4112, 1536, 513, 7] :=
  @splitRule 26 67098519 5 9 4 3 4 [20480, 4112, 1536, 513, 7] 1040 (by decide +kernel) p1948 p1949

theorem c3151 : goal 26 67098583 6 10 4 3 4 [20480, 96, 4112, 1536, 513, 448, 7] :=
  @pinRule 26 67098583 5 10 4 3 4 [20480, 96, 4112, 1536, 513, 448, 7] 6 rfl c3150

theorem c3152 : goal 26 67098591 7 10 4 3 4 [20480, 96, 4112, 8200, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67098591 6 10 4 3 4 [20480, 96, 4112, 8200, 1536, 513, 448, 56, 7] 3 rfl c3151

theorem c3153 : goal 26 67106815 7 10 5 2 4 [8224, 20480, 96, 4112, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 9 5 2 4 [8224, 20480, 96, 4112, 8200, 1536, 513, 448, 56, 7] 32776 (by decide +kernel) (expand (k' := 5) (z' := 2) (w' := 4) p1950 (by decide) (by decide) (by decide)) p1951

theorem c3154 : goal 26 67106815 7 11 5 3 4 [20480, 96, 4112, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 10 5 3 4 [20480, 96, 4112, 8200, 1536, 513, 448, 56, 7] 8224 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c3152 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 3) (w' := 4) c3153 (by decide) (by decide) (by decide))

theorem c3155 : goal 26 67106815 7 12 5 3 4 [96, 4112, 8200, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 11 5 3 4 [96, 4112, 8200, 1536, 513, 448, 56, 7] 20480 (by decide +kernel) c3149 c3154

theorem c3156 : goal 26 67108863 8 12 5 3 4 [2048, 96, 4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67108863 7 12 5 3 4 [2048, 96, 4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] 11 rfl c3155

theorem c3157 : goal 26 67108863 8 13 6 4 4 [96, 4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 6 4 4 [96, 4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] 2048 (by decide +kernel) c3146 (expand (k' := 6) (z' := 4) (w' := 4) c3156 (by decide) (by decide) (by decide))

theorem c3158 : goal 26 67108863 8 14 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 6 5 4 [4112, 8200, 6144, 3072, 1536, 513, 448, 56, 7] 96 (by decide +kernel) c3134 (expand (k' := 6) (z' := 5) (w' := 4) c3157 (by decide) (by decide) (by decide))

theorem c3159 : goal 26 67108863 8 15 6 5 4 [8200, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 6 5 4 [8200, 6144, 3072, 1536, 513, 448, 56, 7] 4112 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c3122 (by decide) (by decide) (by decide)) c3158

theorem c3160 : goal 26 67108863 8 16 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] 8200 (by decide +kernel) c3100 c3159

theorem c3161 : goal 26 67108863 8 17 6 6 4 [3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 16 6 6 4 [3072, 1536, 513, 448, 56, 7] 6144 (by decide +kernel) c3068 (expand (k' := 6) (z' := 6) (w' := 4) c3160 (by decide) (by decide) (by decide))

theorem c3162 : goal 26 67096071 6 11 6 5 4 [6144, 3072, 1536, 513, 7] :=
  @pinRule 26 67096071 5 11 6 5 4 [6144, 3072, 1536, 513, 7] 11 rfl c2839

theorem c3163 : goal 26 67100423 6 12 6 5 4 [6144, 3072, 1536, 513, 7] :=
  @splitRule 26 67100423 6 11 6 5 4 [6144, 3072, 1536, 513, 7] 4352 (by decide +kernel) c3162 (expand (k' := 6) (z' := 5) (w' := 4) c3079 (by decide) (by decide) (by decide))

theorem c3164 : goal 26 67100551 7 13 6 5 4 [6144, 3072, 1536, 513, 448, 7] :=
  @pairRule 26 67100551 6 12 6 5 4 [6144, 3072, 1536, 513, 448, 7] 7 8 (by decide) rfl c3163

theorem c3165 : goal 26 67100647 7 14 6 5 4 [6144, 3072, 1536, 513, 448, 7] :=
  @splitRule 26 67100647 7 13 6 5 4 [6144, 3072, 1536, 513, 448, 7] 96 (by decide +kernel) c3164 (expand (k' := 6) (z' := 5) (w' := 4) c3098 (by decide) (by decide) (by decide))

theorem c3166 : goal 26 67100663 8 15 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] :=
  @pairRule 26 67100663 7 14 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] 4 5 (by decide) rfl c3165

theorem c3167 : goal 26 67108863 8 16 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 6 5 4 [6144, 3072, 1536, 513, 448, 56, 7] 8200 (by decide +kernel) c3166 c3159

theorem c3168 : goal 26 67093383 5 11 6 4 4 [513, 448, 7] :=
  @pairRule 26 67093383 4 10 6 4 4 [513, 448, 7] 7 8 (by decide) rfl c3073

theorem c3169 : goal 26 67093479 5 9 4 3 4 [16516, 34, 96, 513, 448, 7] :=
  @splitRule 26 67093479 5 8 4 3 4 [16516, 34, 96, 513, 448, 7] 768 (by decide +kernel) p1954 (expand (k' := 4) (z' := 3) (w' := 4) p1955 (by decide) (by decide) (by decide))

theorem c3170 : goal 26 67093479 5 10 5 4 4 [34, 96, 513, 448, 7] :=
  @splitRule 26 67093479 5 9 5 4 4 [34, 96, 513, 448, 7] 16516 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1953 (by decide) (by decide) (by decide)) c3169

theorem c3171 : goal 26 67093479 5 11 5 4 4 [96, 513, 448, 7] :=
  @splitRule 26 67093479 5 10 5 4 4 [96, 513, 448, 7] 34 (by decide +kernel) p1952 c3170

theorem c3172 : goal 26 67093479 5 12 6 4 4 [513, 448, 7] :=
  @splitRule 26 67093479 5 11 6 4 4 [513, 448, 7] 96 (by decide +kernel) c3168 (expand (k' := 6) (z' := 4) (w' := 4) c3171 (by decide) (by decide) (by decide))

theorem c3173 : goal 26 67093495 6 13 6 4 4 [513, 448, 56, 7] :=
  @pairRule 26 67093495 5 12 6 4 4 [513, 448, 56, 7] 4 5 (by decide) rfl c3172

theorem c3174 : goal 26 67092930 4 10 5 4 4 [66, 448] :=
  @splitRule 26 67092930 4 9 5 4 4 [66, 448] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1957 (by decide) (by decide) (by decide)) p1958

theorem c3175 : goal 26 67092938 5 10 5 4 4 [66, 8200, 448, 56] :=
  @pinRule 26 67092938 4 10 5 4 4 [66, 8200, 448, 56] 3 rfl c3174

theorem c3176 : goal 26 67101166 5 11 6 4 4 [66, 8200, 448, 56] :=
  @splitRule 26 67101166 5 10 6 4 4 [66, 8200, 448, 56] 8228 (by decide +kernel) c3175 p1959

theorem c3177 : goal 26 67101166 5 12 6 4 4 [8200, 448, 56] :=
  @splitRule 26 67101166 5 11 6 4 4 [8200, 448, 56] 66 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p1956 (by decide) (by decide) (by decide)) c3176

theorem c3178 : goal 26 67101167 6 12 6 4 4 [8200, 513, 448, 56, 7] :=
  @pinRule 26 67101167 5 12 6 4 4 [8200, 513, 448, 56, 7] 0 rfl c3177

theorem c3179 : goal 26 67093367 5 10 5 4 4 [96, 528, 513, 448, 7] :=
  @splitRule 26 67093367 5 9 5 4 4 [96, 528, 513, 448, 7] 48 (by decide +kernel) p1961 (expand (k' := 5) (z' := 4) (w' := 4) p1962 (by decide) (by decide) (by decide))

theorem c3180 : goal 26 67093375 6 10 5 4 4 [96, 528, 8200, 513, 448, 56, 7] :=
  @pinRule 26 67093375 5 10 5 4 4 [96, 528, 8200, 513, 448, 56, 7] 3 rfl c3179

theorem c3181 : goal 26 67101695 6 10 4 3 4 [8320, 96, 528, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 9 4 3 4 [8320, 96, 528, 8200, 513, 448, 56, 7] 6 (by decide +kernel) p1963 (expand (k' := 4) (z' := 3) (w' := 4) p1964 (by decide) (by decide) (by decide))

theorem c3182 : goal 26 67101695 6 11 5 4 4 [96, 528, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 10 5 4 4 [96, 528, 8200, 513, 448, 56, 7] 8320 (by decide +kernel) c3180 (expand (k' := 5) (z' := 4) (w' := 4) c3181 (by decide) (by decide) (by decide))

theorem c3183 : goal 26 67101695 6 12 5 4 4 [528, 8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 11 5 4 4 [528, 8200, 513, 448, 56, 7] 96 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p1960 (by decide) (by decide) (by decide)) c3182

theorem c3184 : goal 26 67101695 6 13 6 4 4 [8200, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 12 6 4 4 [8200, 513, 448, 56, 7] 528 (by decide +kernel) c3178 (expand (k' := 6) (z' := 4) (w' := 4) c3183 (by decide) (by decide) (by decide))

theorem c3185 : goal 26 67101695 6 14 6 4 4 [513, 448, 56, 7] :=
  @splitRule 26 67101695 6 13 6 4 4 [513, 448, 56, 7] 8200 (by decide +kernel) c3173 c3184

theorem c3186 : goal 26 67105791 7 14 6 4 4 [12288, 6144, 513, 448, 56, 7] :=
  @pinRule 26 67105791 6 14 6 4 4 [12288, 6144, 513, 448, 56, 7] 12 rfl c3185

theorem c3187 : goal 26 67106815 8 14 6 4 4 [12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67106815 7 14 6 4 4 [12288, 6144, 3072, 1536, 513, 448, 56, 7] 10 rfl c3186

theorem c3188 : goal 26 66585087 5 10 2 2 4 [524289, 448, 56, 7] :=
  @splitRule 26 66585087 5 9 2 2 4 [524289, 448, 56, 7] 1048584 (by decide +kernel) p1966 (expand (k' := 2) (z' := 2) (w' := 4) p1967 (by decide) (by decide) (by decide))

theorem c3189 : goal 26 66585087 5 11 2 2 4 [448, 56, 7] :=
  @splitRule 26 66585087 5 10 2 2 4 [448, 56, 7] 524289 (by decide +kernel) p1965 c3188

theorem c3190 : goal 26 67076607 5 10 3 3 4 [1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67076607 5 9 3 3 4 [1572865, 491520, 448, 56, 7] 557058 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p1969 (by decide) (by decide) (by decide)) p1970

theorem c3191 : goal 26 67076607 5 11 4 4 4 [491520, 448, 56, 7] :=
  @splitRule 26 67076607 5 10 4 4 4 [491520, 448, 56, 7] 1572865 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p1968 (by decide) (by decide) (by decide)) c3190

theorem c3192 : goal 26 67076607 5 12 5 5 4 [448, 56, 7] :=
  @splitRule 26 67076607 5 11 5 5 4 [448, 56, 7] 491520 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c3189 (by decide) (by decide) (by decide)) c3191

theorem c3193 : goal 26 67077119 6 12 5 5 4 [1536, 513, 448, 56, 7] :=
  @pinRule 26 67077119 5 12 5 5 4 [1536, 513, 448, 56, 7] 9 rfl c3192

theorem c3194 : goal 26 67101182 4 10 4 3 4 [14, 448, 56] :=
  @splitRule 26 67101182 4 9 4 3 4 [14, 448, 56] 66 (by decide +kernel) p1972 p1973

theorem c3195 : goal 26 67101182 4 11 5 4 4 [448, 56] :=
  @splitRule 26 67101182 4 10 5 4 4 [448, 56] 14 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p1971 (by decide) (by decide) (by decide)) c3194

theorem c3196 : goal 26 67102206 5 11 5 4 4 [25600, 1536, 448, 56] :=
  @pinRule 26 67102206 4 11 5 4 4 [25600, 1536, 448, 56] 10 rfl c3195

theorem c3197 : goal 26 67102207 6 11 5 4 4 [25600, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67102207 5 11 5 4 4 [25600, 1536, 513, 448, 56, 7] 0 rfl c3196

theorem c3198 : goal 26 67102207 5 10 4 2 4 [229377, 25600, 448, 56, 7] :=
  @splitRule 26 67102207 5 9 4 2 4 [229377, 25600, 448, 56, 7] 262154 (by decide +kernel) p1975 p1976

theorem c3199 : goal 26 67102207 5 11 5 3 4 [25600, 448, 56, 7] :=
  @splitRule 26 67102207 5 10 5 3 4 [25600, 448, 56, 7] 229377 (by decide +kernel) p1974 c3198

theorem c3200 : goal 26 67102719 6 11 5 3 4 [512, 25600, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67102719 5 11 5 3 4 [512, 25600, 1536, 513, 448, 56, 7] 9 rfl c3199

theorem c3201 : goal 26 67102719 6 12 5 4 4 [25600, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67102719 6 11 5 4 4 [25600, 1536, 513, 448, 56, 7] 512 (by decide +kernel) c3197 (expand (k' := 5) (z' := 4) (w' := 4) c3200 (by decide) (by decide) (by decide))

theorem c3202 : goal 26 67102719 6 13 6 5 4 [1536, 513, 448, 56, 7] :=
  @splitRule 26 67102719 6 12 6 5 4 [1536, 513, 448, 56, 7] 25600 (by decide +kernel) c3193 c3201

theorem c3203 : goal 26 67106815 7 14 6 5 4 [12288, 1536, 513, 448, 56, 7] :=
  @pairRule 26 67106815 6 13 6 5 4 [12288, 1536, 513, 448, 56, 7] 12 13 (by decide) rfl c3202

theorem c3204 : goal 26 67108863 8 14 6 5 4 [2048, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67108863 7 14 6 5 4 [2048, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 11 rfl c3203

theorem c3205 : goal 26 67108863 8 15 6 5 4 [12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 6 5 4 [12288, 6144, 3072, 1536, 513, 448, 56, 7] 2048 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c3187 (by decide) (by decide) (by decide)) c3204

theorem c3206 : goal 26 66617280 6 10 1 1 4 [24576, 12288, 6144, 3072, 1536, 448] :=
  @splitRule 26 66617280 6 9 1 1 4 [24576, 12288, 6144, 3072, 1536, 448] 524352 (by decide +kernel) p1977 p1978

theorem c3207 : goal 26 67076064 6 10 3 2 4 [458784, 24576, 12288, 6144, 3072, 1536, 448] :=
  @splitRule 26 67076064 6 9 3 2 4 [458784, 24576, 12288, 6144, 3072, 1536, 448] 544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p1979 (by decide) (by decide) (by decide)) p1980

theorem c3208 : goal 26 67076064 6 11 4 3 4 [24576, 12288, 6144, 3072, 1536, 448] :=
  @splitRule 26 67076064 6 10 4 3 4 [24576, 12288, 6144, 3072, 1536, 448] 458784 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3206 (by decide) (by decide) (by decide)) c3207

theorem c3209 : goal 26 67076080 7 12 4 3 4 [24576, 12288, 6144, 3072, 1536, 448, 56] :=
  @pairRule 26 67076080 6 11 4 3 4 [24576, 12288, 6144, 3072, 1536, 448, 56] 4 5 (by decide) rfl c3208

theorem c3210 : goal 26 67108648 6 10 3 3 4 [32776, 24576, 12288, 6144, 3072, 1536, 56] :=
  @splitRule 26 67108648 6 9 3 3 4 [32776, 24576, 12288, 6144, 3072, 1536, 56] 544 (by decide +kernel) p1981 p1982

theorem c3211 : goal 26 67108776 7 11 3 3 4 [32776, 24576, 12288, 6144, 3072, 1536, 448, 56] :=
  @pairRule 26 67108776 6 10 3 3 4 [32776, 24576, 12288, 6144, 3072, 1536, 448, 56] 7 8 (by decide) rfl c3210

theorem c3212 : goal 26 67108856 7 11 5 4 4 [80, 32776, 24576, 12288, 6144, 3072, 1536, 448, 56] :=
  @splitRule 26 67108856 7 10 5 4 4 [80, 32776, 24576, 12288, 6144, 3072, 1536, 448, 56] 48 (by decide +kernel) p1983 (expand (k' := 5) (z' := 4) (w' := 4) p1984 (by decide) (by decide) (by decide))

theorem c3213 : goal 26 67108856 7 12 5 4 4 [32776, 24576, 12288, 6144, 3072, 1536, 448, 56] :=
  @splitRule 26 67108856 7 11 5 4 4 [32776, 24576, 12288, 6144, 3072, 1536, 448, 56] 80 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3211 (by decide) (by decide) (by decide)) c3212

theorem c3214 : goal 26 67108856 7 13 5 4 4 [24576, 12288, 6144, 3072, 1536, 448, 56] :=
  @splitRule 26 67108856 7 12 5 4 4 [24576, 12288, 6144, 3072, 1536, 448, 56] 32776 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3209 (by decide) (by decide) (by decide)) c3213

theorem c3215 : goal 26 67108857 8 13 5 4 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67108857 7 13 5 4 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 0 rfl c3214

theorem c3216 : goal 26 67094012 4 11 5 3 4 [448, 56] :=
  @splitRule 26 67094012 4 10 5 3 4 [448, 56] 12 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p1985 (by decide) (by decide) (by decide)) p1986

theorem c3217 : goal 26 67102204 5 11 5 3 4 [24576, 12288, 448, 56] :=
  @pinRule 26 67102204 4 11 5 3 4 [24576, 12288, 448, 56] 13 rfl c3216

theorem c3218 : goal 26 67104252 6 11 5 3 4 [24576, 12288, 6144, 3072, 448, 56] :=
  @pinRule 26 67104252 5 11 5 3 4 [24576, 12288, 6144, 3072, 448, 56] 11 rfl c3217

theorem c3219 : goal 26 67104764 7 11 5 3 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56] :=
  @pinRule 26 67104764 6 11 5 3 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56] 9 rfl c3218

theorem c3220 : goal 26 67108861 7 11 6 3 4 [4097, 24576, 12288, 6144, 3072, 1536, 513, 448, 56] :=
  @splitRule 26 67108861 7 10 6 3 4 [4097, 24576, 12288, 6144, 3072, 1536, 513, 448, 56] 1 (by decide +kernel) p1987 p1988

theorem c3221 : goal 26 67108861 7 12 6 3 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56] :=
  @splitRule 26 67108861 7 11 6 3 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56] 4097 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 4) c3219 (by decide) (by decide) (by decide)) c3220

theorem c3222 : goal 26 67108863 8 13 6 3 4 [6, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pairRule 26 67108863 7 12 6 3 4 [6, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 1 2 (by decide) rfl c3221

theorem c3223 : goal 26 67108863 8 14 6 4 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 6 4 4 [24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c3215 (by decide) (by decide) (by decide)) (expand (k' := 6) (z' := 4) (w' := 4) c3222 (by decide) (by decide) (by decide))

theorem c3224 : goal 26 67101695 6 12 4 3 4 [49152, 24576, 513, 448, 56, 7] :=
  @splitRule 26 67101695 6 11 4 3 4 [49152, 24576, 513, 448, 56, 7] 8200 (by decide +kernel) p1989 (expand (k' := 4) (z' := 3) (w' := 4) p1990 (by decide) (by decide) (by decide))

theorem c3225 : goal 26 67105791 7 12 4 3 4 [49152, 24576, 12288, 6144, 513, 448, 56, 7] :=
  @pinRule 26 67105791 6 12 4 3 4 [49152, 24576, 12288, 6144, 513, 448, 56, 7] 12 rfl c3224

theorem c3226 : goal 26 67106815 8 12 4 3 4 [49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67106815 7 12 4 3 4 [49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 10 rfl c3225

theorem c3227 : goal 26 67106815 7 11 4 2 4 [462848, 49152, 24576, 12288, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 10 4 2 4 [462848, 49152, 24576, 12288, 1536, 513, 448, 56, 7] 32776 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p1992 (by decide) (by decide) (by decide)) p1993

theorem c3228 : goal 26 67106815 7 12 6 4 4 [49152, 24576, 12288, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67106815 7 11 6 4 4 [49152, 24576, 12288, 1536, 513, 448, 56, 7] 462848 (by decide +kernel) p1991 (expand (k' := 5) (z' := 3) (w' := 4) c3227 (by decide) (by decide) (by decide))

theorem c3229 : goal 26 67108863 8 12 6 4 4 [2048, 49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67108863 7 12 6 4 4 [2048, 49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 11 rfl c3228

theorem c3230 : goal 26 67108863 8 13 6 4 4 [49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 6 4 4 [49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 2048 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c3226 (by decide) (by decide) (by decide)) c3229

theorem c3231 : goal 26 67104767 7 11 3 2 4 [98304, 49152, 24576, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67104767 7 10 3 2 4 [98304, 49152, 24576, 3072, 1536, 513, 448, 56, 7] 10240 (by decide +kernel) p1995 p1996

theorem c3232 : goal 26 67108863 8 11 3 2 4 [4096, 98304, 49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @pinRule 26 67108863 7 11 3 2 4 [4096, 98304, 49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 12 rfl c3231

theorem c3233 : goal 26 67108863 8 12 3 2 4 [98304, 49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] :=
  @splitRule 26 67108863 8 11 3 2 4 [98304, 49152, 24576, 12288, 6144, 3072, 1536, 513, 448, 56, 7] 4096 (by decide +kernel) p1994 c3232

theorem c3234 : goal 26 66985735 6 10 3 2 4 [1028, 131584, 258, 4097, 3584, 7] :=
  @splitRule 26 66985735 6 9 3 2 4 [1028, 131584, 258, 4097, 3584, 7] 256 (by decide +kernel) p2001 (expand (k' := 3) (z' := 2) (w' := 4) p2002 (by decide) (by decide) (by decide))

theorem c3235 : goal 26 66985735 6 11 3 3 4 [131584, 258, 4097, 3584, 7] :=
  @splitRule 26 66985735 6 10 3 3 4 [131584, 258, 4097, 3584, 7] 1028 (by decide +kernel) p2000 (expand (k' := 3) (z' := 3) (w' := 4) c3234 (by decide) (by decide) (by decide))

theorem c3236 : goal 26 66985735 6 12 3 3 4 [258, 4097, 3584, 7] :=
  @splitRule 26 66985735 6 11 3 3 4 [258, 4097, 3584, 7] 131584 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1999 (by decide) (by decide) (by decide)) c3235

theorem c3237 : goal 26 66985735 6 13 3 3 4 [4097, 3584, 7] :=
  @splitRule 26 66985735 6 12 3 3 4 [4097, 3584, 7] 258 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p1998 (by decide) (by decide) (by decide)) c3236

theorem c3238 : goal 26 66985863 7 14 3 3 4 [4097, 3584, 448, 7] :=
  @pairRule 26 66985863 6 13 3 3 4 [4097, 3584, 448, 7] 7 8 (by decide) rfl c3237

theorem c3239 : goal 26 66985829 7 9 2 1 4 [528384, 1056, 262656, 131076, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985829 7 8 2 1 4 [528384, 1056, 262656, 131076, 96, 4097, 3584, 448, 7] 2304 (by decide +kernel) p2007 p2008

theorem c3240 : goal 26 66985829 7 10 2 2 4 [1056, 262656, 131076, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985829 7 9 2 2 4 [1056, 262656, 131076, 96, 4097, 3584, 448, 7] 528384 (by decide +kernel) p2006 (expand (k' := 2) (z' := 2) (w' := 4) c3239 (by decide) (by decide) (by decide))

theorem c3241 : goal 26 66985829 7 11 3 3 4 [262656, 131076, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985829 7 10 3 3 4 [262656, 131076, 96, 4097, 3584, 448, 7] 1056 (by decide +kernel) p2005 (expand (k' := 3) (z' := 3) (w' := 4) c3240 (by decide) (by decide) (by decide))

theorem c3242 : goal 26 66985829 7 12 3 3 4 [131076, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985829 7 11 3 3 4 [131076, 96, 4097, 3584, 448, 7] 262656 (by decide +kernel) p2004 c3241

theorem c3243 : goal 26 66985829 7 13 3 3 4 [96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985829 7 12 3 3 4 [96, 4097, 3584, 448, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2003 (by decide) (by decide) (by decide)) c3242

theorem c3244 : goal 26 66853351 6 9 3 2 4 [2052, 788480, 130, 96, 4097, 448, 7] :=
  @splitRule 26 66853351 6 8 3 2 4 [2052, 788480, 130, 96, 4097, 448, 7] 288 (by decide +kernel) p2011 (expand (k' := 3) (z' := 2) (w' := 4) p2012 (by decide) (by decide) (by decide))

theorem c3245 : goal 26 66853351 6 10 3 2 4 [788480, 130, 96, 4097, 448, 7] :=
  @splitRule 26 66853351 6 9 3 2 4 [788480, 130, 96, 4097, 448, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2010 (by decide) (by decide) (by decide)) c3244

theorem c3246 : goal 26 66853351 6 11 4 3 4 [130, 96, 4097, 448, 7] :=
  @splitRule 26 66853351 6 10 4 3 4 [130, 96, 4097, 448, 7] 788480 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2009 (by decide) (by decide) (by decide)) c3245

theorem c3247 : goal 26 66854375 7 12 4 3 4 [130, 96, 4097, 3584, 448, 7] :=
  @pairRule 26 66854375 6 11 4 3 4 [130, 96, 4097, 3584, 448, 7] 10 11 (by decide) rfl c3246

theorem c3248 : goal 26 66982375 6 9 3 2 4 [131076, 917504, 130, 96, 4097, 448, 7] :=
  @splitRule 26 66982375 6 8 3 2 4 [131076, 917504, 130, 96, 4097, 448, 7] 288 (by decide +kernel) p2014 (expand (k' := 3) (z' := 2) (w' := 4) p2015 (by decide) (by decide) (by decide))

theorem c3249 : goal 26 66982375 6 10 3 2 4 [917504, 130, 96, 4097, 448, 7] :=
  @splitRule 26 66982375 6 9 3 2 4 [917504, 130, 96, 4097, 448, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2013 (by decide) (by decide) (by decide)) c3248

theorem c3250 : goal 26 66982375 6 11 4 3 4 [130, 96, 4097, 448, 7] :=
  @splitRule 26 66982375 6 10 4 3 4 [130, 96, 4097, 448, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2009 (by decide) (by decide) (by decide)) c3249

theorem c3251 : goal 26 66982887 7 11 4 3 4 [131584, 130, 96, 4097, 3584, 448, 7] :=
  @pinRule 26 66982887 6 11 4 3 4 [131584, 130, 96, 4097, 3584, 448, 7] 9 rfl c3250

theorem c3252 : goal 26 66984423 5 9 4 3 4 [130, 96, 4097, 448, 7] :=
  @splitRule 26 66984423 5 8 4 3 4 [130, 96, 4097, 448, 7] 36 (by decide +kernel) p2016 (expand (k' := 4) (z' := 3) (w' := 4) p2017 (by decide) (by decide) (by decide))

theorem c3253 : goal 26 66984935 6 10 4 3 4 [131584, 130, 96, 4097, 448, 7] :=
  @pairRule 26 66984935 5 9 4 3 4 [131584, 130, 96, 4097, 448, 7] 9 17 (by decide) rfl c3252

theorem c3254 : goal 26 66985959 7 11 4 3 4 [3072, 131584, 130, 96, 4097, 3584, 448, 7] :=
  @pairRule 26 66985959 6 10 4 3 4 [3072, 131584, 130, 96, 4097, 3584, 448, 7] 10 11 (by decide) rfl c3253

theorem c3255 : goal 26 66985959 7 12 4 3 4 [131584, 130, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985959 7 11 4 3 4 [131584, 130, 96, 4097, 3584, 448, 7] 3072 (by decide +kernel) c3251 c3254

theorem c3256 : goal 26 66985959 7 13 4 3 4 [130, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985959 7 12 4 3 4 [130, 96, 4097, 3584, 448, 7] 131584 (by decide +kernel) c3247 c3255

theorem c3257 : goal 26 66985959 7 14 4 3 4 [96, 4097, 3584, 448, 7] :=
  @splitRule 26 66985959 7 13 4 3 4 [96, 4097, 3584, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c3243 (by decide) (by decide) (by decide)) c3256

theorem c3258 : goal 26 66985959 7 15 4 3 4 [4097, 3584, 448, 7] :=
  @splitRule 26 66985959 7 14 4 3 4 [4097, 3584, 448, 7] 96 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c3238 (by decide) (by decide) (by decide)) c3257

theorem c3259 : goal 26 66985975 8 16 4 3 4 [4097, 3584, 448, 56, 7] :=
  @pairRule 26 66985975 7 15 4 3 4 [4097, 3584, 448, 56, 7] 4 5 (by decide) rfl c3258

theorem c3260 : goal 26 66920237 7 9 2 1 4 [524544, 1056, 262656, 260, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920237 7 8 2 1 4 [524544, 1056, 262656, 260, 65544, 4097, 3584, 56, 7] 67584 (by decide +kernel) p2022 p2023

theorem c3261 : goal 26 66920237 7 10 2 2 4 [1056, 262656, 260, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920237 7 9 2 2 4 [1056, 262656, 260, 65544, 4097, 3584, 56, 7] 524544 (by decide +kernel) p2021 (expand (k' := 2) (z' := 2) (w' := 4) c3260 (by decide) (by decide) (by decide))

theorem c3262 : goal 26 66920237 7 11 3 3 4 [262656, 260, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920237 7 10 3 3 4 [262656, 260, 65544, 4097, 3584, 56, 7] 1056 (by decide +kernel) p2020 (expand (k' := 3) (z' := 3) (w' := 4) c3261 (by decide) (by decide) (by decide))

theorem c3263 : goal 26 66920237 7 12 3 3 4 [260, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920237 7 11 3 3 4 [260, 65544, 4097, 3584, 56, 7] 262656 (by decide +kernel) p2019 c3262

theorem c3264 : goal 26 66920237 7 13 3 3 4 [65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920237 7 12 3 3 4 [65544, 4097, 3584, 56, 7] 260 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2018 (by decide) (by decide) (by decide)) c3263

theorem c3265 : goal 26 66918463 6 9 3 2 4 [2052, 788480, 18, 65544, 4097, 56, 7] :=
  @splitRule 26 66918463 6 8 3 2 4 [2052, 788480, 18, 65544, 4097, 56, 7] 65568 (by decide +kernel) p2026 (expand (k' := 3) (z' := 2) (w' := 4) p2027 (by decide) (by decide) (by decide))

theorem c3266 : goal 26 66918463 6 10 3 2 4 [788480, 18, 65544, 4097, 56, 7] :=
  @splitRule 26 66918463 6 9 3 2 4 [788480, 18, 65544, 4097, 56, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2025 (by decide) (by decide) (by decide)) c3265

theorem c3267 : goal 26 66918463 6 11 4 3 4 [18, 65544, 4097, 56, 7] :=
  @splitRule 26 66918463 6 10 4 3 4 [18, 65544, 4097, 56, 7] 788480 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2024 (by decide) (by decide) (by decide)) c3266

theorem c3268 : goal 26 66919487 7 12 4 3 4 [18, 65544, 4097, 3584, 56, 7] :=
  @pairRule 26 66919487 6 11 4 3 4 [18, 65544, 4097, 3584, 56, 7] 10 11 (by decide) rfl c3267

theorem c3269 : goal 26 66918975 7 11 4 3 4 [768, 18, 65544, 4097, 3584, 56, 7] :=
  @pinRule 26 66918975 6 11 4 3 4 [768, 18, 65544, 4097, 3584, 56, 7] 9 rfl c3267

theorem c3270 : goal 26 66920255 7 10 4 2 4 [4128, 1280, 768, 18, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920255 7 9 4 2 4 [4128, 1280, 768, 18, 65544, 4097, 3584, 56, 7] 512 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p2029 (by decide) (by decide) (by decide)) p2030

theorem c3271 : goal 26 66920255 7 11 4 3 4 [1280, 768, 18, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920255 7 10 4 3 4 [1280, 768, 18, 65544, 4097, 3584, 56, 7] 4128 (by decide +kernel) p2028 (expand (k' := 4) (z' := 3) (w' := 4) c3270 (by decide) (by decide) (by decide))

theorem c3272 : goal 26 66920255 7 12 4 3 4 [768, 18, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920255 7 11 4 3 4 [768, 18, 65544, 4097, 3584, 56, 7] 1280 (by decide +kernel) c3269 c3271

theorem c3273 : goal 26 66920255 7 13 4 3 4 [18, 65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920255 7 12 4 3 4 [18, 65544, 4097, 3584, 56, 7] 768 (by decide +kernel) c3268 c3272

theorem c3274 : goal 26 66920255 7 14 4 3 4 [65544, 4097, 3584, 56, 7] :=
  @splitRule 26 66920255 7 13 4 3 4 [65544, 4097, 3584, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c3264 (by decide) (by decide) (by decide)) c3273

theorem c3275 : goal 26 66920383 8 15 4 3 4 [65544, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 66920383 7 14 4 3 4 [65544, 4097, 3584, 448, 56, 7] 7 8 (by decide) rfl c3274

theorem c3276 : goal 26 66781695 7 12 3 3 4 [131136, 65544, 4097, 448, 56, 7] :=
  @pinRule 26 66781695 6 12 3 3 4 [131136, 65544, 4097, 448, 56, 7] 0 rfl c2645

theorem c3277 : goal 26 66787821 7 9 2 1 4 [524292, 160, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787821 7 8 2 1 4 [524292, 160, 6144, 131136, 65544, 4097, 448, 56, 7] 65792 (by decide +kernel) p2033 p2034

theorem c3278 : goal 26 66787821 7 10 2 2 4 [160, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787821 7 9 2 2 4 [160, 6144, 131136, 65544, 4097, 448, 56, 7] 524292 (by decide +kernel) p2032 (expand (k' := 2) (z' := 2) (w' := 4) c3277 (by decide) (by decide) (by decide))

theorem c3279 : goal 26 66787821 7 11 3 3 4 [6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787821 7 10 3 3 4 [6144, 131136, 65544, 4097, 448, 56, 7] 160 (by decide +kernel) p2031 (expand (k' := 3) (z' := 3) (w' := 4) c3278 (by decide) (by decide) (by decide))

theorem c3280 : goal 26 66785663 7 10 3 2 4 [18, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @pinRule 26 66785663 6 10 3 2 4 [18, 6144, 131136, 65544, 4097, 448, 56, 7] 12 rfl c2651

theorem c3281 : goal 26 66656671 6 9 3 2 4 [2176, 18, 6144, 65544, 4097, 56, 7] :=
  @splitRule 26 66656671 6 8 3 2 4 [2176, 18, 6144, 65544, 4097, 56, 7] 384 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2035 (by decide) (by decide) (by decide)) p2036

theorem c3282 : goal 26 66656735 7 9 3 2 4 [2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @pinRule 26 66656735 6 9 3 2 4 [2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] 6 rfl c3281

theorem c3283 : goal 26 66787839 7 8 3 2 4 [65540, 131104, 2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787839 7 7 3 2 4 [65540, 131104, 2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] 524289 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2038 (by decide) (by decide) (by decide)) p2039

theorem c3284 : goal 26 66787839 7 9 3 2 4 [131104, 2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787839 7 8 3 2 4 [131104, 2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2037 (by decide) (by decide) (by decide)) c3283

theorem c3285 : goal 26 66787839 7 10 3 2 4 [2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787839 7 9 3 2 4 [2176, 18, 6144, 131136, 65544, 4097, 448, 56, 7] 131104 (by decide +kernel) c3282 c3284

theorem c3286 : goal 26 66787839 7 11 3 2 4 [18, 6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787839 7 10 3 2 4 [18, 6144, 131136, 65544, 4097, 448, 56, 7] 2176 (by decide +kernel) c3280 c3285

theorem c3287 : goal 26 66787839 7 12 3 3 4 [6144, 131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787839 7 11 3 3 4 [6144, 131136, 65544, 4097, 448, 56, 7] 18 (by decide +kernel) c3279 (expand (k' := 3) (z' := 3) (w' := 4) c3286 (by decide) (by decide) (by decide))

theorem c3288 : goal 26 66787839 7 13 3 3 4 [131136, 65544, 4097, 448, 56, 7] :=
  @splitRule 26 66787839 7 12 3 3 4 [131136, 65544, 4097, 448, 56, 7] 6144 (by decide +kernel) c3276 c3287

theorem c3289 : goal 26 66788863 8 14 3 3 4 [131136, 65544, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 66788863 7 13 3 3 4 [131136, 65544, 4097, 3584, 448, 56, 7] 10 11 (by decide) rfl c3288

theorem c3290 : goal 26 66981872 6 9 2 2 4 [272, 524336, 1152, 262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 8 2 2 4 [272, 524336, 1152, 262656, 131136, 3584, 448] 288 (by decide +kernel) p2043 p2044

theorem c3291 : goal 26 66981872 6 10 2 2 4 [524336, 1152, 262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 9 2 2 4 [524336, 1152, 262656, 131136, 3584, 448] 272 (by decide +kernel) p2042 c3290

theorem c3292 : goal 26 66981872 6 11 3 3 4 [1152, 262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 10 3 3 4 [1152, 262656, 131136, 3584, 448] 524336 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p2041 (by decide) (by decide) (by decide)) c3291

theorem c3293 : goal 26 66981872 6 12 3 3 4 [262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 11 3 3 4 [262656, 131136, 3584, 448] 1152 (by decide +kernel) p2040 c3292

theorem c3294 : goal 26 66981880 7 12 3 3 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66981880 6 12 3 3 4 [262656, 131136, 65544, 3584, 448, 56] 3 rfl c3293

theorem c3295 : goal 26 67051368 7 9 2 1 4 [524320, 1280, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051368 7 8 2 1 4 [524320, 1280, 69632, 262656, 131136, 65544, 3584, 448, 56] 133120 (by decide +kernel) p2047 p2048

theorem c3296 : goal 26 67051368 7 10 2 2 4 [1280, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051368 7 9 2 2 4 [1280, 69632, 262656, 131136, 65544, 3584, 448, 56] 524320 (by decide +kernel) p2046 (expand (k' := 2) (z' := 2) (w' := 4) c3295 (by decide) (by decide) (by decide))

theorem c3297 : goal 26 67051368 7 11 3 3 4 [69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051368 7 10 3 3 4 [69632, 262656, 131136, 65544, 3584, 448, 56] 1280 (by decide +kernel) p2045 (expand (k' := 3) (z' := 3) (w' := 4) c3296 (by decide) (by decide) (by decide))

theorem c3298 : goal 26 66980856 6 9 3 2 4 [2056, 144, 262656, 131136, 3584, 448, 56] :=
  @splitRule 26 66980856 6 8 3 2 4 [2056, 144, 262656, 131136, 3584, 448, 56] 131328 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2050 (by decide) (by decide) (by decide)) p2051

theorem c3299 : goal 26 66980856 6 10 3 2 4 [144, 262656, 131136, 3584, 448, 56] :=
  @splitRule 26 66980856 6 9 3 2 4 [144, 262656, 131136, 3584, 448, 56] 2056 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2049 (by decide) (by decide) (by decide)) c3298

theorem c3300 : goal 26 67046392 7 10 3 2 4 [144, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 67046392 6 10 3 2 4 [144, 69632, 262656, 131136, 65544, 3584, 448, 56] 16 rfl c3299

theorem c3301 : goal 26 66788600 6 9 3 2 4 [5120, 144, 69632, 131136, 65544, 448, 56] :=
  @splitRule 26 66788600 6 8 3 2 4 [5120, 144, 69632, 131136, 65544, 448, 56] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2052 (by decide) (by decide) (by decide)) p2053

theorem c3302 : goal 26 66789112 7 9 3 2 4 [5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66789112 6 9 3 2 4 [5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] 9 rfl c3301

theorem c3303 : goal 26 67051512 7 8 3 2 4 [131104, 262400, 5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051512 7 7 3 2 4 [131104, 262400, 5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] 524296 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2055 (by decide) (by decide) (by decide)) p2056

theorem c3304 : goal 26 67051512 7 9 3 2 4 [262400, 5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051512 7 8 3 2 4 [262400, 5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2054 (by decide) (by decide) (by decide)) c3303

theorem c3305 : goal 26 67051512 7 10 3 2 4 [5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051512 7 9 3 2 4 [5120, 144, 69632, 262656, 131136, 65544, 3584, 448, 56] 262400 (by decide +kernel) c3302 c3304

theorem c3306 : goal 26 67051512 7 11 3 2 4 [144, 69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051512 7 10 3 2 4 [144, 69632, 262656, 131136, 65544, 3584, 448, 56] 5120 (by decide +kernel) c3300 c3305

theorem c3307 : goal 26 67051512 7 12 3 3 4 [69632, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051512 7 11 3 3 4 [69632, 262656, 131136, 65544, 3584, 448, 56] 144 (by decide +kernel) c3297 (expand (k' := 3) (z' := 3) (w' := 4) c3306 (by decide) (by decide) (by decide))

theorem c3308 : goal 26 67051512 7 13 3 3 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051512 7 12 3 3 4 [262656, 131136, 65544, 3584, 448, 56] 69632 (by decide +kernel) c3294 c3307

theorem c3309 : goal 26 67051513 8 13 3 3 4 [262656, 131136, 65544, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67051513 7 13 3 3 4 [262656, 131136, 65544, 4097, 3584, 448, 56, 7] 0 rfl c3308

theorem c3310 : goal 26 66785272 6 10 3 3 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66785272 5 10 3 3 4 [262656, 131136, 65544, 3584, 448, 56] 9 rfl c2683

theorem c3311 : goal 26 66985968 5 9 3 3 4 [266244, 262656, 131136, 3584, 448] :=
  @splitRule 26 66985968 5 8 3 3 4 [266244, 262656, 131136, 3584, 448] 524464 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p2057 (by decide) (by decide) (by decide)) p2058

theorem c3312 : goal 26 66985976 6 9 3 3 4 [266244, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66985976 5 9 3 3 4 [266244, 262656, 131136, 65544, 3584, 448, 56] 3 rfl c3311

theorem c3313 : goal 26 67051516 6 9 3 3 4 [65540, 266244, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051516 6 8 3 3 4 [65540, 266244, 262656, 131136, 65544, 3584, 448, 56] 263168 (by decide +kernel) p2059 (expand (k' := 3) (z' := 3) (w' := 4) p2060 (by decide) (by decide) (by decide))

theorem c3314 : goal 26 67051516 6 10 3 3 4 [266244, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051516 6 9 3 3 4 [266244, 262656, 131136, 65544, 3584, 448, 56] 65540 (by decide +kernel) c3312 c3313

theorem c3315 : goal 26 67051516 6 11 4 4 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67051516 6 10 4 4 4 [262656, 131136, 65544, 3584, 448, 56] 266244 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c3310 (by decide) (by decide) (by decide)) c3314

theorem c3316 : goal 26 67051517 7 12 4 4 4 [262656, 131136, 65544, 4097, 3584, 448, 56] :=
  @pairRule 26 67051517 6 11 4 4 4 [262656, 131136, 65544, 4097, 3584, 448, 56] 0 12 (by decide) rfl c3315

theorem c3317 : goal 26 67051519 8 13 4 4 4 [6, 262656, 131136, 65544, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67051519 7 12 4 4 4 [6, 262656, 131136, 65544, 4097, 3584, 448, 56, 7] 1 2 (by decide) rfl c3316

theorem c3318 : goal 26 67051519 8 14 4 4 4 [262656, 131136, 65544, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67051519 8 13 4 4 4 [262656, 131136, 65544, 4097, 3584, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3309 (by decide) (by decide) (by decide)) c3317

theorem c3319 : goal 26 67051519 8 15 4 4 4 [131136, 65544, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67051519 8 14 4 4 4 [131136, 65544, 4097, 3584, 448, 56, 7] 262656 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3289 (by decide) (by decide) (by decide)) c3318

theorem c3320 : goal 26 67051519 8 16 4 4 4 [65544, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67051519 8 15 4 4 4 [65544, 4097, 3584, 448, 56, 7] 131136 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3275 (by decide) (by decide) (by decide)) c3319

theorem c3321 : goal 26 67051519 8 17 4 4 4 [4097, 3584, 448, 56, 7] :=
  @splitRule 26 67051519 8 16 4 4 4 [4097, 3584, 448, 56, 7] 65544 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3259 (by decide) (by decide) (by decide)) c3320

theorem c3322 : goal 26 67041287 5 11 4 4 4 [57344, 4097, 7] :=
  @splitRule 26 67041287 5 10 4 4 4 [57344, 4097, 7] 10240 (by decide +kernel) p2061 p2062

theorem c3323 : goal 26 67042311 6 12 4 4 4 [57344, 4097, 3584, 7] :=
  @pairRule 26 67042311 5 11 4 4 4 [57344, 4097, 3584, 7] 10 11 (by decide) rfl c3322

theorem c3324 : goal 26 67042309 5 10 4 3 4 [139264, 57344, 4097, 7] :=
  @splitRule 26 67042309 5 9 4 3 4 [139264, 57344, 4097, 7] 16388 (by decide +kernel) p2064 (expand (k' := 4) (z' := 3) (w' := 4) p2065 (by decide) (by decide) (by decide))

theorem c3325 : goal 26 67042821 6 10 4 3 4 [139264, 768, 57344, 4097, 3584, 7] :=
  @pinRule 26 67042821 5 10 4 3 4 [139264, 768, 57344, 4097, 3584, 7] 9 rfl c3324

theorem c3326 : goal 26 67043079 6 9 4 3 4 [20480, 258, 139264, 768, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043079 6 8 4 3 4 [20480, 258, 139264, 768, 57344, 4097, 3584, 7] 132096 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2067 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p2068 (by decide) (by decide) (by decide))

theorem c3327 : goal 26 67043079 6 10 4 3 4 [258, 139264, 768, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043079 6 9 4 3 4 [258, 139264, 768, 57344, 4097, 3584, 7] 20480 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2066 (by decide) (by decide) (by decide)) c3326

theorem c3328 : goal 26 67043079 6 11 4 3 4 [139264, 768, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043079 6 10 4 3 4 [139264, 768, 57344, 4097, 3584, 7] 258 (by decide +kernel) c3325 c3327

theorem c3329 : goal 26 67043079 6 12 4 4 4 [768, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043079 6 11 4 4 4 [768, 57344, 4097, 3584, 7] 139264 (by decide +kernel) p2063 (expand (k' := 4) (z' := 4) (w' := 4) c3328 (by decide) (by decide) (by decide))

theorem c3330 : goal 26 67043079 6 13 4 4 4 [57344, 4097, 3584, 7] :=
  @splitRule 26 67043079 6 12 4 4 4 [57344, 4097, 3584, 7] 768 (by decide +kernel) c3323 c3329

theorem c3331 : goal 26 67043207 7 14 4 4 4 [57344, 4097, 3584, 448, 7] :=
  @pairRule 26 67043207 6 13 4 4 4 [57344, 4097, 3584, 448, 7] 7 8 (by decide) rfl c3330

theorem c3332 : goal 26 66910597 5 10 4 3 4 [10240, 57344, 4097, 7] :=
  @splitRule 26 66910597 5 9 4 3 4 [10240, 57344, 4097, 7] 16388 (by decide +kernel) p2070 (expand (k' := 4) (z' := 3) (w' := 4) p2071 (by decide) (by decide) (by decide))

theorem c3333 : goal 26 66910661 6 10 4 3 4 [10240, 96, 57344, 4097, 448, 7] :=
  @pinRule 26 66910661 5 10 4 3 4 [10240, 96, 57344, 4097, 448, 7] 6 rfl c3332

theorem c3334 : goal 26 66910695 6 9 4 3 4 [20480, 34, 10240, 96, 57344, 4097, 448, 7] :=
  @splitRule 26 66910695 6 8 4 3 4 [20480, 34, 10240, 96, 57344, 4097, 448, 7] 2176 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2073 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p2074 (by decide) (by decide) (by decide))

theorem c3335 : goal 26 66910695 6 10 4 3 4 [34, 10240, 96, 57344, 4097, 448, 7] :=
  @splitRule 26 66910695 6 9 4 3 4 [34, 10240, 96, 57344, 4097, 448, 7] 20480 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2072 (by decide) (by decide) (by decide)) c3334

theorem c3336 : goal 26 66910695 6 11 4 3 4 [10240, 96, 57344, 4097, 448, 7] :=
  @splitRule 26 66910695 6 10 4 3 4 [10240, 96, 57344, 4097, 448, 7] 34 (by decide +kernel) c3333 c3335

theorem c3337 : goal 26 66910695 6 12 4 4 4 [96, 57344, 4097, 448, 7] :=
  @splitRule 26 66910695 6 11 4 4 4 [96, 57344, 4097, 448, 7] 10240 (by decide +kernel) p2069 (expand (k' := 4) (z' := 4) (w' := 4) c3336 (by decide) (by decide) (by decide))

theorem c3338 : goal 26 66911719 7 13 4 4 4 [96, 57344, 4097, 3584, 448, 7] :=
  @pairRule 26 66911719 6 12 4 4 4 [96, 57344, 4097, 3584, 448, 7] 10 11 (by decide) rfl c3337

theorem c3339 : goal 26 67018501 5 10 4 3 4 [131584, 4097, 3584, 7] :=
  @splitRule 26 67018501 5 9 4 3 4 [131584, 4097, 3584, 7] 1028 (by decide +kernel) p2075 (expand (k' := 4) (z' := 3) (w' := 4) p2076 (by decide) (by decide) (by decide))

theorem c3340 : goal 26 67034885 6 11 4 3 4 [131584, 57344, 4097, 3584, 7] :=
  @pairRule 26 67034885 5 10 4 3 4 [131584, 57344, 4097, 3584, 7] 14 15 (by decide) rfl c3339

theorem c3341 : goal 26 67033861 5 10 4 4 4 [131584, 4097, 3584, 7] :=
  @splitRule 26 67033861 5 9 4 4 4 [131584, 4097, 3584, 7] 49408 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2077 (by decide) (by decide) (by decide)) p2078

theorem c3342 : goal 26 67042053 6 10 4 4 4 [8320, 131584, 57344, 4097, 3584, 7] :=
  @pinRule 26 67042053 5 10 4 4 4 [8320, 131584, 57344, 4097, 3584, 7] 13 rfl c3341

theorem c3343 : goal 26 67024517 6 9 2 2 4 [1152, 8320, 131584, 57344, 4097, 3584, 7] :=
  @splitRule 26 67024517 6 8 2 2 4 [1152, 8320, 131584, 57344, 4097, 3584, 7] 294912 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2079 (by decide) (by decide) (by decide)) p2080

theorem c3344 : goal 26 67043205 6 9 3 2 4 [18688, 1152, 8320, 131584, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043205 6 8 3 2 4 [18688, 1152, 8320, 131584, 57344, 4097, 3584, 7] 1280 (by decide +kernel) p2081 (expand (k' := 3) (z' := 2) (w' := 4) p2082 (by decide) (by decide) (by decide))

theorem c3345 : goal 26 67043205 6 10 4 3 4 [1152, 8320, 131584, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043205 6 9 4 3 4 [1152, 8320, 131584, 57344, 4097, 3584, 7] 18688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3343 (by decide) (by decide) (by decide)) c3344

theorem c3346 : goal 26 67043205 6 11 4 4 4 [8320, 131584, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043205 6 10 4 4 4 [8320, 131584, 57344, 4097, 3584, 7] 1152 (by decide +kernel) c3342 (expand (k' := 4) (z' := 4) (w' := 4) c3345 (by decide) (by decide) (by decide))

theorem c3347 : goal 26 67043205 6 12 4 4 4 [131584, 57344, 4097, 3584, 7] :=
  @splitRule 26 67043205 6 11 4 4 4 [131584, 57344, 4097, 3584, 7] 8320 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3340 (by decide) (by decide) (by decide)) c3346

theorem c3348 : goal 26 67043269 7 12 4 4 4 [131584, 96, 57344, 4097, 3584, 448, 7] :=
  @pinRule 26 67043269 6 12 4 4 4 [131584, 96, 57344, 4097, 3584, 448, 7] 6 rfl c3347

theorem c3349 : goal 26 66984803 6 9 2 2 4 [34, 131584, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 66984803 6 8 2 2 4 [34, 131584, 96, 4097, 3584, 448, 7] 262400 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2083 (by decide) (by decide) (by decide)) p2084

theorem c3350 : goal 26 67017703 6 9 3 2 4 [32900, 34, 131584, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 67017703 6 8 3 2 4 [32900, 34, 131584, 96, 4097, 3584, 448, 7] 32770 (by decide +kernel) p2085 (expand (k' := 3) (z' := 2) (w' := 4) p2086 (by decide) (by decide) (by decide))

theorem c3351 : goal 26 67017703 6 10 4 3 4 [34, 131584, 96, 4097, 3584, 448, 7] :=
  @splitRule 26 67017703 6 9 4 3 4 [34, 131584, 96, 4097, 3584, 448, 7] 32900 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3349 (by decide) (by decide) (by decide)) c3350

theorem c3352 : goal 26 67034087 7 11 4 3 4 [34, 131584, 96, 57344, 4097, 3584, 448, 7] :=
  @pairRule 26 67034087 6 10 4 3 4 [34, 131584, 96, 57344, 4097, 3584, 448, 7] 14 15 (by decide) rfl c3351

theorem c3353 : goal 26 66781125 6 10 3 2 4 [9216, 131584, 57344, 4097, 3584, 448, 7] :=
  @splitRule 26 66781125 6 9 3 2 4 [9216, 131584, 57344, 4097, 3584, 448, 7] 68 (by decide +kernel) p2087 p2088

theorem c3354 : goal 26 66781157 7 10 3 2 4 [9216, 34, 131584, 96, 57344, 4097, 3584, 448, 7] :=
  @pinRule 26 66781157 6 10 3 2 4 [9216, 34, 131584, 96, 57344, 4097, 3584, 448, 7] 5 rfl c3353

theorem c3355 : goal 26 67043303 7 11 4 3 4 [9216, 34, 131584, 96, 57344, 4097, 3584, 448, 7] :=
  @splitRule 26 67043303 7 10 4 3 4 [9216, 34, 131584, 96, 57344, 4097, 3584, 448, 7] 262146 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c3354 (by decide) (by decide) (by decide)) p2089

theorem c3356 : goal 26 67043303 7 12 4 3 4 [34, 131584, 96, 57344, 4097, 3584, 448, 7] :=
  @splitRule 26 67043303 7 11 4 3 4 [34, 131584, 96, 57344, 4097, 3584, 448, 7] 9216 (by decide +kernel) c3352 c3355

theorem c3357 : goal 26 67043303 7 13 4 4 4 [131584, 96, 57344, 4097, 3584, 448, 7] :=
  @splitRule 26 67043303 7 12 4 4 4 [131584, 96, 57344, 4097, 3584, 448, 7] 34 (by decide +kernel) c3348 (expand (k' := 4) (z' := 4) (w' := 4) c3356 (by decide) (by decide) (by decide))

theorem c3358 : goal 26 67043303 7 14 4 4 4 [96, 57344, 4097, 3584, 448, 7] :=
  @splitRule 26 67043303 7 13 4 4 4 [96, 57344, 4097, 3584, 448, 7] 131584 (by decide +kernel) c3338 c3357

theorem c3359 : goal 26 67043303 7 15 4 4 4 [57344, 4097, 3584, 448, 7] :=
  @splitRule 26 67043303 7 14 4 4 4 [57344, 4097, 3584, 448, 7] 96 (by decide +kernel) c3331 c3358

theorem c3360 : goal 26 67043319 8 16 4 4 4 [57344, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67043319 7 15 4 4 4 [57344, 4097, 3584, 448, 56, 7] 4 5 (by decide) rfl c3359

theorem c3361 : goal 26 66973224 6 9 2 1 4 [1056768, 524800, 262176, 65544, 57344, 3584, 56] :=
  @splitRule 26 66973224 6 8 2 1 4 [1056768, 524800, 262176, 65544, 57344, 3584, 56] 540672 (by decide +kernel) p2093 (expand (k' := 2) (z' := 1) (w' := 4) p2094 (by decide) (by decide) (by decide))

theorem c3362 : goal 26 66973224 6 10 2 1 4 [524800, 262176, 65544, 57344, 3584, 56] :=
  @splitRule 26 66973224 6 9 2 1 4 [524800, 262176, 65544, 57344, 3584, 56] 1056768 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p2092 (by decide) (by decide) (by decide)) c3361

theorem c3363 : goal 26 66973224 6 11 2 1 4 [262176, 65544, 57344, 3584, 56] :=
  @splitRule 26 66973224 6 10 2 1 4 [262176, 65544, 57344, 3584, 56] 524800 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p2091 (by decide) (by decide) (by decide)) c3362

theorem c3364 : goal 26 66973224 6 12 2 2 4 [65544, 57344, 3584, 56] :=
  @splitRule 26 66973224 6 11 2 2 4 [65544, 57344, 3584, 56] 262176 (by decide +kernel) p2090 (expand (k' := 2) (z' := 2) (w' := 4) c3363 (by decide) (by decide) (by decide))

theorem c3365 : goal 26 66842152 5 10 3 2 4 [65544, 57344, 3584, 56] :=
  @splitRule 26 66842152 5 9 3 2 4 [65544, 57344, 3584, 56] 131584 (by decide +kernel) p2095 p2096

theorem c3366 : goal 26 66842408 6 11 3 2 4 [131332, 65544, 57344, 3584, 56] :=
  @pairRule 26 66842408 5 10 3 2 4 [131332, 65544, 57344, 3584, 56] 8 17 (by decide) rfl c3365

theorem c3367 : goal 26 67104556 6 10 3 2 4 [768, 262148, 131332, 65544, 57344, 3584, 56] :=
  @splitRule 26 67104556 6 9 3 2 4 [768, 262148, 131332, 65544, 57344, 3584, 56] 8224 (by decide +kernel) p2098 p2099

theorem c3368 : goal 26 67104556 6 11 3 3 4 [262148, 131332, 65544, 57344, 3584, 56] :=
  @splitRule 26 67104556 6 10 3 3 4 [262148, 131332, 65544, 57344, 3584, 56] 768 (by decide +kernel) p2097 (expand (k' := 3) (z' := 3) (w' := 4) c3367 (by decide) (by decide) (by decide))

theorem c3369 : goal 26 67104556 6 12 3 3 4 [131332, 65544, 57344, 3584, 56] :=
  @splitRule 26 67104556 6 11 3 3 4 [131332, 65544, 57344, 3584, 56] 262148 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3366 (by decide) (by decide) (by decide)) c3368

theorem c3370 : goal 26 67104556 6 13 4 4 4 [65544, 57344, 3584, 56] :=
  @splitRule 26 67104556 6 12 4 4 4 [65544, 57344, 3584, 56] 131332 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c3364 (by decide) (by decide) (by decide)) c3369

theorem c3371 : goal 26 67104684 7 14 4 4 4 [65544, 57344, 3584, 448, 56] :=
  @pairRule 26 67104684 6 13 4 4 4 [65544, 57344, 3584, 448, 56] 7 8 (by decide) rfl c3370

theorem c3372 : goal 26 67104234 7 13 4 4 4 [66, 65544, 57344, 3584, 448, 56] :=
  @pairRule 26 67104234 6 12 4 4 4 [66, 65544, 57344, 3584, 448, 56] 10 11 (by decide) rfl c2744

theorem c3373 : goal 26 67104618 7 12 4 4 4 [516, 66, 65544, 57344, 3584, 448, 56] :=
  @pinRule 26 67104618 6 12 4 4 4 [516, 66, 65544, 57344, 3584, 448, 56] 9 rfl c2750

theorem c3374 : goal 26 67104644 5 10 3 2 4 [459008, 132, 516, 57344, 3584] :=
  @splitRule 26 67104644 5 9 3 2 4 [459008, 132, 516, 57344, 3584] 1280 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2101 (by decide) (by decide) (by decide)) p2102

theorem c3375 : goal 26 67104644 5 11 4 3 4 [132, 516, 57344, 3584] :=
  @splitRule 26 67104644 5 10 4 3 4 [132, 516, 57344, 3584] 459008 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2100 (by decide) (by decide) (by decide)) c3374

theorem c3376 : goal 26 67104708 6 11 4 3 4 [132, 516, 66, 57344, 3584, 448] :=
  @pinRule 26 67104708 5 11 4 3 4 [132, 516, 66, 57344, 3584, 448] 6 rfl c3375

theorem c3377 : goal 26 67104716 7 11 4 3 4 [132, 516, 66, 65544, 57344, 3584, 448, 56] :=
  @pinRule 26 67104716 6 11 4 3 4 [132, 516, 66, 65544, 57344, 3584, 448, 56] 3 rfl c3376

theorem c3378 : goal 26 66973612 6 9 3 2 4 [8224, 132, 516, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 66973612 6 8 3 2 4 [8224, 132, 516, 65544, 57344, 3584, 448, 56] 65792 (by decide +kernel) p2104 (expand (k' := 3) (z' := 2) (w' := 4) p2105 (by decide) (by decide) (by decide))

theorem c3379 : goal 26 66973612 6 10 3 2 4 [132, 516, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 66973612 6 9 3 2 4 [132, 516, 65544, 57344, 3584, 448, 56] 8224 (by decide +kernel) p2103 c3378

theorem c3380 : goal 26 66973614 7 10 3 2 4 [34, 132, 516, 66, 65544, 57344, 3584, 448, 56] :=
  @pinRule 26 66973614 6 10 3 2 4 [34, 132, 516, 66, 65544, 57344, 3584, 448, 56] 1 rfl c3379

theorem c3381 : goal 26 67104750 7 9 3 1 4 [794880, 131136, 34, 132, 516, 66, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 8 3 1 4 [794880, 131136, 34, 132, 516, 66, 65544, 57344, 3584, 448, 56] 66560 (by decide +kernel) (expand (k' := 3) (z' := 1) (w' := 4) p2107 (by decide) (by decide) (by decide)) p2108

theorem c3382 : goal 26 67104750 7 10 4 2 4 [131136, 34, 132, 516, 66, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 9 4 2 4 [131136, 34, 132, 516, 66, 65544, 57344, 3584, 448, 56] 794880 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2106 (by decide) (by decide) (by decide)) c3381

theorem c3383 : goal 26 67104750 7 11 4 2 4 [34, 132, 516, 66, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 10 4 2 4 [34, 132, 516, 66, 65544, 57344, 3584, 448, 56] 131136 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) c3380 (by decide) (by decide) (by decide)) c3382

theorem c3384 : goal 26 67104750 7 12 4 3 4 [132, 516, 66, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 11 4 3 4 [132, 516, 66, 65544, 57344, 3584, 448, 56] 34 (by decide +kernel) c3377 (expand (k' := 4) (z' := 3) (w' := 4) c3383 (by decide) (by decide) (by decide))

theorem c3385 : goal 26 67104750 7 13 4 4 4 [516, 66, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 12 4 4 4 [516, 66, 65544, 57344, 3584, 448, 56] 132 (by decide +kernel) c3373 (expand (k' := 4) (z' := 4) (w' := 4) c3384 (by decide) (by decide) (by decide))

theorem c3386 : goal 26 67104750 7 14 4 4 4 [66, 65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 13 4 4 4 [66, 65544, 57344, 3584, 448, 56] 516 (by decide +kernel) c3372 c3385

theorem c3387 : goal 26 67104750 7 15 4 4 4 [65544, 57344, 3584, 448, 56] :=
  @splitRule 26 67104750 7 14 4 4 4 [65544, 57344, 3584, 448, 56] 66 (by decide +kernel) c3371 c3386

theorem c3388 : goal 26 67104751 8 15 4 4 4 [65544, 57344, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67104751 7 15 4 4 4 [65544, 57344, 4097, 3584, 448, 56, 7] 0 rfl c3387

theorem c3389 : goal 26 66645511 5 10 2 2 4 [524289, 57344, 3584, 7] :=
  @splitRule 26 66645511 5 9 2 2 4 [524289, 57344, 3584, 7] 1049088 (by decide +kernel) p2110 (expand (k' := 2) (z' := 2) (w' := 4) p2111 (by decide) (by decide) (by decide))

theorem c3390 : goal 26 66645511 5 11 2 2 4 [57344, 3584, 7] :=
  @splitRule 26 66645511 5 10 2 2 4 [57344, 3584, 7] 524289 (by decide +kernel) p2109 c3389

theorem c3391 : goal 26 67104519 5 10 2 2 4 [1572865, 459008, 57344, 3584, 7] :=
  @splitRule 26 67104519 5 9 2 2 4 [1572865, 459008, 57344, 3584, 7] 524546 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 4) p2113 (by decide) (by decide) (by decide)) p2114

theorem c3392 : goal 26 67104519 5 11 3 3 4 [459008, 57344, 3584, 7] :=
  @splitRule 26 67104519 5 10 3 3 4 [459008, 57344, 3584, 7] 1572865 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p2112 (by decide) (by decide) (by decide)) c3391

theorem c3393 : goal 26 67104519 5 12 4 4 4 [57344, 3584, 7] :=
  @splitRule 26 67104519 5 11 4 4 4 [57344, 3584, 7] 459008 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c3390 (by decide) (by decide) (by decide)) c3392

theorem c3394 : goal 26 67108615 6 12 4 4 4 [4112, 57344, 4097, 3584, 7] :=
  @pinRule 26 67108615 5 12 4 4 4 [4112, 57344, 4097, 3584, 7] 12 rfl c3393

theorem c3395 : goal 26 67108623 7 12 4 4 4 [4112, 65544, 57344, 4097, 3584, 56, 7] :=
  @pinRule 26 67108623 6 12 4 4 4 [4112, 65544, 57344, 4097, 3584, 56, 7] 3 rfl c3394

theorem c3396 : goal 26 67108615 5 9 4 3 4 [9216, 514, 57344, 4097, 3584, 7] :=
  @splitRule 26 67108615 5 8 4 3 4 [9216, 514, 57344, 4097, 3584, 7] 258 (by decide +kernel) p2117 (expand (k' := 4) (z' := 3) (w' := 4) p2118 (by decide) (by decide) (by decide))

theorem c3397 : goal 26 67108615 5 10 4 3 4 [514, 57344, 4097, 3584, 7] :=
  @splitRule 26 67108615 5 9 4 3 4 [514, 57344, 4097, 3584, 7] 9216 (by decide +kernel) p2116 c3396

theorem c3398 : goal 26 67108615 5 11 4 3 4 [57344, 4097, 3584, 7] :=
  @splitRule 26 67108615 5 10 4 3 4 [57344, 4097, 3584, 7] 514 (by decide +kernel) p2115 c3397

theorem c3399 : goal 26 67108623 6 12 4 3 4 [65544, 57344, 4097, 3584, 7] :=
  @pairRule 26 67108623 5 11 4 3 4 [65544, 57344, 4097, 3584, 7] 3 16 (by decide) rfl c3398

theorem c3400 : goal 26 67108639 7 12 4 3 4 [16, 4112, 65544, 57344, 4097, 3584, 56, 7] :=
  @pinRule 26 67108639 6 12 4 3 4 [16, 4112, 65544, 57344, 4097, 3584, 56, 7] 4 rfl c3399

theorem c3401 : goal 26 67108639 7 13 4 4 4 [4112, 65544, 57344, 4097, 3584, 56, 7] :=
  @splitRule 26 67108639 7 12 4 4 4 [4112, 65544, 57344, 4097, 3584, 56, 7] 16 (by decide +kernel) c3395 (expand (k' := 4) (z' := 4) (w' := 4) c3400 (by decide) (by decide) (by decide))

theorem c3402 : goal 26 67108767 8 14 4 4 4 [4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67108767 7 13 4 4 4 [4112, 65544, 57344, 4097, 3584, 448, 56, 7] 7 8 (by decide) rfl c3401

theorem c3403 : goal 26 66711581 6 9 1 1 4 [532480, 4112, 65544, 57344, 4097, 56, 7] :=
  @splitRule 26 66711581 6 8 1 1 4 [532480, 4112, 65544, 57344, 4097, 56, 7] 1048580 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 4) p2120 (by decide) (by decide) (by decide)) p2121

theorem c3404 : goal 26 66711581 6 10 1 1 4 [4112, 65544, 57344, 4097, 56, 7] :=
  @splitRule 26 66711581 6 9 1 1 4 [4112, 65544, 57344, 4097, 56, 7] 532480 (by decide +kernel) p2119 c3403

theorem c3405 : goal 26 67107101 6 10 3 2 4 [395520, 4112, 65544, 57344, 4097, 56, 7] :=
  @splitRule 26 67107101 6 9 3 2 4 [395520, 4112, 65544, 57344, 4097, 56, 7] 260 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2122 (by decide) (by decide) (by decide)) p2123

theorem c3406 : goal 26 67107101 6 11 4 3 4 [4112, 65544, 57344, 4097, 56, 7] :=
  @splitRule 26 67107101 6 10 4 3 4 [4112, 65544, 57344, 4097, 56, 7] 395520 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3404 (by decide) (by decide) (by decide)) c3405

theorem c3407 : goal 26 67107165 7 11 4 3 4 [96, 4112, 65544, 57344, 4097, 448, 56, 7] :=
  @pinRule 26 67107165 6 11 4 3 4 [96, 4112, 65544, 57344, 4097, 448, 56, 7] 6 rfl c3406

theorem c3408 : goal 26 67107199 7 11 4 3 4 [34, 96, 4112, 65544, 57344, 4097, 448, 56, 7] :=
  @splitRule 26 67107199 7 10 4 3 4 [34, 96, 4112, 65544, 57344, 4097, 448, 56, 7] 8196 (by decide +kernel) p2124 p2125

theorem c3409 : goal 26 67107199 7 12 4 3 4 [96, 4112, 65544, 57344, 4097, 448, 56, 7] :=
  @splitRule 26 67107199 7 11 4 3 4 [96, 4112, 65544, 57344, 4097, 448, 56, 7] 34 (by decide +kernel) c3407 c3408

theorem c3410 : goal 26 67108223 8 13 4 3 4 [96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67108223 7 12 4 3 4 [96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 10 11 (by decide) rfl c3409

theorem c3411 : goal 26 67083263 7 10 4 3 4 [384, 640, 96, 4112, 65544, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67083263 7 9 4 3 4 [384, 640, 96, 4112, 65544, 4097, 3584, 448, 56, 7] 426000 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2127 (by decide) (by decide) (by decide)) p2128

theorem c3412 : goal 26 67083263 7 11 4 3 4 [640, 96, 4112, 65544, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67083263 7 10 4 3 4 [640, 96, 4112, 65544, 4097, 3584, 448, 56, 7] 384 (by decide +kernel) p2126 c3411

theorem c3413 : goal 26 67099647 8 12 4 3 4 [640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67099647 7 11 4 3 4 [640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 14 15 (by decide) rfl c3412

theorem c3414 : goal 26 67102599 5 10 4 4 4 [9216, 640, 57344, 3584, 7] :=
  @splitRule 26 67102599 5 9 4 4 4 [9216, 640, 57344, 3584, 7] 1152 (by decide +kernel) p2129 (expand (k' := 4) (z' := 4) (w' := 4) p2130 (by decide) (by decide) (by decide))

theorem c3415 : goal 26 67102663 6 10 4 4 4 [9216, 640, 96, 57344, 3584, 448, 7] :=
  @pinRule 26 67102663 5 10 4 4 4 [9216, 640, 96, 57344, 3584, 448, 7] 6 rfl c3414

theorem c3416 : goal 26 67102671 7 10 4 4 4 [9216, 640, 96, 65544, 57344, 3584, 448, 56, 7] :=
  @pinRule 26 67102671 6 10 4 4 4 [9216, 640, 96, 65544, 57344, 3584, 448, 56, 7] 3 rfl c3415

theorem c3417 : goal 26 67102703 7 11 4 4 4 [9216, 640, 96, 65544, 57344, 3584, 448, 56, 7] :=
  @splitRule 26 67102703 7 10 4 4 4 [9216, 640, 96, 65544, 57344, 3584, 448, 56, 7] 32 (by decide +kernel) c3416 (expand (k' := 4) (z' := 4) (w' := 4) p2131 (by decide) (by decide) (by decide))

theorem c3418 : goal 26 67106799 8 11 4 4 4 [9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67106799 7 11 4 4 4 [9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 12 rfl c3417

theorem c3419 : goal 26 67108863 8 10 4 2 4 [20480, 2064, 9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 9 4 2 4 [20480, 2064, 9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 512 (by decide +kernel) p2133 p2134

theorem c3420 : goal 26 67108863 8 11 4 3 4 [2064, 9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 10 4 3 4 [2064, 9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 20480 (by decide +kernel) p2132 (expand (k' := 4) (z' := 3) (w' := 4) c3419 (by decide) (by decide) (by decide))

theorem c3421 : goal 26 67108863 8 12 4 4 4 [9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 11 4 4 4 [9216, 640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 2064 (by decide +kernel) c3418 (expand (k' := 4) (z' := 4) (w' := 4) c3420 (by decide) (by decide) (by decide))

theorem c3422 : goal 26 67108863 8 13 4 4 4 [640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 4 4 4 [640, 96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 9216 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3413 (by decide) (by decide) (by decide)) c3421

theorem c3423 : goal 26 67108863 8 14 4 4 4 [96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 4 4 4 [96, 4112, 65544, 57344, 4097, 3584, 448, 56, 7] 640 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c3410 (by decide) (by decide) (by decide)) c3422

theorem c3424 : goal 26 67108863 8 15 4 4 4 [4112, 65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 4 4 4 [4112, 65544, 57344, 4097, 3584, 448, 56, 7] 96 (by decide +kernel) c3402 c3423

theorem c3425 : goal 26 67108863 8 16 4 4 4 [65544, 57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 4 4 4 [65544, 57344, 4097, 3584, 448, 56, 7] 4112 (by decide +kernel) c3388 c3424

theorem c3426 : goal 26 67108863 8 17 4 4 4 [57344, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 16 4 4 4 [57344, 4097, 3584, 448, 56, 7] 65544 (by decide +kernel) c3360 c3425

theorem c3427 : goal 26 67108863 8 18 5 5 4 [4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 17 5 5 4 [4097, 3584, 448, 56, 7] 57344 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c3321 (by decide) (by decide) (by decide)) c3426

theorem c3428 : goal 26 66990087 5 10 2 2 4 [12288, 4097, 7] :=
  @splitRule 26 66990087 5 9 2 2 4 [12288, 4097, 7] 131074 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2135 (by decide) (by decide) (by decide)) p2136

theorem c3429 : goal 26 67090439 5 9 3 3 4 [393218, 100352, 12288, 4097, 7] :=
  @splitRule 26 67090439 5 8 3 3 4 [393218, 100352, 12288, 4097, 7] 8196 (by decide +kernel) p2138 (expand (k' := 3) (z' := 3) (w' := 4) p2139 (by decide) (by decide) (by decide))

theorem c3430 : goal 26 67090439 5 10 4 4 4 [100352, 12288, 4097, 7] :=
  @splitRule 26 67090439 5 9 4 4 4 [100352, 12288, 4097, 7] 393218 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2137 (by decide) (by decide) (by decide)) c3429

theorem c3431 : goal 26 67090439 5 11 5 5 4 [12288, 4097, 7] :=
  @splitRule 26 67090439 5 10 5 5 4 [12288, 4097, 7] 100352 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c3428 (by decide) (by decide) (by decide)) c3430

theorem c3432 : goal 26 67091463 6 12 5 5 4 [12288, 4097, 3584, 7] :=
  @pairRule 26 67091463 5 11 5 5 4 [12288, 4097, 3584, 7] 10 11 (by decide) rfl c3431

theorem c3433 : goal 26 67090951 6 11 5 5 4 [768, 12288, 4097, 3584, 7] :=
  @pinRule 26 67090951 5 11 5 5 4 [768, 12288, 4097, 3584, 7] 9 rfl c3431

theorem c3434 : goal 26 67092231 6 10 4 3 4 [98306, 1280, 768, 12288, 4097, 3584, 7] :=
  @splitRule 26 67092231 6 9 4 3 4 [98306, 1280, 768, 12288, 4097, 3584, 7] 917508 (by decide +kernel) p2141 p2142

theorem c3435 : goal 26 67092231 6 11 5 4 4 [1280, 768, 12288, 4097, 3584, 7] :=
  @splitRule 26 67092231 6 10 5 4 4 [1280, 768, 12288, 4097, 3584, 7] 98306 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p2140 (by decide) (by decide) (by decide)) c3434

theorem c3436 : goal 26 67092231 6 12 5 5 4 [768, 12288, 4097, 3584, 7] :=
  @splitRule 26 67092231 6 11 5 5 4 [768, 12288, 4097, 3584, 7] 1280 (by decide +kernel) c3433 (expand (k' := 5) (z' := 5) (w' := 4) c3435 (by decide) (by decide) (by decide))

theorem c3437 : goal 26 67092231 6 13 5 5 4 [12288, 4097, 3584, 7] :=
  @splitRule 26 67092231 6 12 5 5 4 [12288, 4097, 3584, 7] 768 (by decide +kernel) c3432 c3436

theorem c3438 : goal 26 67092359 7 14 5 5 4 [12288, 4097, 3584, 448, 7] :=
  @pairRule 26 67092359 6 13 5 5 4 [12288, 4097, 3584, 448, 7] 7 8 (by decide) rfl c3437

theorem c3439 : goal 26 67057927 5 9 3 3 4 [393218, 67840, 12288, 4097, 7] :=
  @splitRule 26 67057927 5 8 3 3 4 [393218, 67840, 12288, 4097, 7] 8196 (by decide +kernel) p2144 (expand (k' := 3) (z' := 3) (w' := 4) p2145 (by decide) (by decide) (by decide))

theorem c3440 : goal 26 67057927 5 10 4 4 4 [67840, 12288, 4097, 7] :=
  @splitRule 26 67057927 5 9 4 4 4 [67840, 12288, 4097, 7] 393218 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2143 (by decide) (by decide) (by decide)) c3439

theorem c3441 : goal 26 67057927 5 11 5 5 4 [12288, 4097, 7] :=
  @splitRule 26 67057927 5 10 5 5 4 [12288, 4097, 7] 67840 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c3428 (by decide) (by decide) (by decide)) c3440

theorem c3442 : goal 26 67057991 6 11 5 5 4 [96, 12288, 4097, 448, 7] :=
  @pinRule 26 67057991 5 11 5 5 4 [96, 12288, 4097, 448, 7] 6 rfl c3441

theorem c3443 : goal 26 67058151 6 10 4 3 4 [67586, 160, 96, 12288, 4097, 448, 7] :=
  @splitRule 26 67058151 6 9 4 3 4 [67586, 160, 96, 12288, 4097, 448, 7] 917508 (by decide +kernel) p2147 p2148

theorem c3444 : goal 26 67058151 6 11 5 4 4 [160, 96, 12288, 4097, 448, 7] :=
  @splitRule 26 67058151 6 10 5 4 4 [160, 96, 12288, 4097, 448, 7] 67586 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p2146 (by decide) (by decide) (by decide)) c3443

theorem c3445 : goal 26 67058151 6 12 5 5 4 [96, 12288, 4097, 448, 7] :=
  @splitRule 26 67058151 6 11 5 5 4 [96, 12288, 4097, 448, 7] 160 (by decide +kernel) c3442 (expand (k' := 5) (z' := 5) (w' := 4) c3444 (by decide) (by decide) (by decide))

theorem c3446 : goal 26 67059175 7 13 5 5 4 [96, 12288, 4097, 3584, 448, 7] :=
  @pairRule 26 67059175 6 12 5 5 4 [96, 12288, 4097, 3584, 448, 7] 10 11 (by decide) rfl c3445

theorem c3447 : goal 26 67078919 5 11 4 3 4 [33280, 3584, 7] :=
  @splitRule 26 67078919 5 10 4 3 4 [33280, 3584, 7] 257 (by decide +kernel) p2149 p2150

theorem c3448 : goal 26 67083015 6 11 4 3 4 [33280, 12288, 4097, 3584, 7] :=
  @pinRule 26 67083015 5 11 4 3 4 [33280, 12288, 4097, 3584, 7] 12 rfl c3447

theorem c3449 : goal 26 67079046 4 10 5 4 4 [33280, 3584] :=
  @splitRule 26 67079046 4 9 5 4 4 [33280, 3584] 134 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p2151 (by decide) (by decide) (by decide)) p2152

theorem c3450 : goal 26 67087238 5 10 5 4 4 [8320, 33280, 12288, 3584] :=
  @pinRule 26 67087238 4 10 5 4 4 [8320, 33280, 12288, 3584] 13 rfl c3449

theorem c3451 : goal 26 67087239 6 10 5 4 4 [8320, 33280, 12288, 4097, 3584, 7] :=
  @pinRule 26 67087239 5 10 5 4 4 [8320, 33280, 12288, 4097, 3584, 7] 0 rfl c3450

theorem c3452 : goal 26 67091335 6 11 5 4 4 [8320, 33280, 12288, 4097, 3584, 7] :=
  @splitRule 26 67091335 6 10 5 4 4 [8320, 33280, 12288, 4097, 3584, 7] 4096 (by decide +kernel) c3451 (expand (k' := 5) (z' := 4) (w' := 4) p2153 (by decide) (by decide) (by decide))

theorem c3453 : goal 26 67091335 6 12 5 4 4 [33280, 12288, 4097, 3584, 7] :=
  @splitRule 26 67091335 6 11 5 4 4 [33280, 12288, 4097, 3584, 7] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3448 (by decide) (by decide) (by decide)) c3452

theorem c3454 : goal 26 67091399 7 12 5 4 4 [33280, 96, 12288, 4097, 3584, 448, 7] :=
  @pinRule 26 67091399 6 12 5 4 4 [33280, 96, 12288, 4097, 3584, 448, 7] 6 rfl c3453

theorem c3455 : goal 26 67092325 7 9 3 2 4 [393472, 65540, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092325 7 8 3 2 4 [393472, 65540, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 40960 (by decide +kernel) p2156 (expand (k' := 3) (z' := 2) (w' := 4) p2157 (by decide) (by decide) (by decide))

theorem c3456 : goal 26 67092325 7 10 4 3 4 [65540, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092325 7 9 4 3 4 [65540, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 393472 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2155 (by decide) (by decide) (by decide)) c3455

theorem c3457 : goal 26 67092325 7 11 4 3 4 [1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092325 7 10 4 3 4 [1056, 33280, 96, 12288, 4097, 3584, 448, 7] 65540 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2154 (by decide) (by decide) (by decide)) c3456

theorem c3458 : goal 26 67086310 6 9 5 3 4 [132, 130, 1056, 33280, 96, 3584, 448, 7] :=
  @splitRule 26 67086310 6 8 5 3 4 [132, 130, 1056, 33280, 96, 3584, 448, 7] 1280 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p2159 (by decide) (by decide) (by decide)) p2160

theorem c3459 : goal 26 67086310 6 10 5 3 4 [130, 1056, 33280, 96, 3584, 448, 7] :=
  @splitRule 26 67086310 6 9 5 3 4 [130, 1056, 33280, 96, 3584, 448, 7] 132 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p2158 (by decide) (by decide) (by decide)) c3458

theorem c3460 : goal 26 67090406 7 10 5 3 4 [130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @pinRule 26 67090406 6 10 5 3 4 [130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 12 rfl c3459

theorem c3461 : goal 26 67080163 6 9 3 2 4 [2049, 130, 1056, 33280, 96, 3584, 448, 7] :=
  @splitRule 26 67080163 6 8 3 2 4 [2049, 130, 1056, 33280, 96, 3584, 448, 7] 1088 (by decide +kernel) p2161 p2162

theorem c3462 : goal 26 67084259 7 9 3 2 4 [2049, 130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @pinRule 26 67084259 6 9 3 2 4 [2049, 130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 12 rfl c3461

theorem c3463 : goal 26 67092455 7 9 4 3 4 [8196, 2049, 130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 8 4 3 4 [8196, 2049, 130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 6 (by decide +kernel) p2163 (expand (k' := 4) (z' := 3) (w' := 4) p2164 (by decide) (by decide) (by decide))

theorem c3464 : goal 26 67092455 7 10 4 3 4 [2049, 130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 9 4 3 4 [2049, 130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 8196 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c3462 (by decide) (by decide) (by decide)) c3463

theorem c3465 : goal 26 67092455 7 11 5 3 4 [130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 10 5 3 4 [130, 1056, 33280, 96, 12288, 4097, 3584, 448, 7] 2049 (by decide +kernel) c3460 (expand (k' := 5) (z' := 3) (w' := 4) c3464 (by decide) (by decide) (by decide))

theorem c3466 : goal 26 67092455 7 12 5 3 4 [1056, 33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 11 5 3 4 [1056, 33280, 96, 12288, 4097, 3584, 448, 7] 130 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c3457 (by decide) (by decide) (by decide)) c3465

theorem c3467 : goal 26 67092455 7 13 5 4 4 [33280, 96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 12 5 4 4 [33280, 96, 12288, 4097, 3584, 448, 7] 1056 (by decide +kernel) c3454 (expand (k' := 5) (z' := 4) (w' := 4) c3466 (by decide) (by decide) (by decide))

theorem c3468 : goal 26 67092455 7 14 5 5 4 [96, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 13 5 5 4 [96, 12288, 4097, 3584, 448, 7] 33280 (by decide +kernel) c3446 (expand (k' := 5) (z' := 5) (w' := 4) c3467 (by decide) (by decide) (by decide))

theorem c3469 : goal 26 67092455 7 15 5 5 4 [12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67092455 7 14 5 5 4 [12288, 4097, 3584, 448, 7] 96 (by decide +kernel) c3438 c3468

theorem c3470 : goal 26 67092471 8 16 5 5 4 [12288, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67092471 7 15 5 5 4 [12288, 4097, 3584, 448, 56, 7] 4 5 (by decide) rfl c3469

theorem c3471 : goal 26 67074093 6 9 3 2 4 [262148, 198656, 16392, 12288, 4097, 56, 7] :=
  @splitRule 26 67074093 6 8 3 2 4 [262148, 198656, 16392, 12288, 4097, 56, 7] 1581056 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2167 (by decide) (by decide) (by decide)) p2168

theorem c3472 : goal 26 67074093 6 10 3 2 4 [198656, 16392, 12288, 4097, 56, 7] :=
  @splitRule 26 67074093 6 9 3 2 4 [198656, 16392, 12288, 4097, 56, 7] 262148 (by decide +kernel) p2166 c3471

theorem c3473 : goal 26 67074093 6 11 4 3 4 [16392, 12288, 4097, 56, 7] :=
  @splitRule 26 67074093 6 10 4 3 4 [16392, 12288, 4097, 56, 7] 198656 (by decide +kernel) p2165 c3472

theorem c3474 : goal 26 67075117 7 12 4 3 4 [16392, 12288, 4097, 3584, 56, 7] :=
  @pairRule 26 67075117 6 11 4 3 4 [16392, 12288, 4097, 3584, 56, 7] 10 11 (by decide) rfl c3473

theorem c3475 : goal 26 67074821 6 9 3 2 4 [262148, 212992, 768, 12288, 4097, 3584, 7] :=
  @splitRule 26 67074821 6 8 3 2 4 [262148, 212992, 768, 12288, 4097, 3584, 7] 1581056 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2171 (by decide) (by decide) (by decide)) p2172

theorem c3476 : goal 26 67074821 6 10 3 2 4 [212992, 768, 12288, 4097, 3584, 7] :=
  @splitRule 26 67074821 6 9 3 2 4 [212992, 768, 12288, 4097, 3584, 7] 262148 (by decide +kernel) p2170 c3475

theorem c3477 : goal 26 67074821 6 11 4 3 4 [768, 12288, 4097, 3584, 7] :=
  @splitRule 26 67074821 6 10 4 3 4 [768, 12288, 4097, 3584, 7] 212992 (by decide +kernel) p2169 c3476

theorem c3478 : goal 26 67074829 7 11 4 3 4 [768, 16392, 12288, 4097, 3584, 56, 7] :=
  @pinRule 26 67074829 6 11 4 3 4 [768, 16392, 12288, 4097, 3584, 56, 7] 3 rfl c3477

theorem c3479 : goal 26 67075885 7 9 3 2 4 [409600, 65540, 1056, 768, 16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67075885 7 8 3 2 4 [409600, 65540, 1056, 768, 16392, 12288, 4097, 3584, 56, 7] 8448 (by decide +kernel) p2175 (expand (k' := 3) (z' := 2) (w' := 4) p2176 (by decide) (by decide) (by decide))

theorem c3480 : goal 26 67075885 7 10 4 3 4 [65540, 1056, 768, 16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67075885 7 9 4 3 4 [65540, 1056, 768, 16392, 12288, 4097, 3584, 56, 7] 409600 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2174 (by decide) (by decide) (by decide)) c3479

theorem c3481 : goal 26 67075885 7 11 4 3 4 [1056, 768, 16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67075885 7 10 4 3 4 [1056, 768, 16392, 12288, 4097, 3584, 56, 7] 65540 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2173 (by decide) (by decide) (by decide)) c3480

theorem c3482 : goal 26 67075885 7 12 4 3 4 [768, 16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67075885 7 11 4 3 4 [768, 16392, 12288, 4097, 3584, 56, 7] 1056 (by decide +kernel) c3478 c3481

theorem c3483 : goal 26 67075885 7 13 4 3 4 [16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67075885 7 12 4 3 4 [16392, 12288, 4097, 3584, 56, 7] 768 (by decide +kernel) c3474 c3482

theorem c3484 : goal 26 67076013 8 14 4 3 4 [16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67076013 7 13 4 3 4 [16392, 12288, 4097, 3584, 448, 56, 7] 7 8 (by decide) rfl c3483

theorem c3485 : goal 26 67041605 6 9 3 2 4 [262148, 149504, 32832, 12288, 4097, 448, 7] :=
  @splitRule 26 67041605 6 8 3 2 4 [262148, 149504, 32832, 12288, 4097, 448, 7] 1581056 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2179 (by decide) (by decide) (by decide)) p2180

theorem c3486 : goal 26 67041605 6 10 3 2 4 [149504, 32832, 12288, 4097, 448, 7] :=
  @splitRule 26 67041605 6 9 3 2 4 [149504, 32832, 12288, 4097, 448, 7] 262148 (by decide +kernel) p2178 c3485

theorem c3487 : goal 26 67041605 6 11 4 3 4 [32832, 12288, 4097, 448, 7] :=
  @splitRule 26 67041605 6 10 4 3 4 [32832, 12288, 4097, 448, 7] 149504 (by decide +kernel) p2177 c3486

theorem c3488 : goal 26 67041613 7 11 4 3 4 [32832, 16392, 12288, 4097, 448, 56, 7] :=
  @pinRule 26 67041613 6 11 4 3 4 [32832, 16392, 12288, 4097, 448, 56, 7] 3 rfl c3487

theorem c3489 : goal 26 67041773 7 9 3 2 4 [409600, 2052, 160, 32832, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67041773 7 8 3 2 4 [409600, 2052, 160, 32832, 16392, 12288, 4097, 448, 56, 7] 34816 (by decide +kernel) p2183 (expand (k' := 3) (z' := 2) (w' := 4) p2184 (by decide) (by decide) (by decide))

theorem c3490 : goal 26 67041773 7 10 4 3 4 [2052, 160, 32832, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67041773 7 9 4 3 4 [2052, 160, 32832, 16392, 12288, 4097, 448, 56, 7] 409600 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p2182 (by decide) (by decide) (by decide)) c3489

theorem c3491 : goal 26 67041773 7 11 4 3 4 [160, 32832, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67041773 7 10 4 3 4 [160, 32832, 16392, 12288, 4097, 448, 56, 7] 2052 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2181 (by decide) (by decide) (by decide)) c3490

theorem c3492 : goal 26 67041773 7 12 4 3 4 [32832, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67041773 7 11 4 3 4 [32832, 16392, 12288, 4097, 448, 56, 7] 160 (by decide +kernel) c3488 c3491

theorem c3493 : goal 26 67042797 8 13 4 3 4 [32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67042797 7 12 4 3 4 [32832, 16392, 12288, 4097, 3584, 448, 56, 7] 10 11 (by decide) rfl c3492

theorem c3494 : goal 26 66939816 5 10 4 4 4 [66048, 16392, 3584, 56] :=
  @splitRule 26 66939816 5 9 4 4 4 [66048, 16392, 3584, 56] 8576 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2185 (by decide) (by decide) (by decide)) p2186

theorem c3495 : goal 26 66939880 6 10 4 4 4 [66048, 32832, 16392, 3584, 448, 56] :=
  @pinRule 26 66939880 5 10 4 4 4 [66048, 32832, 16392, 3584, 448, 56] 6 rfl c3494

theorem c3496 : goal 26 66963304 6 9 2 2 4 [33792, 66048, 32832, 16392, 3584, 448, 56] :=
  @splitRule 26 66963304 6 8 2 2 4 [33792, 66048, 32832, 16392, 3584, 448, 56] 262400 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p2187 (by decide) (by decide) (by decide)) p2188

theorem c3497 : goal 26 66973672 6 9 3 2 4 [10368, 33792, 66048, 32832, 16392, 3584, 448, 56] :=
  @splitRule 26 66973672 6 8 3 2 4 [10368, 33792, 66048, 32832, 16392, 3584, 448, 56] 9216 (by decide +kernel) p2189 (expand (k' := 3) (z' := 2) (w' := 4) p2190 (by decide) (by decide) (by decide))

theorem c3498 : goal 26 66973672 6 10 4 3 4 [33792, 66048, 32832, 16392, 3584, 448, 56] :=
  @splitRule 26 66973672 6 9 4 3 4 [33792, 66048, 32832, 16392, 3584, 448, 56] 10368 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3496 (by decide) (by decide) (by decide)) c3497

theorem c3499 : goal 26 66973672 6 11 4 4 4 [66048, 32832, 16392, 3584, 448, 56] :=
  @splitRule 26 66973672 6 10 4 4 4 [66048, 32832, 16392, 3584, 448, 56] 33792 (by decide +kernel) c3495 (expand (k' := 4) (z' := 4) (w' := 4) c3498 (by decide) (by decide) (by decide))

theorem c3500 : goal 26 66977768 7 12 4 4 4 [66048, 32832, 16392, 12288, 3584, 448, 56] :=
  @pairRule 26 66977768 6 11 4 4 4 [66048, 32832, 16392, 12288, 3584, 448, 56] 12 13 (by decide) rfl c3499

theorem c3501 : goal 26 66977769 8 12 4 4 4 [66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 66977769 7 12 4 4 4 [66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 0 rfl c3500

theorem c3502 : goal 26 67104616 6 10 4 3 4 [24608, 66048, 32832, 16392, 3584, 448, 56] :=
  @splitRule 26 67104616 6 9 4 3 4 [24608, 66048, 32832, 16392, 3584, 448, 56] 73728 (by decide +kernel) p2192 (expand (k' := 4) (z' := 3) (w' := 4) p2193 (by decide) (by decide) (by decide))

theorem c3503 : goal 26 67104616 6 11 5 4 4 [66048, 32832, 16392, 3584, 448, 56] :=
  @splitRule 26 67104616 6 10 5 4 4 [66048, 32832, 16392, 3584, 448, 56] 24608 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p2191 (by decide) (by decide) (by decide)) c3502

theorem c3504 : goal 26 67108712 7 11 5 4 4 [66048, 32832, 16392, 12288, 4097, 3584, 448, 56] :=
  @pinRule 26 67108712 6 11 5 4 4 [66048, 32832, 16392, 12288, 4097, 3584, 448, 56] 12 rfl c3503

theorem c3505 : goal 26 67108716 8 11 5 4 4 [131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67108716 7 11 5 4 4 [131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 2 rfl c3504

theorem c3506 : goal 26 67096301 7 10 3 2 4 [129, 131076, 66048, 32832, 16392, 3584, 448, 56, 7] :=
  @splitRule 26 67096301 7 9 3 2 4 [129, 131076, 66048, 32832, 16392, 3584, 448, 56, 7] 32800 (by decide +kernel) p2194 p2195

theorem c3507 : goal 26 67100397 8 10 3 2 4 [129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67100397 7 10 3 2 4 [129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 12 rfl c3506

theorem c3508 : goal 26 66715625 7 9 3 2 4 [8448, 129, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56] :=
  @splitRule 26 66715625 7 8 3 2 4 [8448, 129, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56] 4224 (by decide +kernel) p2196 (expand (k' := 3) (z' := 2) (w' := 4) p2197 (by decide) (by decide) (by decide))

theorem c3509 : goal 26 66715629 8 9 3 2 4 [8448, 129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 66715629 7 9 3 2 4 [8448, 129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 2 rfl c3508

theorem c3510 : goal 26 67108845 8 9 4 2 4 [393216, 8448, 129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 8 4 2 4 [393216, 8448, 129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 17444 (by decide +kernel) p2198 p2199

theorem c3511 : goal 26 67108845 8 10 4 2 4 [8448, 129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 9 4 2 4 [8448, 129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 393216 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) c3509 (by decide) (by decide) (by decide)) c3510

theorem c3512 : goal 26 67108845 8 11 4 2 4 [129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 10 4 2 4 [129, 131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 8448 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) c3507 (by decide) (by decide) (by decide)) c3511

theorem c3513 : goal 26 67108845 8 12 5 4 4 [131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 11 5 4 4 [131076, 66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 129 (by decide +kernel) c3505 (expand (k' := 5) (z' := 4) (w' := 4) c3512 (by decide) (by decide) (by decide))

theorem c3514 : goal 26 67108845 8 13 5 4 4 [66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 12 5 4 4 [66048, 32832, 16392, 12288, 4097, 3584, 448, 56, 7] 131076 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3501 (by decide) (by decide) (by decide)) c3513

theorem c3515 : goal 26 67108845 8 14 5 4 4 [32832, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 13 5 4 4 [32832, 16392, 12288, 4097, 3584, 448, 56, 7] 66048 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3493 (by decide) (by decide) (by decide)) c3514

theorem c3516 : goal 26 67108845 8 15 5 4 4 [16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108845 8 14 5 4 4 [16392, 12288, 4097, 3584, 448, 56, 7] 32832 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3484 (by decide) (by decide) (by decide)) c3515

theorem c3517 : goal 26 67094558 5 10 4 3 4 [18, 16392, 56, 7] :=
  @splitRule 26 67094558 5 9 4 3 4 [18, 16392, 56, 7] 2052 (by decide +kernel) p2200 (expand (k' := 4) (z' := 3) (w' := 4) p2201 (by decide) (by decide) (by decide))

theorem c3518 : goal 26 67095582 6 11 4 3 4 [18, 16392, 3584, 56, 7] :=
  @pairRule 26 67095582 5 10 4 3 4 [18, 16392, 3584, 56, 7] 10 11 (by decide) rfl c3517

theorem c3519 : goal 26 67103256 5 10 4 4 4 [8704, 16392, 3584, 56] :=
  @splitRule 26 67103256 5 9 4 4 4 [8704, 16392, 3584, 56] 229376 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2202 (by decide) (by decide) (by decide)) p2203

theorem c3520 : goal 26 67103258 6 10 4 4 4 [8704, 18, 16392, 3584, 56, 7] :=
  @pinRule 26 67103258 5 10 4 4 4 [8704, 18, 16392, 3584, 56, 7] 1 rfl c3519

theorem c3521 : goal 26 67104286 6 11 5 4 4 [8704, 18, 16392, 3584, 56, 7] :=
  @splitRule 26 67104286 6 10 5 4 4 [8704, 18, 16392, 3584, 56, 7] 1028 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3520 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 4) (w' := 4) p2204 (by decide) (by decide) (by decide))

theorem c3522 : goal 26 67104286 6 12 5 4 4 [18, 16392, 3584, 56, 7] :=
  @splitRule 26 67104286 6 11 5 4 4 [18, 16392, 3584, 56, 7] 8704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3518 (by decide) (by decide) (by decide)) c3521

theorem c3523 : goal 26 67108382 7 12 5 4 4 [18, 16392, 12288, 4097, 3584, 56, 7] :=
  @pinRule 26 67108382 6 12 5 4 4 [18, 16392, 12288, 4097, 3584, 56, 7] 12 rfl c3522

theorem c3524 : goal 26 67108613 5 10 5 4 4 [257, 12288, 4097, 3584, 7] :=
  @splitRule 26 67108613 5 9 5 4 4 [257, 12288, 4097, 3584, 7] 8192 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p2205 (by decide) (by decide) (by decide)) p2206

theorem c3525 : goal 26 67108621 6 11 5 4 4 [257, 16392, 12288, 4097, 3584, 7] :=
  @pairRule 26 67108621 5 10 5 4 4 [257, 16392, 12288, 4097, 3584, 7] 3 14 (by decide) rfl c3524

theorem c3526 : goal 26 67108637 7 11 5 4 4 [257, 18, 16392, 12288, 4097, 3584, 56, 7] :=
  @pinRule 26 67108637 6 11 5 4 4 [257, 18, 16392, 12288, 4097, 3584, 56, 7] 4 rfl c3525

theorem c3527 : goal 26 67108637 6 10 5 3 4 [528, 257, 16392, 12288, 4097, 3584, 56] :=
  @splitRule 26 67108637 6 9 5 3 4 [528, 257, 16392, 12288, 4097, 3584, 56] 20 (by decide +kernel) p2208 (expand (k' := 5) (z' := 3) (w' := 4) p2209 (by decide) (by decide) (by decide))

theorem c3528 : goal 26 67108637 6 11 5 3 4 [257, 16392, 12288, 4097, 3584, 56] :=
  @splitRule 26 67108637 6 10 5 3 4 [257, 16392, 12288, 4097, 3584, 56] 528 (by decide +kernel) p2207 c3527

theorem c3529 : goal 26 67108639 7 11 5 3 4 [2, 257, 18, 16392, 12288, 4097, 3584, 56, 7] :=
  @pinRule 26 67108639 6 11 5 3 4 [2, 257, 18, 16392, 12288, 4097, 3584, 56, 7] 1 rfl c3528

theorem c3530 : goal 26 67108639 7 12 5 4 4 [257, 18, 16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67108639 7 11 5 4 4 [257, 18, 16392, 12288, 4097, 3584, 56, 7] 2 (by decide +kernel) c3526 (expand (k' := 5) (z' := 4) (w' := 4) c3529 (by decide) (by decide) (by decide))

theorem c3531 : goal 26 67108639 7 13 5 4 4 [18, 16392, 12288, 4097, 3584, 56, 7] :=
  @splitRule 26 67108639 7 12 5 4 4 [18, 16392, 12288, 4097, 3584, 56, 7] 257 (by decide +kernel) c3523 c3530

theorem c3532 : goal 26 67108767 8 14 5 4 4 [18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67108767 7 13 5 4 4 [18, 16392, 12288, 4097, 3584, 448, 56, 7] 7 8 (by decide) rfl c3531

theorem c3533 : goal 26 67057939 5 10 4 3 4 [18, 12288, 4097, 7] :=
  @splitRule 26 67057939 5 9 4 3 4 [18, 12288, 4097, 7] 272 (by decide +kernel) p2210 (expand (k' := 4) (z' := 3) (w' := 4) p2211 (by decide) (by decide) (by decide))

theorem c3534 : goal 26 67058963 6 11 4 3 4 [18, 12288, 4097, 3584, 7] :=
  @pairRule 26 67058963 5 10 4 3 4 [18, 12288, 4097, 3584, 7] 10 11 (by decide) rfl c3533

theorem c3535 : goal 26 67058561 5 10 4 4 4 [640, 12288, 4097, 3584] :=
  @splitRule 26 67058561 5 9 4 4 4 [640, 12288, 4097, 3584] 196864 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2212 (by decide) (by decide) (by decide)) p2213

theorem c3536 : goal 26 67058563 6 10 4 4 4 [640, 18, 12288, 4097, 3584, 7] :=
  @pinRule 26 67058563 5 10 4 4 4 [640, 18, 12288, 4097, 3584, 7] 1 rfl c3535

theorem c3537 : goal 26 67059603 6 11 5 4 4 [640, 18, 12288, 4097, 3584, 7] :=
  @splitRule 26 67059603 6 10 5 4 4 [640, 18, 12288, 4097, 3584, 7] 1040 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3536 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 4) (w' := 4) p2214 (by decide) (by decide) (by decide))

theorem c3538 : goal 26 67059603 6 12 5 4 4 [18, 12288, 4097, 3584, 7] :=
  @splitRule 26 67059603 6 11 5 4 4 [18, 12288, 4097, 3584, 7] 640 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c3534 (by decide) (by decide) (by decide)) c3537

theorem c3539 : goal 26 67059667 7 12 5 4 4 [96, 18, 12288, 4097, 3584, 448, 7] :=
  @pinRule 26 67059667 6 12 5 4 4 [96, 18, 12288, 4097, 3584, 448, 7] 6 rfl c3538

theorem c3540 : goal 26 66588534 6 10 1 1 4 [36, 96, 18, 3584, 448, 7] :=
  @splitRule 26 66588534 6 9 1 1 4 [36, 96, 18, 3584, 448, 7] 524800 (by decide +kernel) p2215 p2216

theorem c3541 : goal 26 67055478 6 10 3 2 4 [466944, 36, 96, 18, 3584, 448, 7] :=
  @splitRule 26 67055478 6 9 3 2 4 [466944, 36, 96, 18, 3584, 448, 7] 8208 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p2217 (by decide) (by decide) (by decide)) p2218

theorem c3542 : goal 26 67055478 6 11 4 3 4 [36, 96, 18, 3584, 448, 7] :=
  @splitRule 26 67055478 6 10 4 3 4 [36, 96, 18, 3584, 448, 7] 466944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c3540 (by decide) (by decide) (by decide)) c3541

theorem c3543 : goal 26 67059574 7 11 4 3 4 [36, 96, 18, 12288, 4097, 3584, 448, 7] :=
  @pinRule 26 67059574 6 11 4 3 4 [36, 96, 18, 12288, 4097, 3584, 448, 7] 12 rfl c3542

theorem c3544 : goal 26 67059703 7 11 4 3 4 [129, 36, 96, 18, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67059703 7 10 4 3 4 [129, 36, 96, 18, 12288, 4097, 3584, 448, 7] 768 (by decide +kernel) p2219 p2220

theorem c3545 : goal 26 67059703 7 12 4 3 4 [36, 96, 18, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67059703 7 11 4 3 4 [36, 96, 18, 12288, 4097, 3584, 448, 7] 129 (by decide +kernel) c3543 c3544

theorem c3546 : goal 26 67059703 7 13 5 4 4 [96, 18, 12288, 4097, 3584, 448, 7] :=
  @splitRule 26 67059703 7 12 5 4 4 [96, 18, 12288, 4097, 3584, 448, 7] 36 (by decide +kernel) c3539 (expand (k' := 5) (z' := 4) (w' := 4) c3545 (by decide) (by decide) (by decide))

theorem c3547 : goal 26 67059711 8 13 5 4 4 [96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67059711 7 13 5 4 4 [96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 3 rfl c3546

theorem c3548 : goal 26 67029499 6 9 3 2 4 [2049, 49152, 96, 18, 16392, 448, 56, 7] :=
  @splitRule 26 67029499 6 8 3 2 4 [2049, 49152, 96, 18, 16392, 448, 56, 7] 34816 (by decide +kernel) p2222 p2223

theorem c3549 : goal 26 67033595 7 9 3 2 4 [2049, 49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] :=
  @pinRule 26 67033595 6 9 3 2 4 [2049, 49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] 12 rfl c3548

theorem c3550 : goal 26 67107323 7 9 5 3 4 [73728, 2049, 49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67107323 7 8 5 3 4 [73728, 2049, 49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] 4128 (by decide +kernel) p2224 (expand (k' := 5) (z' := 3) (w' := 4) p2225 (by decide) (by decide) (by decide))

theorem c3551 : goal 26 67107323 7 10 5 3 4 [2049, 49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67107323 7 9 5 3 4 [2049, 49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] 73728 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c3549 (by decide) (by decide) (by decide)) c3550

theorem c3552 : goal 26 67107323 7 11 5 3 4 [49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] :=
  @splitRule 26 67107323 7 10 5 3 4 [49152, 96, 18, 16392, 12288, 4097, 448, 56, 7] 2049 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p2221 (by decide) (by decide) (by decide)) c3551

theorem c3553 : goal 26 67108347 8 12 5 3 4 [49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pairRule 26 67108347 7 11 5 3 4 [49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 10 11 (by decide) rfl c3552

theorem c3554 : goal 26 67080179 5 10 4 3 4 [96, 18, 3584, 448, 56] :=
  @splitRule 26 67080179 5 9 4 3 4 [96, 18, 3584, 448, 56] 33 (by decide +kernel) p2227 (expand (k' := 4) (z' := 3) (w' := 4) p2228 (by decide) (by decide) (by decide))

theorem c3555 : goal 26 67080183 6 10 4 3 4 [4, 516, 96, 18, 3584, 448, 56, 7] :=
  @pinRule 26 67080183 5 10 4 3 4 [4, 516, 96, 18, 3584, 448, 56, 7] 2 rfl c3554

theorem c3556 : goal 26 67080183 6 11 5 3 4 [516, 96, 18, 3584, 448, 56, 7] :=
  @splitRule 26 67080183 6 10 5 3 4 [516, 96, 18, 3584, 448, 56, 7] 4 (by decide +kernel) p2226 (expand (k' := 5) (z' := 3) (w' := 4) c3555 (by decide) (by decide) (by decide))

theorem c3557 : goal 26 67096567 7 11 5 3 4 [516, 49152, 96, 18, 16392, 3584, 448, 56, 7] :=
  @pinRule 26 67096567 6 11 5 3 4 [516, 49152, 96, 18, 16392, 3584, 448, 56, 7] 14 rfl c3556

theorem c3558 : goal 26 67100663 8 11 5 3 4 [516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67100663 7 11 5 3 4 [516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 12 rfl c3557

theorem c3559 : goal 26 67104638 7 9 4 3 4 [98304, 8200, 516, 49152, 96, 18, 16392, 3584, 448, 56, 7] :=
  @splitRule 26 67104638 7 8 4 3 4 [98304, 8200, 516, 49152, 96, 18, 16392, 3584, 448, 56, 7] 260 (by decide +kernel) p2230 (expand (k' := 4) (z' := 3) (w' := 4) p2231 (by decide) (by decide) (by decide))

theorem c3560 : goal 26 67104638 7 10 4 3 4 [8200, 516, 49152, 96, 18, 16392, 3584, 448, 56, 7] :=
  @splitRule 26 67104638 7 9 4 3 4 [8200, 516, 49152, 96, 18, 16392, 3584, 448, 56, 7] 98304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p2229 (by decide) (by decide) (by decide)) c3559

theorem c3561 : goal 26 67108734 8 10 4 3 4 [8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @pinRule 26 67108734 7 10 4 3 4 [8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 12 rfl c3560

theorem c3562 : goal 26 67108863 8 9 4 2 4 [4224, 129, 8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 8 4 2 4 [4224, 129, 8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 1056 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p2233 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 2) (w' := 4) p2234 (by decide) (by decide) (by decide))

theorem c3563 : goal 26 67108863 8 10 4 3 4 [129, 8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 9 4 3 4 [129, 8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 4224 (by decide +kernel) p2232 (expand (k' := 4) (z' := 3) (w' := 4) c3562 (by decide) (by decide) (by decide))

theorem c3564 : goal 26 67108863 8 11 4 3 4 [8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 10 4 3 4 [8200, 516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 129 (by decide +kernel) c3561 c3563

theorem c3565 : goal 26 67108863 8 12 5 3 4 [516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 11 5 3 4 [516, 49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 8200 (by decide +kernel) c3558 (expand (k' := 5) (z' := 3) (w' := 4) c3564 (by decide) (by decide) (by decide))

theorem c3566 : goal 26 67108863 8 13 5 3 4 [49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 5 3 4 [49152, 96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 516 (by decide +kernel) c3553 c3565

theorem c3567 : goal 26 67108863 8 14 5 4 4 [96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 5 4 4 [96, 18, 16392, 12288, 4097, 3584, 448, 56, 7] 49152 (by decide +kernel) c3547 (expand (k' := 5) (z' := 4) (w' := 4) c3566 (by decide) (by decide) (by decide))

theorem c3568 : goal 26 67108863 8 15 5 4 4 [18, 16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 5 4 4 [18, 16392, 12288, 4097, 3584, 448, 56, 7] 96 (by decide +kernel) c3532 c3567

theorem c3569 : goal 26 67108863 8 16 5 4 4 [16392, 12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 5 4 4 [16392, 12288, 4097, 3584, 448, 56, 7] 18 (by decide +kernel) c3516 c3568

theorem c3570 : goal 26 67108863 8 17 5 5 4 [12288, 4097, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 16 5 5 4 [12288, 4097, 3584, 448, 56, 7] 16392 (by decide +kernel) c3470 (expand (k' := 5) (z' := 5) (w' := 4) c3569 (by decide) (by decide) (by decide))

theorem c3571 : goal 26 67047360 5 12 2 2 4 [3584, 448] :=
  @splitRule 26 67047360 5 11 2 2 4 [3584, 448] 196608 (by decide +kernel) p2235 p2236

theorem c3572 : goal 26 66113508 5 10 2 2 4 [1048640, 49188, 3584, 448] :=
  @splitRule 26 66113508 5 9 2 2 4 [1048640, 49188, 3584, 448] 2097664 (by decide +kernel) p2238 (expand (k' := 2) (z' := 2) (w' := 4) p2239 (by decide) (by decide) (by decide))

theorem c3573 : goal 26 66113508 5 11 2 2 4 [49188, 3584, 448] :=
  @splitRule 26 66113508 5 10 2 2 4 [49188, 3584, 448] 1048640 (by decide +kernel) p2237 c3572

theorem c3574 : goal 26 67031008 5 10 3 3 4 [983040, 49188, 3584, 448] :=
  @splitRule 26 67031008 5 9 3 3 4 [983040, 49188, 3584, 448] 3145760 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p2240 (by decide) (by decide) (by decide)) p2241

theorem c3575 : goal 26 67096548 5 9 3 2 4 [96, 65540, 983040, 49188, 3584, 448] :=
  @splitRule 26 67096548 5 8 3 2 4 [96, 65540, 983040, 49188, 3584, 448] 4 (by decide +kernel) p2243 p2244

theorem c3576 : goal 26 67096548 5 10 3 2 4 [65540, 983040, 49188, 3584, 448] :=
  @splitRule 26 67096548 5 9 3 2 4 [65540, 983040, 49188, 3584, 448] 96 (by decide +kernel) p2242 c3575

theorem c3577 : goal 26 67096548 5 11 3 3 4 [983040, 49188, 3584, 448] :=
  @splitRule 26 67096548 5 10 3 3 4 [983040, 49188, 3584, 448] 65540 (by decide +kernel) c3574 (expand (k' := 3) (z' := 3) (w' := 4) c3576 (by decide) (by decide) (by decide))

theorem c3578 : goal 26 67096548 5 12 4 4 4 [49188, 3584, 448] :=
  @splitRule 26 67096548 5 11 4 4 4 [49188, 3584, 448] 983040 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c3573 (by decide) (by decide) (by decide)) c3577

theorem c3579 : goal 26 67096548 5 13 5 5 4 [3584, 448] :=
  @splitRule 26 67096548 5 12 5 5 4 [3584, 448] 49188 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c3571 (by decide) (by decide) (by decide)) c3578

theorem c3580 : goal 26 67096564 6 14 5 5 4 [3584, 448, 56] :=
  @pairRule 26 67096564 5 13 5 5 4 [3584, 448, 56] 4 5 (by decide) rfl c3579

theorem c3581 : goal 26 67094586 4 10 5 4 4 [10, 56] :=
  @splitRule 26 67094586 4 9 5 4 4 [10, 56] 51200 (by decide +kernel) p2245 (expand (k' := 4) (z' := 3) (w' := 4) p2246 (by decide) (by decide) (by decide))

theorem c3582 : goal 26 67095610 5 11 5 4 4 [10, 3584, 56] :=
  @pairRule 26 67095610 4 10 5 4 4 [10, 3584, 56] 10 11 (by decide) rfl c3581

theorem c3583 : goal 26 67096378 5 9 4 3 4 [17440, 272, 768, 10, 3584, 56] :=
  @splitRule 26 67096378 5 8 4 3 4 [17440, 272, 768, 10, 3584, 56] 2050 (by decide +kernel) p2249 (expand (k' := 4) (z' := 3) (w' := 4) p2250 (by decide) (by decide) (by decide))

theorem c3584 : goal 26 67096378 5 10 5 4 4 [272, 768, 10, 3584, 56] :=
  @splitRule 26 67096378 5 9 5 4 4 [272, 768, 10, 3584, 56] 17440 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p2248 (by decide) (by decide) (by decide)) c3583

theorem c3585 : goal 26 67096378 5 11 5 4 4 [768, 10, 3584, 56] :=
  @splitRule 26 67096378 5 10 5 4 4 [768, 10, 3584, 56] 272 (by decide +kernel) p2247 c3584

theorem c3586 : goal 26 67096378 5 12 5 4 4 [10, 3584, 56] :=
  @splitRule 26 67096378 5 11 5 4 4 [10, 3584, 56] 768 (by decide +kernel) c3582 c3585

theorem c3587 : goal 26 67096506 6 13 5 4 4 [10, 3584, 448, 56] :=
  @pairRule 26 67096506 5 12 5 4 4 [10, 3584, 448, 56] 7 8 (by decide) rfl c3586

theorem c3588 : goal 26 67096192 4 10 4 4 4 [640, 3584] :=
  @splitRule 26 67096192 4 9 4 4 4 [640, 3584] 114688 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p2252 (by decide) (by decide) (by decide)) p2253

theorem c3589 : goal 26 67096200 5 10 4 4 4 [640, 10, 3584, 56] :=
  @pinRule 26 67096200 4 10 4 4 4 [640, 10, 3584, 56] 3 rfl c3588

theorem c3590 : goal 26 67096490 5 11 5 4 4 [640, 10, 3584, 56] :=
  @splitRule 26 67096490 5 10 5 4 4 [640, 10, 3584, 56] 290 (by decide +kernel) c3589 p2254

theorem c3591 : goal 26 67096490 5 12 5 4 4 [10, 3584, 56] :=
  @splitRule 26 67096490 5 11 5 4 4 [10, 3584, 56] 640 (by decide +kernel) p2251 c3590

theorem c3592 : goal 26 67096554 6 12 5 4 4 [68, 10, 3584, 448, 56] :=
  @pinRule 26 67096554 5 12 5 4 4 [68, 10, 3584, 448, 56] 6 rfl c3591

theorem c3593 : goal 26 67095540 5 10 5 4 4 [544, 20, 68, 3584, 448] :=
  @splitRule 26 67095540 5 9 5 4 4 [544, 20, 68, 3584, 448] 48 (by decide +kernel) p2256 (expand (k' := 5) (z' := 4) (w' := 4) p2257 (by decide) (by decide) (by decide))

theorem c3594 : goal 26 67095548 6 10 5 4 4 [544, 20, 68, 10, 3584, 448, 56] :=
  @pinRule 26 67095548 5 10 5 4 4 [544, 20, 68, 10, 3584, 448, 56] 3 rfl c3593

theorem c3595 : goal 26 67096574 6 10 4 3 4 [1026, 544, 20, 68, 10, 3584, 448, 56] :=
  @splitRule 26 67096574 6 9 4 3 4 [1026, 544, 20, 68, 10, 3584, 448, 56] 384 (by decide +kernel) p2258 (expand (k' := 4) (z' := 3) (w' := 4) p2259 (by decide) (by decide) (by decide))

theorem c3596 : goal 26 67096574 6 11 5 4 4 [544, 20, 68, 10, 3584, 448, 56] :=
  @splitRule 26 67096574 6 10 5 4 4 [544, 20, 68, 10, 3584, 448, 56] 1026 (by decide +kernel) c3594 (expand (k' := 5) (z' := 4) (w' := 4) c3595 (by decide) (by decide) (by decide))

theorem c3597 : goal 26 67096574 6 12 5 4 4 [20, 68, 10, 3584, 448, 56] :=
  @splitRule 26 67096574 6 11 5 4 4 [20, 68, 10, 3584, 448, 56] 544 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p2255 (by decide) (by decide) (by decide)) c3596

theorem c3598 : goal 26 67096574 6 13 5 4 4 [68, 10, 3584, 448, 56] :=
  @splitRule 26 67096574 6 12 5 4 4 [68, 10, 3584, 448, 56] 20 (by decide +kernel) c3592 c3597

theorem c3599 : goal 26 67096574 6 14 5 4 4 [10, 3584, 448, 56] :=
  @splitRule 26 67096574 6 13 5 4 4 [10, 3584, 448, 56] 68 (by decide +kernel) c3587 c3598

end HHW.Budget.Joint.TightProof
