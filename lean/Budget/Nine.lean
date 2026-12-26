import Budget.NineChunk11

namespace HHW.Budget.Nine.Certificate

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c0 : goal 26 67104775 4 12 5 3 [7] :=
  @splitRule 26 67104775 4 11 5 3 [7] 28672 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p5 (by decide) (by decide)) Certificate.p6

theorem c1 : goal 26 67106823 5 13 5 3 [6144, 7] :=
  @pairRule 26 67106823 4 12 5 3 [6144, 7] 11 12 (by decide) rfl Certificate.c0

theorem c2 : goal 26 67106823 5 14 5 3 [7] :=
  @splitRule 26 67106823 5 13 5 3 [7] 6144 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p4 (by decide) (by decide)) Certificate.c1

theorem c3 : goal 26 67107847 6 15 5 3 [3072, 7] :=
  @pairRule 26 67107847 5 14 5 3 [3072, 7] 10 11 (by decide) rfl Certificate.c2

theorem c4 : goal 26 67107847 6 16 5 3 [7] :=
  @splitRule 26 67107847 6 15 5 3 [7] 3072 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p3 (by decide) (by decide)) Certificate.c3

theorem c5 : goal 26 67108359 7 17 5 3 [1536, 7] :=
  @pairRule 26 67108359 6 16 5 3 [1536, 7] 9 10 (by decide) rfl Certificate.c4

theorem c6 : goal 26 67108359 7 18 5 3 [7] :=
  @splitRule 26 67108359 7 17 5 3 [7] 1536 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p2 (by decide) (by decide)) Certificate.c5

theorem c7 : goal 26 67108359 5 10 4 3 [20482, 2560, 9216, 7168, 513, 7] :=
  @splitRule 26 67108359 5 9 4 3 [20482, 2560, 9216, 7168, 513, 7] 8196 (by decide +kernel) Certificate.p12 Certificate.p13

theorem c8 : goal 26 67108359 5 11 5 3 [2560, 9216, 7168, 513, 7] :=
  @splitRule 26 67108359 5 10 5 3 [2560, 9216, 7168, 513, 7] 20482 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p11 (by decide) (by decide)) Certificate.c7

theorem c9 : goal 26 67108359 5 12 5 3 [9216, 7168, 513, 7] :=
  @splitRule 26 67108359 5 11 5 3 [9216, 7168, 513, 7] 2560 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p10 (by decide) (by decide)) Certificate.c8

theorem c10 : goal 26 67108359 5 13 5 3 [7168, 513, 7] :=
  @splitRule 26 67108359 5 12 5 3 [7168, 513, 7] 9216 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p9 (by decide) (by decide)) Certificate.c9

theorem c11 : goal 26 67108359 5 14 6 3 [513, 7] :=
  @splitRule 26 67108359 5 13 6 3 [513, 7] 7168 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p8 (by decide) (by decide)) Certificate.c10

theorem c12 : goal 26 67108359 5 15 6 3 [7] :=
  @splitRule 26 67108359 5 14 6 3 [7] 513 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.p7 (by decide) (by decide)) Certificate.c11

theorem c13 : goal 26 67108615 6 16 6 3 [768, 7] :=
  @pairRule 26 67108615 5 15 6 3 [768, 7] 8 9 (by decide) rfl Certificate.c12

theorem c14 : goal 26 67108615 6 17 6 3 [7] :=
  @splitRule 26 67108615 6 16 6 3 [7] 768 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.c4 (by decide) (by decide)) Certificate.c13

theorem c15 : goal 26 67108743 7 18 6 3 [384, 7] :=
  @pairRule 26 67108743 6 17 6 3 [384, 7] 7 8 (by decide) rfl Certificate.c14

theorem c16 : goal 26 67108743 7 19 6 3 [7] :=
  @splitRule 26 67108743 7 18 6 3 [7] 384 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.c6 (by decide) (by decide)) Certificate.c15

theorem c17 : goal 26 67108807 8 20 6 3 [192, 7] :=
  @pairRule 26 67108807 7 19 6 3 [192, 7] 6 7 (by decide) rfl Certificate.c16

theorem c18 : goal 26 67108807 8 21 6 3 [7] :=
  @splitRule 26 67108807 8 20 6 3 [7] 192 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.p1 (by decide) (by decide)) Certificate.c17

theorem c19 : goal 26 67043391 5 12 3 3 [56, 7] :=
  @splitRule 26 67043391 5 11 3 3 [56, 7] 196608 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p17 (by decide) (by decide)) Certificate.p18

theorem c20 : goal 26 67076159 6 13 3 3 [98304, 56, 7] :=
  @pairRule 26 67076159 5 12 3 3 [98304, 56, 7] 15 16 (by decide) rfl Certificate.c19

theorem c21 : goal 26 67076159 6 14 3 3 [56, 7] :=
  @splitRule 26 67076159 6 13 3 3 [56, 7] 98304 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p16 (by decide) (by decide)) Certificate.c20

theorem c22 : goal 26 67092543 7 15 3 3 [49152, 56, 7] :=
  @pairRule 26 67092543 6 14 3 3 [49152, 56, 7] 14 15 (by decide) rfl Certificate.c21

theorem c23 : goal 26 67092543 7 16 3 3 [56, 7] :=
  @splitRule 26 67092543 7 15 3 3 [56, 7] 49152 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p15 (by decide) (by decide)) Certificate.c22

theorem c24 : goal 26 67092543 5 11 3 3 [131073, 114688, 56, 7] :=
  @splitRule 26 67092543 5 10 3 3 [131073, 114688, 56, 7] 262152 (by decide +kernel) Certificate.p21 Certificate.p22

theorem c25 : goal 26 67092543 5 12 3 3 [114688, 56, 7] :=
  @splitRule 26 67092543 5 11 3 3 [114688, 56, 7] 131073 (by decide +kernel) Certificate.p20 Certificate.c24

theorem c26 : goal 26 67092543 5 13 4 3 [56, 7] :=
  @splitRule 26 67092543 5 12 4 3 [56, 7] 114688 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p19 (by decide) (by decide)) Certificate.c25

theorem c27 : goal 26 67100735 6 14 4 3 [24576, 56, 7] :=
  @pairRule 26 67100735 5 13 4 3 [24576, 56, 7] 13 14 (by decide) rfl Certificate.c26

theorem c28 : goal 26 67100735 6 15 4 3 [56, 7] :=
  @splitRule 26 67100735 6 14 4 3 [56, 7] 24576 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c21 (by decide) (by decide)) Certificate.c27

theorem c29 : goal 26 67104831 7 16 4 3 [12288, 56, 7] :=
  @pairRule 26 67104831 6 15 4 3 [12288, 56, 7] 12 13 (by decide) rfl Certificate.c28

theorem c30 : goal 26 67104831 7 17 4 3 [56, 7] :=
  @splitRule 26 67104831 7 16 4 3 [56, 7] 12288 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c23 (by decide) (by decide)) Certificate.c29

theorem c31 : goal 26 67106879 8 18 4 3 [6144, 56, 7] :=
  @pairRule 26 67106879 7 17 4 3 [6144, 56, 7] 11 12 (by decide) rfl Certificate.c30

theorem c32 : goal 26 67106879 8 19 4 3 [56, 7] :=
  @splitRule 26 67106879 8 18 4 3 [56, 7] 6144 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p14 (by decide) (by decide)) Certificate.c31

theorem c33 : goal 26 67104824 4 12 5 3 [56] :=
  @splitRule 26 67104824 4 11 5 3 [56] 28672 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p24 (by decide) (by decide)) Certificate.p25

theorem c34 : goal 26 67104828 5 13 5 3 [4100, 56] :=
  @pairRule 26 67104828 4 12 5 3 [4100, 56] 2 12 (by decide) rfl Certificate.c33

theorem c35 : goal 26 67104828 5 14 5 3 [56] :=
  @splitRule 26 67104828 5 13 5 3 [56] 4100 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p23 (by decide) (by decide)) Certificate.c34

theorem c36 : goal 26 67104830 6 15 5 3 [56, 7] :=
  @pairRule 26 67104830 5 14 5 3 [56, 7] 1 2 (by decide) rfl Certificate.c35

theorem c37 : goal 26 67045437 6 13 3 3 [2049, 56, 7] :=
  @splitRule 26 67045437 6 12 3 3 [2049, 56, 7] 196608 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p26 (by decide) (by decide)) Certificate.p27

theorem c38 : goal 26 67076159 5 12 4 3 [32770, 56, 7] :=
  @splitRule 26 67076159 5 11 4 3 [32770, 56, 7] 458752 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p29 (by decide) (by decide)) Certificate.p30

theorem c39 : goal 26 67078207 6 12 4 3 [2048, 32770, 2049, 56, 7] :=
  @pinRule 26 67078207 5 12 4 3 [2048, 32770, 2049, 56, 7] 11 rfl Certificate.c38

theorem c40 : goal 26 67078207 6 13 4 3 [32770, 2049, 56, 7] :=
  @splitRule 26 67078207 6 12 4 3 [32770, 2049, 56, 7] 2048 (by decide +kernel) Certificate.p28 Certificate.c39

theorem c41 : goal 26 67078207 6 14 4 3 [2049, 56, 7] :=
  @splitRule 26 67078207 6 13 4 3 [2049, 56, 7] 32770 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c37 (by decide) (by decide)) Certificate.c40

theorem c42 : goal 26 67106872 5 11 3 3 [131080, 100352, 28672, 56] :=
  @splitRule 26 67106872 5 10 3 3 [131080, 100352, 28672, 56] 266240 (by decide +kernel) Certificate.p33 Certificate.p34

theorem c43 : goal 26 67106872 5 12 3 3 [100352, 28672, 56] :=
  @splitRule 26 67106872 5 11 3 3 [100352, 28672, 56] 131080 (by decide +kernel) Certificate.p32 Certificate.c42

theorem c44 : goal 26 67106872 5 13 4 3 [28672, 56] :=
  @splitRule 26 67106872 5 12 4 3 [28672, 56] 100352 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p31 (by decide) (by decide)) Certificate.c43

theorem c45 : goal 26 67106873 6 13 4 3 [28672, 2049, 56, 7] :=
  @pinRule 26 67106873 5 13 4 3 [28672, 2049, 56, 7] 0 rfl Certificate.c44

theorem c46 : goal 26 67106876 4 11 5 3 [28672, 56] :=
  @splitRule 26 67106876 4 10 5 3 [28672, 56] 12 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p35 (by decide) (by decide)) Certificate.p36

theorem c47 : goal 26 67106877 5 12 5 3 [28672, 2049, 56] :=
  @pairRule 26 67106877 4 11 5 3 [28672, 2049, 56] 0 11 (by decide) rfl Certificate.c46

theorem c48 : goal 26 67106879 6 13 5 3 [6, 28672, 2049, 56, 7] :=
  @pairRule 26 67106879 5 12 5 3 [6, 28672, 2049, 56, 7] 1 2 (by decide) rfl Certificate.c47

theorem c49 : goal 26 67106879 6 14 5 3 [28672, 2049, 56, 7] :=
  @splitRule 26 67106879 6 13 5 3 [28672, 2049, 56, 7] 6 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c45 (by decide) (by decide)) Certificate.c48

theorem c50 : goal 26 67106879 6 15 6 3 [2049, 56, 7] :=
  @splitRule 26 67106879 6 14 6 3 [2049, 56, 7] 28672 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c41 (by decide) (by decide)) Certificate.c49

theorem c51 : goal 26 67106879 6 16 6 3 [56, 7] :=
  @splitRule 26 67106879 6 15 6 3 [56, 7] 2049 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.c36 (by decide) (by decide)) Certificate.c50

theorem c52 : goal 26 67107903 7 17 6 3 [3072, 56, 7] :=
  @pairRule 26 67107903 6 16 6 3 [3072, 56, 7] 10 11 (by decide) rfl Certificate.c51

theorem c53 : goal 26 67107903 7 18 6 3 [56, 7] :=
  @splitRule 26 67107903 7 17 6 3 [56, 7] 3072 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.c30 (by decide) (by decide)) Certificate.c52

theorem c54 : goal 26 67108415 8 19 6 3 [1536, 56, 7] :=
  @pairRule 26 67108415 7 18 6 3 [1536, 56, 7] 9 10 (by decide) rfl Certificate.c53

theorem c55 : goal 26 67108415 8 20 6 3 [56, 7] :=
  @splitRule 26 67108415 8 19 6 3 [56, 7] 1536 (by decide +kernel) (expand (k' := 6) (w' := 3) Certificate.c32 (by decide) (by decide)) Certificate.c54

theorem c56 : goal 26 67043832 5 12 3 3 [448, 56] :=
  @splitRule 26 67043832 5 11 3 3 [448, 56] 196608 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p39 (by decide) (by decide)) Certificate.p40

theorem c57 : goal 26 67076600 6 13 3 3 [98304, 448, 56] :=
  @pairRule 26 67076600 5 12 3 3 [98304, 448, 56] 15 16 (by decide) rfl Certificate.c56

theorem c58 : goal 26 67076600 6 14 3 3 [448, 56] :=
  @splitRule 26 67076600 6 13 3 3 [448, 56] 98304 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p38 (by decide) (by decide)) Certificate.c57

theorem c59 : goal 26 67092984 7 15 3 3 [49152, 448, 56] :=
  @pairRule 26 67092984 6 14 3 3 [49152, 448, 56] 14 15 (by decide) rfl Certificate.c58

theorem c60 : goal 26 67092984 7 16 3 3 [448, 56] :=
  @splitRule 26 67092984 7 15 3 3 [448, 56] 49152 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p37 (by decide) (by decide)) Certificate.c59

theorem c61 : goal 26 67092984 5 11 3 3 [131080, 114688, 448, 56] :=
  @splitRule 26 67092984 5 10 3 3 [131080, 114688, 448, 56] 262208 (by decide +kernel) Certificate.p43 Certificate.p44

theorem c62 : goal 26 67092984 5 12 3 3 [114688, 448, 56] :=
  @splitRule 26 67092984 5 11 3 3 [114688, 448, 56] 131080 (by decide +kernel) Certificate.p42 Certificate.c61

theorem c63 : goal 26 67092984 5 13 4 3 [448, 56] :=
  @splitRule 26 67092984 5 12 4 3 [448, 56] 114688 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p41 (by decide) (by decide)) Certificate.c62

theorem c64 : goal 26 67101176 6 14 4 3 [24576, 448, 56] :=
  @pairRule 26 67101176 5 13 4 3 [24576, 448, 56] 13 14 (by decide) rfl Certificate.c63

theorem c65 : goal 26 67101176 6 15 4 3 [448, 56] :=
  @splitRule 26 67101176 6 14 4 3 [448, 56] 24576 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c58 (by decide) (by decide)) Certificate.c64

theorem c66 : goal 26 67101180 7 16 4 3 [8196, 448, 56] :=
  @pairRule 26 67101180 6 15 4 3 [8196, 448, 56] 2 13 (by decide) rfl Certificate.c65

theorem c67 : goal 26 67101180 7 17 4 3 [448, 56] :=
  @splitRule 26 67101180 7 16 4 3 [448, 56] 8196 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c60 (by decide) (by decide)) Certificate.c66

theorem c68 : goal 26 67101182 8 18 4 3 [448, 56, 7] :=
  @pairRule 26 67101182 7 17 4 3 [448, 56, 7] 1 2 (by decide) rfl Certificate.c67

theorem c69 : goal 26 67047879 6 10 3 3 [132, 131136, 65538, 4097, 448, 7] :=
  @splitRule 26 67047879 6 9 3 3 [132, 131136, 65538, 4097, 448, 7] 786688 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p49 (by decide) (by decide)) Certificate.p50

theorem c70 : goal 26 67047879 6 11 3 3 [131136, 65538, 4097, 448, 7] :=
  @splitRule 26 67047879 6 10 3 3 [131136, 65538, 4097, 448, 7] 132 (by decide +kernel) Certificate.p48 Certificate.c69

theorem c71 : goal 26 67047879 6 12 3 3 [65538, 4097, 448, 7] :=
  @splitRule 26 67047879 6 11 3 3 [65538, 4097, 448, 7] 131136 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p47 (by decide) (by decide)) Certificate.c70

theorem c72 : goal 26 67047879 6 13 3 3 [4097, 448, 7] :=
  @splitRule 26 67047879 6 12 3 3 [4097, 448, 7] 65538 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p46 (by decide) (by decide)) Certificate.c71

theorem c73 : goal 26 67080647 7 14 3 3 [98304, 4097, 448, 7] :=
  @pairRule 26 67080647 6 13 3 3 [98304, 4097, 448, 7] 15 16 (by decide) rfl Certificate.c72

theorem c74 : goal 26 67080647 7 15 3 3 [4097, 448, 7] :=
  @splitRule 26 67080647 7 14 3 3 [4097, 448, 7] 98304 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p45 (by decide) (by decide)) Certificate.c73

theorem c75 : goal 26 67080645 6 13 4 3 [4097, 448, 7] :=
  @splitRule 26 67080645 6 12 4 3 [4097, 448, 7] 98304 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p46 (by decide) (by decide)) Certificate.p51

theorem c76 : goal 26 67092932 4 11 5 3 [448] :=
  @splitRule 26 67092932 4 10 5 3 [448] 68 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p52 (by decide) (by decide)) Certificate.p53

theorem c77 : goal 26 67092934 5 12 5 3 [16386, 448] :=
  @pairRule 26 67092934 4 11 5 3 [16386, 448] 1 14 (by decide) rfl Certificate.c76

theorem c78 : goal 26 67092935 6 12 5 3 [16386, 4097, 448, 7] :=
  @pinRule 26 67092935 5 12 5 3 [16386, 4097, 448, 7] 0 rfl Certificate.c77

theorem c79 : goal 26 67092935 5 11 3 3 [229376, 16386, 448, 7] :=
  @splitRule 26 67092935 5 10 3 3 [229376, 16386, 448, 7] 262208 (by decide +kernel) Certificate.p55 Certificate.p56

theorem c80 : goal 26 67092935 5 12 4 3 [16386, 448, 7] :=
  @splitRule 26 67092935 5 11 4 3 [16386, 448, 7] 229376 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p54 (by decide) (by decide)) Certificate.c79

theorem c81 : goal 26 67097031 6 12 4 3 [4096, 16386, 4097, 448, 7] :=
  @pinRule 26 67097031 5 12 4 3 [4096, 16386, 4097, 448, 7] 12 rfl Certificate.c80

theorem c82 : goal 26 67097031 6 13 5 3 [16386, 4097, 448, 7] :=
  @splitRule 26 67097031 6 12 5 3 [16386, 4097, 448, 7] 4096 (by decide +kernel) Certificate.c78 (expand (k' := 5) (w' := 3) Certificate.c81 (by decide) (by decide))

theorem c83 : goal 26 67097031 6 14 5 3 [4097, 448, 7] :=
  @splitRule 26 67097031 6 13 5 3 [4097, 448, 7] 16386 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c75 (by decide) (by decide)) Certificate.c82

theorem c84 : goal 26 67097063 7 15 5 3 [16416, 4097, 448, 7] :=
  @pairRule 26 67097063 6 14 5 3 [16416, 4097, 448, 7] 5 14 (by decide) rfl Certificate.c83

theorem c85 : goal 26 67097063 7 16 5 3 [4097, 448, 7] :=
  @splitRule 26 67097063 7 15 5 3 [4097, 448, 7] 16416 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c74 (by decide) (by decide)) Certificate.c84

theorem c86 : goal 26 67097079 8 17 5 3 [4097, 448, 56, 7] :=
  @pairRule 26 67097079 7 16 5 3 [4097, 448, 56, 7] 4 5 (by decide) rfl Certificate.c85

theorem c87 : goal 26 67084776 6 13 4 3 [8200, 448, 56] :=
  @splitRule 26 67084776 6 12 4 3 [8200, 448, 56] 98304 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p58 (by decide) (by decide)) Certificate.p59

theorem c88 : goal 26 67088872 7 14 4 3 [36864, 8200, 448, 56] :=
  @pairRule 26 67088872 6 13 4 3 [36864, 8200, 448, 56] 12 15 (by decide) rfl Certificate.c87

theorem c89 : goal 26 67088872 7 15 4 3 [8200, 448, 56] :=
  @splitRule 26 67088872 7 14 4 3 [8200, 448, 56] 36864 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p57 (by decide) (by decide)) Certificate.c88

theorem c90 : goal 26 67088873 8 15 4 3 [8200, 4097, 448, 56, 7] :=
  @pinRule 26 67088873 7 15 4 3 [8200, 4097, 448, 56, 7] 0 rfl Certificate.c89

theorem c91 : goal 26 67072301 7 10 4 3 [589824, 458752, 288, 16388, 8200, 4097, 56, 7] :=
  @splitRule 26 67072301 7 9 4 3 [589824, 458752, 288, 16388, 8200, 4097, 56, 7] 3276800 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p63 (by decide) (by decide)) Certificate.p64

theorem c92 : goal 26 67072301 7 11 4 3 [458752, 288, 16388, 8200, 4097, 56, 7] :=
  @splitRule 26 67072301 7 10 4 3 [458752, 288, 16388, 8200, 4097, 56, 7] 589824 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p62 (by decide) (by decide)) Certificate.c91

theorem c93 : goal 26 67072301 7 12 5 3 [288, 16388, 8200, 4097, 56, 7] :=
  @splitRule 26 67072301 7 11 5 3 [288, 16388, 8200, 4097, 56, 7] 458752 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p61 (by decide) (by decide)) Certificate.c92

theorem c94 : goal 26 67072301 7 13 5 3 [16388, 8200, 4097, 56, 7] :=
  @splitRule 26 67072301 7 12 5 3 [16388, 8200, 4097, 56, 7] 288 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p60 (by decide) (by decide)) Certificate.c93

theorem c95 : goal 26 67072429 8 14 5 3 [16388, 8200, 4097, 448, 56, 7] :=
  @pairRule 26 67072429 7 13 5 3 [16388, 8200, 4097, 448, 56, 7] 7 8 (by decide) rfl Certificate.c94

theorem c96 : goal 26 66122093 8 12 1 3 [32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66122093 8 11 1 3 [32832, 16388, 8200, 4097, 448, 56, 7] 3145728 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p65 (by decide) (by decide)) Certificate.p66

theorem c97 : goal 26 66613741 7 10 2 3 [1048640, 524416, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66613741 7 9 2 3 [1048640, 524416, 16388, 8200, 4097, 448, 56, 7] 6291712 (by decide +kernel) Certificate.p69 Certificate.p70

theorem c98 : goal 26 66613741 7 11 2 3 [524416, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66613741 7 10 2 3 [524416, 16388, 8200, 4097, 448, 56, 7] 1048640 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p68 (by decide) (by decide)) Certificate.c97

theorem c99 : goal 26 66646509 8 11 2 3 [32768, 524416, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 66646509 7 11 2 3 [32768, 524416, 32832, 16388, 8200, 4097, 448, 56, 7] 15 rfl Certificate.c98

theorem c100 : goal 26 66646509 8 12 3 3 [524416, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66646509 8 11 3 3 [524416, 32832, 16388, 8200, 4097, 448, 56, 7] 32768 (by decide +kernel) Certificate.p67 (expand (k' := 3) (w' := 3) Certificate.c99 (by decide) (by decide))

theorem c101 : goal 26 66646509 8 13 3 3 [32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66646509 8 12 3 3 [32832, 16388, 8200, 4097, 448, 56, 7] 524416 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.c96 (by decide) (by decide)) Certificate.c100

theorem c102 : goal 26 66384365 7 9 3 3 [266240, 160, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66384365 7 8 3 3 [266240, 160, 32832, 16388, 8200, 4097, 448, 56, 7] 8448 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p73 (by decide) (by decide)) Certificate.p74

theorem c103 : goal 26 66384365 7 10 3 3 [160, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66384365 7 9 3 3 [160, 32832, 16388, 8200, 4097, 448, 56, 7] 266240 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p72 (by decide) (by decide)) Certificate.c102

theorem c104 : goal 26 66384365 7 11 3 3 [32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 66384365 7 10 3 3 [32832, 16388, 8200, 4097, 448, 56, 7] 160 (by decide +kernel) Certificate.p71 Certificate.c103

theorem c105 : goal 26 66515437 8 12 3 3 [458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @pairRule 26 66515437 7 11 3 3 [458752, 32832, 16388, 8200, 4097, 448, 56, 7] 17 18 (by decide) rfl Certificate.c104

theorem c106 : goal 26 67105093 7 9 3 3 [12288, 131328, 589824, 458752, 32832, 16388, 4097, 448, 7] :=
  @splitRule 26 67105093 7 8 3 3 [12288, 131328, 589824, 458752, 32832, 16388, 4097, 448, 7] 294912 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p77 (by decide) (by decide)) Certificate.p78

theorem c107 : goal 26 67105093 7 10 3 3 [131328, 589824, 458752, 32832, 16388, 4097, 448, 7] :=
  @splitRule 26 67105093 7 9 3 3 [131328, 589824, 458752, 32832, 16388, 4097, 448, 7] 12288 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p76 (by decide) (by decide)) Certificate.c106

theorem c108 : goal 26 67105093 7 11 3 3 [589824, 458752, 32832, 16388, 4097, 448, 7] :=
  @splitRule 26 67105093 7 10 3 3 [589824, 458752, 32832, 16388, 4097, 448, 7] 131328 (by decide +kernel) Certificate.p75 Certificate.c107

theorem c109 : goal 26 67105101 8 11 3 3 [589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67105101 7 11 3 3 [589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] 3 rfl Certificate.c108

theorem c110 : goal 26 66052584 6 9 4 3 [160, 589824, 458752, 32832, 8200, 448, 56] :=
  @splitRule 26 66052584 6 8 4 3 [160, 589824, 458752, 32832, 8200, 448, 56] 8448 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p79 (by decide) (by decide)) Certificate.p80

theorem c111 : goal 26 66052588 7 10 4 3 [160, 589824, 458752, 32832, 16388, 8200, 448, 56] :=
  @pairRule 26 66052588 6 9 4 3 [160, 589824, 458752, 32832, 16388, 8200, 448, 56] 2 14 (by decide) rfl Certificate.c110

theorem c112 : goal 26 66052589 8 10 4 3 [160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 66052589 7 10 4 3 [160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] 0 rfl Certificate.c111

theorem c113 : goal 26 67105261 8 9 3 3 [6299648, 1052672, 160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 8 3 3 [6299648, 1052672, 160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] 164096 (by decide +kernel) Certificate.p82 Certificate.p83

theorem c114 : goal 26 67105261 8 10 4 3 [1052672, 160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 9 4 3 [1052672, 160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] 6299648 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p81 (by decide) (by decide)) Certificate.c113

theorem c115 : goal 26 67105261 8 11 4 3 [160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 10 4 3 [160, 589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] 1052672 (by decide +kernel) Certificate.c112 Certificate.c114

theorem c116 : goal 26 67105261 8 12 4 3 [589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 11 4 3 [589824, 458752, 32832, 16388, 8200, 4097, 448, 56, 7] 160 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c109 (by decide) (by decide)) Certificate.c115

theorem c117 : goal 26 67105261 8 13 4 3 [458752, 32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 12 4 3 [458752, 32832, 16388, 8200, 4097, 448, 56, 7] 589824 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c105 (by decide) (by decide)) Certificate.c116

theorem c118 : goal 26 67105261 8 14 5 3 [32832, 16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 13 5 3 [32832, 16388, 8200, 4097, 448, 56, 7] 458752 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c101 (by decide) (by decide)) Certificate.c117

theorem c119 : goal 26 67105261 8 15 5 3 [16388, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 14 5 3 [16388, 8200, 4097, 448, 56, 7] 32832 (by decide +kernel) Certificate.c95 Certificate.c118

theorem c120 : goal 26 67105261 8 16 5 3 [8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105261 8 15 5 3 [8200, 4097, 448, 56, 7] 16388 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c90 (by decide) (by decide)) Certificate.c119

theorem c121 : goal 26 66859071 6 11 3 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 66859071 6 10 3 3 [18, 8200, 4097, 56, 7] 4096 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p85 (by decide) (by decide)) Certificate.p86

theorem c122 : goal 26 66990143 7 12 3 3 [393216, 18, 8200, 4097, 56, 7] :=
  @pairRule 26 66990143 6 11 3 3 [393216, 18, 8200, 4097, 56, 7] 17 18 (by decide) rfl Certificate.c121

theorem c123 : goal 26 66990143 7 13 3 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 66990143 7 12 3 3 [18, 8200, 4097, 56, 7] 393216 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p84 (by decide) (by decide)) Certificate.c122

theorem c124 : goal 26 66924607 6 8 2 3 [1310752, 65540, 851968, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66924607 6 7 2 3 [1310752, 65540, 851968, 18, 8200, 4097, 56, 7] 532480 (by decide +kernel) Certificate.p90 Certificate.p91

theorem c125 : goal 26 66924607 6 9 3 3 [65540, 851968, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66924607 6 8 3 3 [65540, 851968, 18, 8200, 4097, 56, 7] 1310752 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p89 (by decide) (by decide)) Certificate.c124

theorem c126 : goal 26 66924607 6 10 3 3 [851968, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66924607 6 9 3 3 [851968, 18, 8200, 4097, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p88 (by decide) (by decide)) Certificate.c125

theorem c127 : goal 26 66924607 6 11 4 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 66924607 6 10 4 3 [18, 8200, 4097, 56, 7] 851968 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p87 (by decide) (by decide)) Certificate.c126

theorem c128 : goal 26 66957375 7 12 4 3 [98560, 18, 8200, 4097, 56, 7] :=
  @pairRule 26 66957375 6 11 4 3 [98560, 18, 8200, 4097, 56, 7] 15 16 (by decide) rfl Certificate.c127

theorem c129 : goal 26 66695231 6 8 2 3 [1114144, 32772, 622592, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66695231 6 7 2 3 [1114144, 32772, 622592, 18, 8200, 4097, 56, 7] 532480 (by decide +kernel) Certificate.p94 Certificate.p95

theorem c130 : goal 26 66695231 6 9 3 3 [32772, 622592, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66695231 6 8 3 3 [32772, 622592, 18, 8200, 4097, 56, 7] 1114144 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p93 (by decide) (by decide)) Certificate.c129

theorem c131 : goal 26 66695231 6 10 3 3 [622592, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66695231 6 9 3 3 [622592, 18, 8200, 4097, 56, 7] 32772 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p92 (by decide) (by decide)) Certificate.c130

theorem c132 : goal 26 66695231 6 11 4 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 66695231 6 10 4 3 [18, 8200, 4097, 56, 7] 622592 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p87 (by decide) (by decide)) Certificate.c131

theorem c133 : goal 26 66695487 7 11 4 3 [131328, 98560, 18, 8200, 4097, 56, 7] :=
  @pinRule 26 66695487 6 11 4 3 [131328, 98560, 18, 8200, 4097, 56, 7] 8 rfl Certificate.c132

theorem c134 : goal 26 67084602 6 10 4 3 [393216, 131328, 98560, 18, 8200, 56] :=
  @splitRule 26 67084602 6 9 4 3 [393216, 131328, 98560, 18, 8200, 56] 1572896 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p96 (by decide) (by decide)) Certificate.p97

theorem c135 : goal 26 67084603 7 10 4 3 [393216, 131328, 98560, 18, 8200, 4097, 56, 7] :=
  @pinRule 26 67084603 6 10 4 3 [393216, 131328, 98560, 18, 8200, 4097, 56, 7] 0 rfl Certificate.c134

theorem c136 : goal 26 66531615 7 9 3 3 [4100, 393216, 131328, 98560, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66531615 7 8 3 3 [4100, 393216, 131328, 98560, 18, 8200, 4097, 56, 7] 1114112 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p98 (by decide) (by decide)) Certificate.p99

theorem c137 : goal 26 67088703 7 9 3 3 [557088, 4100, 393216, 131328, 98560, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67088703 7 8 3 3 [557088, 4100, 393216, 131328, 98560, 18, 8200, 4097, 56, 7] 3153920 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p100 (by decide) (by decide)) Certificate.p101

theorem c138 : goal 26 67088703 7 10 4 3 [4100, 393216, 131328, 98560, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67088703 7 9 4 3 [4100, 393216, 131328, 98560, 18, 8200, 4097, 56, 7] 557088 (by decide +kernel) Certificate.c136 Certificate.c137

theorem c139 : goal 26 67088703 7 11 4 3 [393216, 131328, 98560, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67088703 7 10 4 3 [393216, 131328, 98560, 18, 8200, 4097, 56, 7] 4100 (by decide +kernel) Certificate.c135 Certificate.c138

theorem c140 : goal 26 67088703 7 12 4 3 [131328, 98560, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67088703 7 11 4 3 [131328, 98560, 18, 8200, 4097, 56, 7] 393216 (by decide +kernel) Certificate.c133 Certificate.c139

theorem c141 : goal 26 67088703 7 13 4 3 [98560, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67088703 7 12 4 3 [98560, 18, 8200, 4097, 56, 7] 131328 (by decide +kernel) Certificate.c128 Certificate.c140

theorem c142 : goal 26 67088703 7 14 5 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 67088703 7 13 5 3 [18, 8200, 4097, 56, 7] 98560 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c123 (by decide) (by decide)) Certificate.c141

theorem c143 : goal 26 67088831 8 15 5 3 [18, 8200, 4097, 448, 56, 7] :=
  @pairRule 26 67088831 7 14 5 3 [18, 8200, 4097, 448, 56, 7] 7 8 (by decide) rfl Certificate.c142

theorem c144 : goal 26 66924863 7 12 4 3 [65920, 18, 8200, 4097, 56, 7] :=
  @pairRule 26 66924863 6 11 4 3 [65920, 18, 8200, 4097, 56, 7] 8 16 (by decide) rfl Certificate.c127

theorem c145 : goal 26 66662719 6 8 2 3 [1114144, 260, 590080, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66662719 6 7 2 3 [1114144, 260, 590080, 18, 8200, 4097, 56, 7] 532480 (by decide +kernel) Certificate.p104 Certificate.p105

theorem c146 : goal 26 66662719 6 9 3 3 [260, 590080, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66662719 6 8 3 3 [260, 590080, 18, 8200, 4097, 56, 7] 1114144 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p103 (by decide) (by decide)) Certificate.c145

theorem c147 : goal 26 66662719 6 10 3 3 [590080, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66662719 6 9 3 3 [590080, 18, 8200, 4097, 56, 7] 260 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p102 (by decide) (by decide)) Certificate.c146

theorem c148 : goal 26 66662719 6 11 4 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 66662719 6 10 4 3 [18, 8200, 4097, 56, 7] 590080 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p87 (by decide) (by decide)) Certificate.c147

theorem c149 : goal 26 66662847 7 11 4 3 [131200, 65920, 18, 8200, 4097, 56, 7] :=
  @pinRule 26 66662847 6 11 4 3 [131200, 65920, 18, 8200, 4097, 56, 7] 7 rfl Certificate.c148

theorem c150 : goal 26 67051962 6 10 4 3 [393216, 131200, 65920, 18, 8200, 56] :=
  @splitRule 26 67051962 6 9 4 3 [393216, 131200, 65920, 18, 8200, 56] 1572896 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p106 (by decide) (by decide)) Certificate.p107

theorem c151 : goal 26 67051963 7 10 4 3 [393216, 131200, 65920, 18, 8200, 4097, 56, 7] :=
  @pinRule 26 67051963 6 10 4 3 [393216, 131200, 65920, 18, 8200, 4097, 56, 7] 0 rfl Certificate.c150

theorem c152 : goal 26 66531487 7 9 3 3 [4100, 393216, 131200, 65920, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66531487 7 8 3 3 [4100, 393216, 131200, 65920, 18, 8200, 4097, 56, 7] 1114112 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p108 (by decide) (by decide)) Certificate.p109

theorem c153 : goal 26 67056063 7 9 3 3 [524576, 4100, 393216, 131200, 65920, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67056063 7 8 3 3 [524576, 4100, 393216, 131200, 65920, 18, 8200, 4097, 56, 7] 3153920 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p110 (by decide) (by decide)) Certificate.p111

theorem c154 : goal 26 67056063 7 10 4 3 [4100, 393216, 131200, 65920, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67056063 7 9 4 3 [4100, 393216, 131200, 65920, 18, 8200, 4097, 56, 7] 524576 (by decide +kernel) Certificate.c152 Certificate.c153

theorem c155 : goal 26 67056063 7 11 4 3 [393216, 131200, 65920, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67056063 7 10 4 3 [393216, 131200, 65920, 18, 8200, 4097, 56, 7] 4100 (by decide +kernel) Certificate.c151 Certificate.c154

theorem c156 : goal 26 67056063 7 12 4 3 [131200, 65920, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67056063 7 11 4 3 [131200, 65920, 18, 8200, 4097, 56, 7] 393216 (by decide +kernel) Certificate.c149 Certificate.c155

theorem c157 : goal 26 67056063 7 13 4 3 [65920, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67056063 7 12 4 3 [65920, 18, 8200, 4097, 56, 7] 131200 (by decide +kernel) Certificate.c144 Certificate.c156

theorem c158 : goal 26 67056063 7 14 5 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 67056063 7 13 5 3 [18, 8200, 4097, 56, 7] 65920 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c123 (by decide) (by decide)) Certificate.c157

theorem c159 : goal 26 67056127 8 14 5 3 [16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67056127 7 14 5 3 [16448, 18, 8200, 4097, 448, 56, 7] 6 rfl Certificate.c158

theorem c160 : goal 26 67031383 7 10 4 3 [131076, 917504, 49152, 16448, 18, 4097, 448, 7] :=
  @splitRule 26 67031383 7 9 4 3 [131076, 917504, 49152, 16448, 18, 4097, 448, 7] 3407872 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p114 (by decide) (by decide)) Certificate.p115

theorem c161 : goal 26 67031383 7 11 4 3 [917504, 49152, 16448, 18, 4097, 448, 7] :=
  @splitRule 26 67031383 7 10 4 3 [917504, 49152, 16448, 18, 4097, 448, 7] 131076 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p113 (by decide) (by decide)) Certificate.c160

theorem c162 : goal 26 67031383 7 12 5 3 [49152, 16448, 18, 4097, 448, 7] :=
  @splitRule 26 67031383 7 11 5 3 [49152, 16448, 18, 4097, 448, 7] 917504 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p112 (by decide) (by decide)) Certificate.c161

theorem c163 : goal 26 67031391 8 12 5 3 [49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67031391 7 12 5 3 [49152, 16448, 18, 8200, 4097, 448, 56, 7] 3 rfl Certificate.c162

theorem c164 : goal 26 66969950 7 9 3 3 [262148, 6, 73728, 49152, 16448, 18, 8200, 448, 56] :=
  @splitRule 26 66969950 7 8 3 3 [262148, 6, 73728, 49152, 16448, 18, 8200, 448, 56] 524544 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p118 (by decide) (by decide)) Certificate.p119

theorem c165 : goal 26 66969950 7 10 3 3 [6, 73728, 49152, 16448, 18, 8200, 448, 56] :=
  @splitRule 26 66969950 7 9 3 3 [6, 73728, 49152, 16448, 18, 8200, 448, 56] 262148 (by decide +kernel) Certificate.p117 Certificate.c164

theorem c166 : goal 26 66969950 7 11 3 3 [73728, 49152, 16448, 18, 8200, 448, 56] :=
  @splitRule 26 66969950 7 10 3 3 [73728, 49152, 16448, 18, 8200, 448, 56] 6 (by decide +kernel) Certificate.p116 Certificate.c165

theorem c167 : goal 26 66969951 8 11 3 3 [73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 66969951 7 11 3 3 [73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 0 rfl Certificate.c166

theorem c168 : goal 26 66183519 7 9 3 3 [1114112, 73728, 49152, 16448, 18, 8200, 448, 56, 7] :=
  @splitRule 26 66183519 7 8 3 3 [1114112, 73728, 49152, 16448, 18, 8200, 448, 56, 7] 2097408 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p121 (by decide) (by decide)) Certificate.p122

theorem c169 : goal 26 66183519 7 10 3 3 [73728, 49152, 16448, 18, 8200, 448, 56, 7] :=
  @splitRule 26 66183519 7 9 3 3 [73728, 49152, 16448, 18, 8200, 448, 56, 7] 1114112 (by decide +kernel) (expand (k' := 3) (w' := 3) Certificate.p120 (by decide) (by decide)) Certificate.c168

theorem c170 : goal 26 66187615 8 10 3 3 [135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 66187615 7 10 3 3 [135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 12 rfl Certificate.c169

theorem c171 : goal 26 67105119 8 8 3 3 [2162688, 1048584, 917504, 135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105119 8 7 3 3 [2162688, 1048584, 917504, 135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 8212 (by decide +kernel) Certificate.p125 Certificate.p126

theorem c172 : goal 26 67105119 8 9 4 3 [1048584, 917504, 135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105119 8 8 4 3 [1048584, 917504, 135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 2162688 (by decide +kernel) Certificate.p124 (expand (k' := 4) (w' := 3) Certificate.c171 (by decide) (by decide))

theorem c173 : goal 26 67105119 8 10 4 3 [917504, 135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105119 8 9 4 3 [917504, 135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 1048584 (by decide +kernel) Certificate.p123 Certificate.c172

theorem c174 : goal 26 67105119 8 11 5 3 [135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105119 8 10 5 3 [135168, 73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 917504 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.c170 (by decide) (by decide)) Certificate.c173

theorem c175 : goal 26 67105119 8 12 5 3 [73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105119 8 11 5 3 [73728, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 135168 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c167 (by decide) (by decide)) Certificate.c174

theorem c176 : goal 26 67105119 8 13 5 3 [49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105119 8 12 5 3 [49152, 16448, 18, 8200, 4097, 448, 56, 7] 73728 (by decide +kernel) Certificate.c163 Certificate.c175

theorem c177 : goal 26 67055675 6 9 4 3 [589824, 458752, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67055675 6 8 4 3 [589824, 458752, 18, 8200, 4097, 56, 7] 4128 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p129 (by decide) (by decide)) Certificate.p130

theorem c178 : goal 26 67055675 6 10 4 3 [458752, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67055675 6 9 4 3 [458752, 18, 8200, 4097, 56, 7] 589824 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p128 (by decide) (by decide)) Certificate.c177

theorem c179 : goal 26 67055675 6 11 5 3 [18, 8200, 4097, 56, 7] :=
  @splitRule 26 67055675 6 10 5 3 [18, 8200, 4097, 56, 7] 458752 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p127 (by decide) (by decide)) Certificate.c178

theorem c180 : goal 26 67055803 7 11 5 3 [160, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67055803 6 11 5 3 [160, 18, 8200, 4097, 448, 56, 7] 7 rfl Certificate.c179

theorem c181 : goal 26 67055803 6 9 5 3 [65664, 160, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67055803 6 8 5 3 [65664, 160, 18, 8200, 4097, 56, 7] 458752 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p132 (by decide) (by decide)) Certificate.p133

theorem c182 : goal 26 67055803 6 10 5 3 [160, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67055803 6 9 5 3 [160, 18, 8200, 4097, 56, 7] 65664 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p131 (by decide) (by decide)) Certificate.c181

theorem c183 : goal 26 67055867 7 10 5 3 [68, 160, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67055867 6 10 5 3 [68, 160, 18, 8200, 4097, 448, 56, 7] 6 rfl Certificate.c182

theorem c184 : goal 26 67055871 7 11 5 3 [68, 160, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67055871 7 10 5 3 [68, 160, 18, 8200, 4097, 448, 56, 7] 4 (by decide +kernel) Certificate.c183 (expand (k' := 5) (w' := 3) Certificate.p134 (by decide) (by decide))

theorem c185 : goal 26 67055871 7 12 5 3 [160, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67055871 7 11 5 3 [160, 18, 8200, 4097, 448, 56, 7] 68 (by decide +kernel) Certificate.c180 Certificate.c184

theorem c186 : goal 26 67072255 8 12 5 3 [160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67072255 7 12 5 3 [160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 14 rfl Certificate.c185

theorem c187 : goal 26 67084730 6 9 5 3 [65538, 33024, 160, 18, 8200, 448, 56] :=
  @splitRule 26 67084730 6 8 5 3 [65538, 33024, 160, 18, 8200, 448, 56] 458752 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p136 (by decide) (by decide)) Certificate.p137

theorem c188 : goal 26 67084730 6 10 5 3 [33024, 160, 18, 8200, 448, 56] :=
  @splitRule 26 67084730 6 9 5 3 [33024, 160, 18, 8200, 448, 56] 65538 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.p135 (by decide) (by decide)) Certificate.c187

theorem c189 : goal 26 67084731 7 10 5 3 [33024, 160, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67084731 6 10 5 3 [33024, 160, 18, 8200, 4097, 448, 56, 7] 0 rfl Certificate.c188

theorem c190 : goal 26 67015095 6 9 5 3 [4100, 33024, 160, 18, 4097, 448, 7] :=
  @splitRule 26 67015095 6 8 5 3 [4100, 33024, 160, 18, 4097, 448, 7] 131088 (by decide +kernel) Certificate.p138 (expand (k' := 5) (w' := 3) Certificate.p139 (by decide) (by decide))

theorem c191 : goal 26 67015103 7 9 5 3 [4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67015103 6 9 5 3 [4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] 3 rfl Certificate.c190

theorem c192 : goal 26 67088831 7 8 5 3 [32776, 73728, 4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67088831 7 7 5 3 [32776, 73728, 4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] 393248 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p141 (by decide) (by decide)) Certificate.p142

theorem c193 : goal 26 67088831 7 9 5 3 [73728, 4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67088831 7 8 5 3 [73728, 4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] 32776 (by decide +kernel) Certificate.p140 Certificate.c192

theorem c194 : goal 26 67088831 7 10 5 3 [4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67088831 7 9 5 3 [4100, 33024, 160, 18, 8200, 4097, 448, 56, 7] 73728 (by decide +kernel) Certificate.c191 Certificate.c193

theorem c195 : goal 26 67088831 7 11 5 3 [33024, 160, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67088831 7 10 5 3 [33024, 160, 18, 8200, 4097, 448, 56, 7] 4100 (by decide +kernel) Certificate.c189 Certificate.c194

theorem c196 : goal 26 67105215 8 11 5 3 [33024, 160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67105215 7 11 5 3 [33024, 160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 14 rfl Certificate.c195

theorem c197 : goal 26 66908475 6 9 4 3 [33024, 49152, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 66908475 6 8 4 3 [33024, 49152, 18, 8200, 4097, 56, 7] 4128 (by decide +kernel) (expand (k' := 4) (w' := 3) Certificate.p144 (by decide) (by decide)) Certificate.p145

theorem c198 : goal 26 66908603 7 9 4 3 [65664, 33024, 160, 49152, 18, 8200, 4097, 56, 7] :=
  @pinRule 26 66908603 6 9 4 3 [65664, 33024, 160, 49152, 18, 8200, 4097, 56, 7] 7 rfl Certificate.c197

theorem c199 : goal 26 67105215 7 9 4 3 [196612, 65664, 33024, 160, 49152, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67105215 7 8 4 3 [196612, 65664, 33024, 160, 49152, 18, 8200, 4097, 56, 7] 8448 (by decide +kernel) Certificate.p146 Certificate.p147

theorem c200 : goal 26 67105215 7 10 5 3 [65664, 33024, 160, 49152, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67105215 7 9 5 3 [65664, 33024, 160, 49152, 18, 8200, 4097, 56, 7] 196612 (by decide +kernel) Certificate.c198 Certificate.c199

theorem c201 : goal 26 67105215 7 11 5 3 [33024, 160, 49152, 18, 8200, 4097, 56, 7] :=
  @splitRule 26 67105215 7 10 5 3 [33024, 160, 49152, 18, 8200, 4097, 56, 7] 65664 (by decide +kernel) Certificate.p143 Certificate.c200

theorem c202 : goal 26 67105279 8 11 5 3 [64, 33024, 160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @pinRule 26 67105279 7 11 5 3 [64, 33024, 160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 6 rfl Certificate.c201

theorem c203 : goal 26 67105279 8 12 5 3 [33024, 160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 11 5 3 [33024, 160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 64 (by decide +kernel) Certificate.c196 Certificate.c202

theorem c204 : goal 26 67105279 8 13 5 3 [160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 12 5 3 [160, 49152, 16448, 18, 8200, 4097, 448, 56, 7] 33024 (by decide +kernel) Certificate.c186 Certificate.c203

theorem c205 : goal 26 67105279 8 14 5 3 [49152, 16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 13 5 3 [49152, 16448, 18, 8200, 4097, 448, 56, 7] 160 (by decide +kernel) Certificate.c176 Certificate.c204

theorem c206 : goal 26 67105279 8 15 5 3 [16448, 18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 14 5 3 [16448, 18, 8200, 4097, 448, 56, 7] 49152 (by decide +kernel) Certificate.c159 Certificate.c205

theorem c207 : goal 26 67105279 8 16 5 3 [18, 8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 15 5 3 [18, 8200, 4097, 448, 56, 7] 16448 (by decide +kernel) Certificate.c143 Certificate.c206

theorem c208 : goal 26 67105279 8 17 5 3 [8200, 4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 16 5 3 [8200, 4097, 448, 56, 7] 18 (by decide +kernel) Certificate.c120 Certificate.c207

theorem c209 : goal 26 67105279 8 18 5 3 [4097, 448, 56, 7] :=
  @splitRule 26 67105279 8 17 5 3 [4097, 448, 56, 7] 8200 (by decide +kernel) Certificate.c86 Certificate.c208

theorem c210 : goal 26 67105279 8 19 5 3 [448, 56, 7] :=
  @splitRule 26 67105279 8 18 5 3 [448, 56, 7] 4097 (by decide +kernel) (expand (k' := 5) (w' := 3) Certificate.c68 (by decide) (by decide)) Certificate.c209

theorem c211 : goal 26 67047360 5 12 2 4 [3584, 448] :=
  @splitRule 26 67047360 5 11 2 4 [3584, 448] 196608 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p149 (by decide) (by decide)) Certificate.p150

theorem c212 : goal 26 67047392 6 13 2 4 [65568, 3584, 448] :=
  @pairRule 26 67047392 5 12 2 4 [65568, 3584, 448] 5 16 (by decide) rfl Certificate.c211

theorem c213 : goal 26 67047392 6 14 2 4 [3584, 448] :=
  @splitRule 26 67047392 6 13 2 4 [3584, 448] 65568 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p148 (by decide) (by decide)) Certificate.c212

theorem c214 : goal 26 67047408 7 15 2 4 [3584, 448, 56] :=
  @pairRule 26 67047408 6 14 2 4 [3584, 448, 56] 4 5 (by decide) rfl Certificate.c213

theorem c215 : goal 26 66981692 6 10 2 5 [1056, 131584, 272, 12, 3584, 56] :=
  @splitRule 26 66981692 6 9 2 5 [1056, 131584, 272, 12, 3584, 56] 4 (by decide +kernel) Certificate.p154 (expand (k' := 2) (w' := 5) Certificate.p155 (by decide) (by decide))

theorem c216 : goal 26 66981692 6 11 3 5 [131584, 272, 12, 3584, 56] :=
  @splitRule 26 66981692 6 10 3 5 [131584, 272, 12, 3584, 56] 1056 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p153 (by decide) (by decide)) (expand (k' := 3) (w' := 5) Certificate.c215 (by decide) (by decide))

theorem c217 : goal 26 66981692 6 12 3 5 [272, 12, 3584, 56] :=
  @splitRule 26 66981692 6 11 3 5 [272, 12, 3584, 56] 131584 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p152 (by decide) (by decide)) Certificate.c216

theorem c218 : goal 26 66981692 6 13 3 5 [12, 3584, 56] :=
  @splitRule 26 66981692 6 12 3 5 [12, 3584, 56] 272 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p151 (by decide) (by decide)) Certificate.c217

theorem c219 : goal 26 66981820 7 14 3 5 [12, 3584, 448, 56] :=
  @pairRule 26 66981820 6 13 3 5 [12, 3584, 448, 56] 7 8 (by decide) rfl Certificate.c218

theorem c220 : goal 26 67047276 7 9 2 4 [524320, 1280, 262656, 131076, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047276 7 8 2 4 [524320, 1280, 262656, 131076, 65600, 12, 3584, 448, 56] 67584 (by decide +kernel) Certificate.p160 Certificate.p161

theorem c221 : goal 26 67047276 7 10 2 4 [1280, 262656, 131076, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047276 7 9 2 4 [1280, 262656, 131076, 65600, 12, 3584, 448, 56] 524320 (by decide +kernel) Certificate.p159 Certificate.c220

theorem c222 : goal 26 67047276 7 11 3 4 [262656, 131076, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047276 7 10 3 4 [262656, 131076, 65600, 12, 3584, 448, 56] 1280 (by decide +kernel) Certificate.p158 (expand (k' := 3) (w' := 4) Certificate.c221 (by decide) (by decide))

theorem c223 : goal 26 67047276 7 12 3 4 [131076, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047276 7 11 3 4 [131076, 65600, 12, 3584, 448, 56] 262656 (by decide +kernel) Certificate.p157 Certificate.c222

theorem c224 : goal 26 67047276 7 13 3 4 [65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047276 7 12 3 4 [65600, 12, 3584, 448, 56] 131076 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p156 (by decide) (by decide)) Certificate.c223

theorem c225 : goal 26 66914812 6 9 3 4 [2080, 788480, 144, 65600, 12, 448, 56] :=
  @splitRule 26 66914812 6 8 3 4 [2080, 788480, 144, 65600, 12, 448, 56] 65792 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p164 (by decide) (by decide)) (expand (k' := 3) (w' := 4) Certificate.p165 (by decide) (by decide))

theorem c226 : goal 26 66914812 6 10 3 4 [788480, 144, 65600, 12, 448, 56] :=
  @splitRule 26 66914812 6 9 3 4 [788480, 144, 65600, 12, 448, 56] 2080 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p163 (by decide) (by decide)) Certificate.c225

theorem c227 : goal 26 66914812 6 11 4 4 [144, 65600, 12, 448, 56] :=
  @splitRule 26 66914812 6 10 4 4 [144, 65600, 12, 448, 56] 788480 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p162 (by decide) (by decide)) Certificate.c226

theorem c228 : goal 26 66915836 7 12 4 4 [144, 65600, 12, 3584, 448, 56] :=
  @pairRule 26 66915836 6 11 4 4 [144, 65600, 12, 3584, 448, 56] 10 11 (by decide) rfl Certificate.c227

theorem c229 : goal 26 67043836 6 9 3 4 [131104, 917504, 144, 65600, 12, 448, 56] :=
  @splitRule 26 67043836 6 8 3 4 [131104, 917504, 144, 65600, 12, 448, 56] 65792 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p167 (by decide) (by decide)) (expand (k' := 3) (w' := 4) Certificate.p168 (by decide) (by decide))

theorem c230 : goal 26 67043836 6 10 3 4 [917504, 144, 65600, 12, 448, 56] :=
  @splitRule 26 67043836 6 9 3 4 [917504, 144, 65600, 12, 448, 56] 131104 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p166 (by decide) (by decide)) Certificate.c229

theorem c231 : goal 26 67043836 6 11 4 4 [144, 65600, 12, 448, 56] :=
  @splitRule 26 67043836 6 10 4 4 [144, 65600, 12, 448, 56] 917504 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p162 (by decide) (by decide)) Certificate.c230

theorem c232 : goal 26 67044348 7 11 4 4 [131584, 144, 65600, 12, 3584, 448, 56] :=
  @pinRule 26 67044348 6 11 4 4 [131584, 144, 65600, 12, 3584, 448, 56] 9 rfl Certificate.c231

theorem c233 : goal 26 67045884 5 9 4 5 [144, 65600, 12, 448, 56] :=
  @splitRule 26 67045884 5 8 4 5 [144, 65600, 12, 448, 56] 260 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.p169 (by decide) (by decide)) Certificate.p170

theorem c234 : goal 26 67046396 6 10 4 5 [131584, 144, 65600, 12, 448, 56] :=
  @pairRule 26 67046396 5 9 4 5 [131584, 144, 65600, 12, 448, 56] 9 17 (by decide) rfl Certificate.c233

theorem c235 : goal 26 67047420 7 11 4 5 [3072, 131584, 144, 65600, 12, 3584, 448, 56] :=
  @pairRule 26 67047420 6 10 4 5 [3072, 131584, 144, 65600, 12, 3584, 448, 56] 10 11 (by decide) rfl Certificate.c234

theorem c236 : goal 26 67047420 7 12 4 5 [131584, 144, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 11 4 5 [131584, 144, 65600, 12, 3584, 448, 56] 3072 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c232 (by decide) (by decide)) Certificate.c235

theorem c237 : goal 26 67047420 7 13 4 5 [144, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 12 4 5 [144, 65600, 12, 3584, 448, 56] 131584 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c228 (by decide) (by decide)) Certificate.c236

theorem c238 : goal 26 67047420 7 14 4 5 [65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 13 4 5 [65600, 12, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c224 (by decide) (by decide)) Certificate.c237

theorem c239 : goal 26 67047420 7 15 4 5 [12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 14 4 5 [12, 3584, 448, 56] 65600 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c219 (by decide) (by decide)) Certificate.c238

theorem c240 : goal 26 67047420 7 16 4 5 [3584, 448, 56] :=
  @splitRule 26 67047420 7 15 4 5 [3584, 448, 56] 12 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c214 (by decide) (by decide)) Certificate.c239

theorem c241 : goal 26 67047422 8 17 4 5 [3584, 448, 56, 7] :=
  @pairRule 26 67047422 7 16 4 5 [3584, 448, 56, 7] 1 2 (by decide) rfl Certificate.c240

theorem c242 : goal 26 67014407 6 10 2 5 [1028, 131584, 258, 32769, 3584, 7] :=
  @splitRule 26 67014407 6 9 2 5 [1028, 131584, 258, 32769, 3584, 7] 256 (by decide +kernel) Certificate.p174 (expand (k' := 2) (w' := 5) Certificate.p175 (by decide) (by decide))

theorem c243 : goal 26 67014407 6 11 3 5 [131584, 258, 32769, 3584, 7] :=
  @splitRule 26 67014407 6 10 3 5 [131584, 258, 32769, 3584, 7] 1028 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p173 (by decide) (by decide)) (expand (k' := 3) (w' := 5) Certificate.c242 (by decide) (by decide))

theorem c244 : goal 26 67014407 6 12 3 5 [258, 32769, 3584, 7] :=
  @splitRule 26 67014407 6 11 3 5 [258, 32769, 3584, 7] 131584 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p172 (by decide) (by decide)) Certificate.c243

theorem c245 : goal 26 67014407 6 13 3 5 [32769, 3584, 7] :=
  @splitRule 26 67014407 6 12 3 5 [32769, 3584, 7] 258 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p171 (by decide) (by decide)) Certificate.c244

theorem c246 : goal 26 67014535 7 14 3 5 [32769, 3584, 448, 7] :=
  @pairRule 26 67014535 6 13 3 5 [32769, 3584, 448, 7] 7 8 (by decide) rfl Certificate.c245

theorem c247 : goal 26 67014501 7 9 2 4 [557056, 1056, 262656, 131076, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014501 7 8 2 4 [557056, 1056, 262656, 131076, 96, 32769, 3584, 448, 7] 2304 (by decide +kernel) Certificate.p180 Certificate.p181

theorem c248 : goal 26 67014501 7 10 2 4 [1056, 262656, 131076, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014501 7 9 2 4 [1056, 262656, 131076, 96, 32769, 3584, 448, 7] 557056 (by decide +kernel) Certificate.p179 Certificate.c247

theorem c249 : goal 26 67014501 7 11 3 4 [262656, 131076, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014501 7 10 3 4 [262656, 131076, 96, 32769, 3584, 448, 7] 1056 (by decide +kernel) Certificate.p178 (expand (k' := 3) (w' := 4) Certificate.c248 (by decide) (by decide))

theorem c250 : goal 26 67014501 7 12 3 4 [131076, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014501 7 11 3 4 [131076, 96, 32769, 3584, 448, 7] 262656 (by decide +kernel) Certificate.p177 Certificate.c249

theorem c251 : goal 26 67014501 7 13 3 4 [96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014501 7 12 3 4 [96, 32769, 3584, 448, 7] 131076 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p176 (by decide) (by decide)) Certificate.c250

theorem c252 : goal 26 66882023 6 9 3 4 [2052, 788480, 130, 96, 32769, 448, 7] :=
  @splitRule 26 66882023 6 8 3 4 [2052, 788480, 130, 96, 32769, 448, 7] 288 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p184 (by decide) (by decide)) (expand (k' := 3) (w' := 4) Certificate.p185 (by decide) (by decide))

theorem c253 : goal 26 66882023 6 10 3 4 [788480, 130, 96, 32769, 448, 7] :=
  @splitRule 26 66882023 6 9 3 4 [788480, 130, 96, 32769, 448, 7] 2052 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p183 (by decide) (by decide)) Certificate.c252

theorem c254 : goal 26 66882023 6 11 4 4 [130, 96, 32769, 448, 7] :=
  @splitRule 26 66882023 6 10 4 4 [130, 96, 32769, 448, 7] 788480 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p182 (by decide) (by decide)) Certificate.c253

theorem c255 : goal 26 66883047 7 12 4 4 [130, 96, 32769, 3584, 448, 7] :=
  @pairRule 26 66883047 6 11 4 4 [130, 96, 32769, 3584, 448, 7] 10 11 (by decide) rfl Certificate.c254

theorem c256 : goal 26 67011047 6 9 3 4 [131076, 917504, 130, 96, 32769, 448, 7] :=
  @splitRule 26 67011047 6 8 3 4 [131076, 917504, 130, 96, 32769, 448, 7] 288 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p187 (by decide) (by decide)) (expand (k' := 3) (w' := 4) Certificate.p188 (by decide) (by decide))

theorem c257 : goal 26 67011047 6 10 3 4 [917504, 130, 96, 32769, 448, 7] :=
  @splitRule 26 67011047 6 9 3 4 [917504, 130, 96, 32769, 448, 7] 131076 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p186 (by decide) (by decide)) Certificate.c256

theorem c258 : goal 26 67011047 6 11 4 4 [130, 96, 32769, 448, 7] :=
  @splitRule 26 67011047 6 10 4 4 [130, 96, 32769, 448, 7] 917504 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p182 (by decide) (by decide)) Certificate.c257

theorem c259 : goal 26 67011559 7 11 4 4 [131584, 130, 96, 32769, 3584, 448, 7] :=
  @pinRule 26 67011559 6 11 4 4 [131584, 130, 96, 32769, 3584, 448, 7] 9 rfl Certificate.c258

theorem c260 : goal 26 67013095 5 9 4 5 [130, 96, 32769, 448, 7] :=
  @splitRule 26 67013095 5 8 4 5 [130, 96, 32769, 448, 7] 36 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.p189 (by decide) (by decide)) Certificate.p190

theorem c261 : goal 26 67013607 6 10 4 5 [131584, 130, 96, 32769, 448, 7] :=
  @pairRule 26 67013607 5 9 4 5 [131584, 130, 96, 32769, 448, 7] 9 17 (by decide) rfl Certificate.c260

theorem c262 : goal 26 67014631 7 11 4 5 [3072, 131584, 130, 96, 32769, 3584, 448, 7] :=
  @pairRule 26 67014631 6 10 4 5 [3072, 131584, 130, 96, 32769, 3584, 448, 7] 10 11 (by decide) rfl Certificate.c261

theorem c263 : goal 26 67014631 7 12 4 5 [131584, 130, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 11 4 5 [131584, 130, 96, 32769, 3584, 448, 7] 3072 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c259 (by decide) (by decide)) Certificate.c262

theorem c264 : goal 26 67014631 7 13 4 5 [130, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 12 4 5 [130, 96, 32769, 3584, 448, 7] 131584 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c255 (by decide) (by decide)) Certificate.c263

theorem c265 : goal 26 67014631 7 14 4 5 [96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 13 4 5 [96, 32769, 3584, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c251 (by decide) (by decide)) Certificate.c264

theorem c266 : goal 26 67014631 7 15 4 5 [32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 14 4 5 [32769, 3584, 448, 7] 96 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c246 (by decide) (by decide)) Certificate.c265

theorem c267 : goal 26 67014647 8 16 4 5 [32769, 3584, 448, 56, 7] :=
  @pairRule 26 67014647 7 15 4 5 [32769, 3584, 448, 56, 7] 4 5 (by decide) rfl Certificate.c266

theorem c268 : goal 26 66948909 7 9 2 4 [524544, 1056, 262656, 260, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948909 7 8 2 4 [524544, 1056, 262656, 260, 65544, 32769, 3584, 56, 7] 67584 (by decide +kernel) Certificate.p195 Certificate.p196

theorem c269 : goal 26 66948909 7 10 2 4 [1056, 262656, 260, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948909 7 9 2 4 [1056, 262656, 260, 65544, 32769, 3584, 56, 7] 524544 (by decide +kernel) Certificate.p194 Certificate.c268

theorem c270 : goal 26 66948909 7 11 3 4 [262656, 260, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948909 7 10 3 4 [262656, 260, 65544, 32769, 3584, 56, 7] 1056 (by decide +kernel) Certificate.p193 (expand (k' := 3) (w' := 4) Certificate.c269 (by decide) (by decide))

theorem c271 : goal 26 66948909 7 12 3 4 [260, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948909 7 11 3 4 [260, 65544, 32769, 3584, 56, 7] 262656 (by decide +kernel) Certificate.p192 Certificate.c270

theorem c272 : goal 26 66948909 7 13 3 4 [65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948909 7 12 3 4 [65544, 32769, 3584, 56, 7] 260 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p191 (by decide) (by decide)) Certificate.c271

theorem c273 : goal 26 66947135 6 9 3 4 [2052, 788480, 18, 65544, 32769, 56, 7] :=
  @splitRule 26 66947135 6 8 3 4 [2052, 788480, 18, 65544, 32769, 56, 7] 65568 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p199 (by decide) (by decide)) (expand (k' := 3) (w' := 4) Certificate.p200 (by decide) (by decide))

theorem c274 : goal 26 66947135 6 10 3 4 [788480, 18, 65544, 32769, 56, 7] :=
  @splitRule 26 66947135 6 9 3 4 [788480, 18, 65544, 32769, 56, 7] 2052 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p198 (by decide) (by decide)) Certificate.c273

theorem c275 : goal 26 66947135 6 11 4 4 [18, 65544, 32769, 56, 7] :=
  @splitRule 26 66947135 6 10 4 4 [18, 65544, 32769, 56, 7] 788480 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p197 (by decide) (by decide)) Certificate.c274

theorem c276 : goal 26 66948159 7 12 4 4 [18, 65544, 32769, 3584, 56, 7] :=
  @pairRule 26 66948159 6 11 4 4 [18, 65544, 32769, 3584, 56, 7] 10 11 (by decide) rfl Certificate.c275

theorem c277 : goal 26 66947647 7 11 4 4 [768, 18, 65544, 32769, 3584, 56, 7] :=
  @pinRule 26 66947647 6 11 4 4 [768, 18, 65544, 32769, 3584, 56, 7] 9 rfl Certificate.c275

theorem c278 : goal 26 66948927 7 10 4 5 [32800, 1280, 768, 18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 9 4 5 [32800, 1280, 768, 18, 65544, 32769, 3584, 56, 7] 512 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.p202 (by decide) (by decide)) Certificate.p203

theorem c279 : goal 26 66948927 7 11 4 5 [1280, 768, 18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 10 4 5 [1280, 768, 18, 65544, 32769, 3584, 56, 7] 32800 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.p201 (by decide) (by decide)) Certificate.c278

theorem c280 : goal 26 66948927 7 12 4 5 [768, 18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 11 4 5 [768, 18, 65544, 32769, 3584, 56, 7] 1280 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c277 (by decide) (by decide)) Certificate.c279

theorem c281 : goal 26 66948927 7 13 4 5 [18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 12 4 5 [18, 65544, 32769, 3584, 56, 7] 768 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c276 (by decide) (by decide)) Certificate.c280

theorem c282 : goal 26 66948927 7 14 4 5 [65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 13 4 5 [65544, 32769, 3584, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c272 (by decide) (by decide)) Certificate.c281

theorem c283 : goal 26 66949055 8 15 4 5 [65544, 32769, 3584, 448, 56, 7] :=
  @pairRule 26 66949055 7 14 4 5 [65544, 32769, 3584, 448, 56, 7] 7 8 (by decide) rfl Certificate.c282

theorem c284 : goal 26 66781694 6 9 2 4 [34, 524294, 144, 131136, 65544, 448, 56] :=
  @splitRule 26 66781694 6 8 2 4 [34, 524294, 144, 131136, 65544, 448, 56] 36 (by decide +kernel) Certificate.p207 Certificate.p208

theorem c285 : goal 26 66781694 6 10 2 4 [524294, 144, 131136, 65544, 448, 56] :=
  @splitRule 26 66781694 6 9 2 4 [524294, 144, 131136, 65544, 448, 56] 34 (by decide +kernel) Certificate.p206 Certificate.c284

theorem c286 : goal 26 66781694 6 11 3 4 [144, 131136, 65544, 448, 56] :=
  @splitRule 26 66781694 6 10 3 4 [144, 131136, 65544, 448, 56] 524294 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p205 (by decide) (by decide)) Certificate.c285

theorem c287 : goal 26 66781694 6 12 3 4 [131136, 65544, 448, 56] :=
  @splitRule 26 66781694 6 11 3 4 [131136, 65544, 448, 56] 144 (by decide +kernel) Certificate.p204 Certificate.c286

theorem c288 : goal 26 66781695 7 12 3 4 [131136, 65544, 32769, 448, 56, 7] :=
  @pinRule 26 66781695 6 12 3 4 [131136, 65544, 32769, 448, 56, 7] 0 rfl Certificate.c287

theorem c289 : goal 26 66816493 7 9 2 4 [524292, 160, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816493 7 8 2 4 [524292, 160, 34816, 131136, 65544, 32769, 448, 56, 7] 65792 (by decide +kernel) Certificate.p211 Certificate.p212

theorem c290 : goal 26 66816493 7 10 2 4 [160, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816493 7 9 2 4 [160, 34816, 131136, 65544, 32769, 448, 56, 7] 524292 (by decide +kernel) Certificate.p210 Certificate.c289

theorem c291 : goal 26 66816493 7 11 3 4 [34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816493 7 10 3 4 [34816, 131136, 65544, 32769, 448, 56, 7] 160 (by decide +kernel) Certificate.p209 (expand (k' := 3) (w' := 4) Certificate.c290 (by decide) (by decide))

theorem c292 : goal 26 66781567 6 9 3 4 [257, 18, 131136, 65544, 448, 56, 7] :=
  @splitRule 26 66781567 6 8 3 4 [257, 18, 131136, 65544, 448, 56, 7] 65568 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p214 (by decide) (by decide)) Certificate.p215

theorem c293 : goal 26 66781567 6 10 3 4 [18, 131136, 65544, 448, 56, 7] :=
  @splitRule 26 66781567 6 9 3 4 [18, 131136, 65544, 448, 56, 7] 257 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p213 (by decide) (by decide)) Certificate.c292

theorem c294 : goal 26 66814335 7 10 3 4 [18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @pinRule 26 66814335 6 10 3 4 [18, 34816, 131136, 65544, 32769, 448, 56, 7] 15 rfl Certificate.c293

theorem c295 : goal 26 66685343 6 9 3 4 [2176, 18, 34816, 65544, 32769, 56, 7] :=
  @splitRule 26 66685343 6 8 3 4 [2176, 18, 34816, 65544, 32769, 56, 7] 384 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p216 (by decide) (by decide)) Certificate.p217

theorem c296 : goal 26 66685407 7 9 3 4 [2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @pinRule 26 66685407 6 9 3 4 [2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 6 rfl Certificate.c295

theorem c297 : goal 26 66816511 7 8 3 5 [65540, 131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 7 3 5 [65540, 131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 524289 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p219 (by decide) (by decide)) Certificate.p220

theorem c298 : goal 26 66816511 7 9 3 5 [131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 8 3 5 [131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p218 (by decide) (by decide)) Certificate.c297

theorem c299 : goal 26 66816511 7 10 3 5 [2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 9 3 5 [2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 131104 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c296 (by decide) (by decide)) Certificate.c298

theorem c300 : goal 26 66816511 7 11 3 5 [18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 10 3 5 [18, 34816, 131136, 65544, 32769, 448, 56, 7] 2176 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c294 (by decide) (by decide)) Certificate.c299

theorem c301 : goal 26 66816511 7 12 3 5 [34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 11 3 5 [34816, 131136, 65544, 32769, 448, 56, 7] 18 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c291 (by decide) (by decide)) Certificate.c300

theorem c302 : goal 26 66816511 7 13 3 5 [131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 12 3 5 [131136, 65544, 32769, 448, 56, 7] 34816 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c288 (by decide) (by decide)) Certificate.c301

theorem c303 : goal 26 66817535 8 14 3 5 [131136, 65544, 32769, 3584, 448, 56, 7] :=
  @pairRule 26 66817535 7 13 3 5 [131136, 65544, 32769, 3584, 448, 56, 7] 10 11 (by decide) rfl Certificate.c302

theorem c304 : goal 26 66981872 6 9 2 4 [272, 524336, 1152, 262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 8 2 4 [272, 524336, 1152, 262656, 131136, 3584, 448] 288 (by decide +kernel) Certificate.p224 Certificate.p225

theorem c305 : goal 26 66981872 6 10 2 4 [524336, 1152, 262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 9 2 4 [524336, 1152, 262656, 131136, 3584, 448] 272 (by decide +kernel) Certificate.p223 Certificate.c304

theorem c306 : goal 26 66981872 6 11 3 4 [1152, 262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 10 3 4 [1152, 262656, 131136, 3584, 448] 524336 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p222 (by decide) (by decide)) Certificate.c305

theorem c307 : goal 26 66981872 6 12 3 4 [262656, 131136, 3584, 448] :=
  @splitRule 26 66981872 6 11 3 4 [262656, 131136, 3584, 448] 1152 (by decide +kernel) Certificate.p221 Certificate.c306

theorem c308 : goal 26 66981880 7 12 3 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66981880 6 12 3 4 [262656, 131136, 65544, 3584, 448, 56] 3 rfl Certificate.c307

theorem c309 : goal 26 67080040 7 9 2 4 [524320, 1280, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080040 7 8 2 4 [524320, 1280, 98304, 262656, 131136, 65544, 3584, 448, 56] 133120 (by decide +kernel) Certificate.p228 Certificate.p229

theorem c310 : goal 26 67080040 7 10 2 4 [1280, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080040 7 9 2 4 [1280, 98304, 262656, 131136, 65544, 3584, 448, 56] 524320 (by decide +kernel) Certificate.p227 Certificate.c309

theorem c311 : goal 26 67080040 7 11 3 4 [98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080040 7 10 3 4 [98304, 262656, 131136, 65544, 3584, 448, 56] 1280 (by decide +kernel) Certificate.p226 (expand (k' := 3) (w' := 4) Certificate.c310 (by decide) (by decide))

theorem c312 : goal 26 66980856 6 9 3 4 [2056, 144, 262656, 131136, 3584, 448, 56] :=
  @splitRule 26 66980856 6 8 3 4 [2056, 144, 262656, 131136, 3584, 448, 56] 131328 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p231 (by decide) (by decide)) Certificate.p232

theorem c313 : goal 26 66980856 6 10 3 4 [144, 262656, 131136, 3584, 448, 56] :=
  @splitRule 26 66980856 6 9 3 4 [144, 262656, 131136, 3584, 448, 56] 2056 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p230 (by decide) (by decide)) Certificate.c312

theorem c314 : goal 26 67046392 7 10 3 4 [144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 67046392 6 10 3 4 [144, 98304, 262656, 131136, 65544, 3584, 448, 56] 16 rfl Certificate.c313

theorem c315 : goal 26 66817272 6 9 3 4 [33792, 144, 98304, 131136, 65544, 448, 56] :=
  @splitRule 26 66817272 6 8 3 4 [33792, 144, 98304, 131136, 65544, 448, 56] 3072 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p233 (by decide) (by decide)) Certificate.p234

theorem c316 : goal 26 66817784 7 9 3 4 [33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66817784 6 9 3 4 [33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 9 rfl Certificate.c315

theorem c317 : goal 26 67080184 7 8 3 5 [131104, 262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 7 3 5 [131104, 262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 524296 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p236 (by decide) (by decide)) Certificate.p237

theorem c318 : goal 26 67080184 7 9 3 5 [262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 8 3 5 [262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 131104 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.p235 (by decide) (by decide)) Certificate.c317

theorem c319 : goal 26 67080184 7 10 3 5 [33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 9 3 5 [33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 262400 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c316 (by decide) (by decide)) Certificate.c318

theorem c320 : goal 26 67080184 7 11 3 5 [144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 10 3 5 [144, 98304, 262656, 131136, 65544, 3584, 448, 56] 33792 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c314 (by decide) (by decide)) Certificate.c319

theorem c321 : goal 26 67080184 7 12 3 5 [98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 11 3 5 [98304, 262656, 131136, 65544, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c311 (by decide) (by decide)) Certificate.c320

theorem c322 : goal 26 67080184 7 13 3 5 [262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 12 3 5 [262656, 131136, 65544, 3584, 448, 56] 98304 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c308 (by decide) (by decide)) Certificate.c321

theorem c323 : goal 26 67080185 8 13 3 5 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] :=
  @pinRule 26 67080185 7 13 3 5 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] 0 rfl Certificate.c322

theorem c324 : goal 26 67014516 5 9 3 4 [276, 262656, 131136, 3584, 448] :=
  @splitRule 26 67014516 5 8 3 4 [276, 262656, 131136, 3584, 448] 558112 (by decide +kernel) Certificate.p239 Certificate.p240

theorem c325 : goal 26 67014516 5 10 4 5 [262656, 131136, 3584, 448] :=
  @splitRule 26 67014516 5 9 4 5 [262656, 131136, 3584, 448] 276 (by decide +kernel) Certificate.p238 (expand (k' := 3) (w' := 5) Certificate.c324 (by decide) (by decide))

theorem c326 : goal 26 67014524 6 10 4 5 [262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 67014524 5 10 4 5 [262656, 131136, 65544, 3584, 448, 56] 3 rfl Certificate.c325

theorem c327 : goal 26 66948028 5 9 4 5 [65664, 262656, 65544, 3584, 56] :=
  @splitRule 26 66948028 5 8 4 5 [65664, 262656, 65544, 3584, 56] 2064 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.p241 (by decide) (by decide)) Certificate.p242

theorem c328 : goal 26 66948092 6 9 4 5 [65664, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66948092 5 9 4 5 [65664, 262656, 131136, 65544, 3584, 448, 56] 6 rfl Certificate.c327

theorem c329 : goal 26 67080188 6 10 4 5 [65664, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080188 6 9 4 5 [65664, 262656, 131136, 65544, 3584, 448, 56] 132096 (by decide +kernel) Certificate.c328 Certificate.p243

theorem c330 : goal 26 67080188 6 11 4 5 [262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080188 6 10 4 5 [262656, 131136, 65544, 3584, 448, 56] 65664 (by decide +kernel) Certificate.c326 Certificate.c329

theorem c331 : goal 26 67080189 7 12 4 5 [262656, 131136, 65544, 32769, 3584, 448, 56] :=
  @pairRule 26 67080189 6 11 4 5 [262656, 131136, 65544, 32769, 3584, 448, 56] 0 15 (by decide) rfl Certificate.c330

theorem c332 : goal 26 67080191 8 13 4 5 [6, 262656, 131136, 65544, 32769, 3584, 448, 56, 7] :=
  @pairRule 26 67080191 7 12 4 5 [6, 262656, 131136, 65544, 32769, 3584, 448, 56, 7] 1 2 (by decide) rfl Certificate.c331

theorem c333 : goal 26 67080191 8 14 4 5 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 13 4 5 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c323 (by decide) (by decide)) Certificate.c332

theorem c334 : goal 26 67080191 8 15 4 5 [131136, 65544, 32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 14 4 5 [131136, 65544, 32769, 3584, 448, 56, 7] 262656 (by decide +kernel) (expand (k' := 4) (w' := 5) Certificate.c303 (by decide) (by decide)) Certificate.c333

theorem c335 : goal 26 67080191 8 16 4 5 [65544, 32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 15 4 5 [65544, 32769, 3584, 448, 56, 7] 131136 (by decide +kernel) Certificate.c283 Certificate.c334

theorem c336 : goal 26 67080191 8 17 4 5 [32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 16 4 5 [32769, 3584, 448, 56, 7] 65544 (by decide +kernel) Certificate.c267 Certificate.c335

theorem c337 : goal 26 67080191 8 18 4 5 [3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 17 4 5 [3584, 448, 56, 7] 32769 (by decide +kernel) Certificate.c241 Certificate.c336

theorem c338 : goal 26 66092992 5 11 2 4 [28672, 3584, 448] :=
  @splitRule 26 66092992 5 10 2 4 [28672, 3584, 448] 1048640 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p245 (by decide) (by decide)) Certificate.p246

theorem c339 : goal 26 66093024 6 12 2 4 [1048608, 28672, 3584, 448] :=
  @pairRule 26 66093024 5 11 2 4 [1048608, 28672, 3584, 448] 5 20 (by decide) rfl Certificate.c338

theorem c340 : goal 26 66093024 6 13 2 4 [28672, 3584, 448] :=
  @splitRule 26 66093024 6 12 2 4 [28672, 3584, 448] 1048608 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p244 (by decide) (by decide)) Certificate.c339

theorem c341 : goal 26 66093040 7 14 2 4 [28672, 3584, 448, 56] :=
  @pairRule 26 66093040 6 13 2 4 [28672, 3584, 448, 56] 4 5 (by decide) rfl Certificate.c340

theorem c342 : goal 26 65044460 7 11 1 3 [4194368, 2097156, 12, 28672, 3584, 448, 56] :=
  @splitRule 26 65044460 7 10 1 3 [4194368, 2097156, 12, 28672, 3584, 448, 56] 8389120 (by decide +kernel) Certificate.p249 Certificate.p250

theorem c343 : goal 26 65044460 7 12 1 3 [2097156, 12, 28672, 3584, 448, 56] :=
  @splitRule 26 65044460 7 11 1 3 [2097156, 12, 28672, 3584, 448, 56] 4194368 (by decide +kernel) Certificate.p248 Certificate.c342

theorem c344 : goal 26 65044460 7 13 1 4 [12, 28672, 3584, 448, 56] :=
  @splitRule 26 65044460 7 12 1 4 [12, 28672, 3584, 448, 56] 2097156 (by decide +kernel) Certificate.p247 (expand (k' := 1) (w' := 4) Certificate.c343 (by decide) (by decide))

theorem c345 : goal 26 51412984 6 11 1 4 [1048592, 28672, 3584, 448, 56] :=
  @splitRule 26 51412984 6 10 1 4 [1048592, 28672, 3584, 448, 56] 1048576 (by decide +kernel) Certificate.p252 (expand (k' := 1) (w' := 4) Certificate.p253 (by decide) (by decide))

theorem c346 : goal 26 51412988 7 11 1 4 [4, 1048592, 12, 28672, 3584, 448, 56] :=
  @pinRule 26 51412988 6 11 1 4 [4, 1048592, 12, 28672, 3584, 448, 56] 2 rfl Certificate.c345

theorem c347 : goal 26 51412988 7 12 1 4 [1048592, 12, 28672, 3584, 448, 56] :=
  @splitRule 26 51412988 7 11 1 4 [1048592, 12, 28672, 3584, 448, 56] 4 (by decide +kernel) Certificate.p251 Certificate.c346

theorem c348 : goal 26 66093052 7 11 1 3 [36, 14680064, 1048592, 12, 28672, 3584, 448, 56] :=
  @splitRule 26 66093052 7 10 1 3 [36, 14680064, 1048592, 12, 28672, 3584, 448, 56] 40 (by decide +kernel) Certificate.p255 Certificate.p256

theorem c349 : goal 26 66093052 7 12 1 3 [14680064, 1048592, 12, 28672, 3584, 448, 56] :=
  @splitRule 26 66093052 7 11 1 3 [14680064, 1048592, 12, 28672, 3584, 448, 56] 36 (by decide +kernel) Certificate.p254 Certificate.c348

theorem c350 : goal 26 66093052 7 13 2 4 [1048592, 12, 28672, 3584, 448, 56] :=
  @splitRule 26 66093052 7 12 2 4 [1048592, 12, 28672, 3584, 448, 56] 14680064 (by decide +kernel) Certificate.c347 (expand (k' := 1) (w' := 4) Certificate.c349 (by decide) (by decide))

theorem c351 : goal 26 66093052 7 14 2 4 [12, 28672, 3584, 448, 56] :=
  @splitRule 26 66093052 7 13 2 4 [12, 28672, 3584, 448, 56] 1048592 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c344 (by decide) (by decide)) Certificate.c350

theorem c352 : goal 26 66093052 7 15 2 4 [28672, 3584, 448, 56] :=
  @splitRule 26 66093052 7 14 2 4 [28672, 3584, 448, 56] 12 (by decide +kernel) Certificate.c341 Certificate.c351

theorem c353 : goal 26 66093054 8 16 2 4 [28672, 3584, 448, 56, 7] :=
  @pairRule 26 66093054 7 15 2 4 [28672, 3584, 448, 56, 7] 1 2 (by decide) rfl Certificate.c352

theorem c354 : goal 26 63471589 7 11 1 3 [4194368, 36, 524289, 28672, 3584, 448, 7] :=
  @splitRule 26 63471589 7 10 1 3 [4194368, 36, 524289, 28672, 3584, 448, 7] 8389120 (by decide +kernel) Certificate.p259 Certificate.p260

theorem c355 : goal 26 63471589 7 12 1 3 [36, 524289, 28672, 3584, 448, 7] :=
  @splitRule 26 63471589 7 11 1 3 [36, 524289, 28672, 3584, 448, 7] 4194368 (by decide +kernel) Certificate.p258 Certificate.c354

theorem c356 : goal 26 63471589 7 13 1 4 [524289, 28672, 3584, 448, 7] :=
  @splitRule 26 63471589 7 12 1 4 [524289, 28672, 3584, 448, 7] 36 (by decide +kernel) Certificate.p257 (expand (k' := 1) (w' := 4) Certificate.c355 (by decide) (by decide))

theorem c357 : goal 26 63471605 8 14 1 4 [524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 63471605 7 13 1 4 [524289, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl Certificate.c356

theorem c358 : goal 26 61374269 7 9 1 4 [20, 8392704, 768, 2097160, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 61374269 7 8 1 4 [20, 8392704, 768, 2097160, 524289, 28672, 3584, 56, 7] 524320 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p264 (by decide) (by decide)) Certificate.p265

theorem c359 : goal 26 61374269 7 10 1 4 [8392704, 768, 2097160, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 61374269 7 9 1 4 [8392704, 768, 2097160, 524289, 28672, 3584, 56, 7] 20 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p263 (by decide) (by decide)) Certificate.c358

theorem c360 : goal 26 61374269 7 11 1 4 [768, 2097160, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 61374269 7 10 1 4 [768, 2097160, 524289, 28672, 3584, 56, 7] 8392704 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p262 (by decide) (by decide)) Certificate.c359

theorem c361 : goal 26 61374269 7 12 1 4 [2097160, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 61374269 7 11 1 4 [2097160, 524289, 28672, 3584, 56, 7] 768 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p261 (by decide) (by decide)) Certificate.c360

theorem c362 : goal 26 61374397 8 13 1 4 [2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 61374397 7 12 1 4 [2097160, 524289, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl Certificate.c361

theorem c363 : goal 26 57178621 7 9 1 4 [20, 6144, 4194368, 2097160, 524289, 28672, 448, 56, 7] :=
  @splitRule 26 57178621 7 8 1 4 [20, 6144, 4194368, 2097160, 524289, 28672, 448, 56, 7] 524320 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p268 (by decide) (by decide)) Certificate.p269

theorem c364 : goal 26 57178621 7 10 1 4 [6144, 4194368, 2097160, 524289, 28672, 448, 56, 7] :=
  @splitRule 26 57178621 7 9 1 4 [6144, 4194368, 2097160, 524289, 28672, 448, 56, 7] 20 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p267 (by decide) (by decide)) Certificate.c363

theorem c365 : goal 26 57178621 7 11 1 4 [4194368, 2097160, 524289, 28672, 448, 56, 7] :=
  @splitRule 26 57178621 7 10 1 4 [4194368, 2097160, 524289, 28672, 448, 56, 7] 6144 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p266 (by decide) (by decide)) Certificate.c364

theorem c366 : goal 26 57179645 8 12 1 4 [4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 57179645 7 11 1 4 [4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl Certificate.c365

theorem c367 : goal 26 65568744 7 9 1 4 [160, 528384, 8389120, 4194368, 2097160, 28672, 3584, 448, 56] :=
  @splitRule 26 65568744 7 8 1 4 [160, 528384, 8389120, 4194368, 2097160, 28672, 3584, 448, 56] 2097408 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p272 (by decide) (by decide)) Certificate.p273

theorem c368 : goal 26 65568744 7 10 1 4 [528384, 8389120, 4194368, 2097160, 28672, 3584, 448, 56] :=
  @splitRule 26 65568744 7 9 1 4 [528384, 8389120, 4194368, 2097160, 28672, 3584, 448, 56] 160 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p271 (by decide) (by decide)) Certificate.c367

theorem c369 : goal 26 65568744 7 11 1 4 [8389120, 4194368, 2097160, 28672, 3584, 448, 56] :=
  @splitRule 26 65568744 7 10 1 4 [8389120, 4194368, 2097160, 28672, 3584, 448, 56] 528384 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p270 (by decide) (by decide)) Certificate.c368

theorem c370 : goal 26 65568745 8 11 1 4 [8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 65568745 7 11 1 4 [8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 0 rfl Certificate.c369

theorem c371 : goal 26 65556445 7 9 1 3 [20, 8389120, 4194368, 2097160, 524289, 3584, 448, 56, 7] :=
  @splitRule 26 65556445 7 8 1 3 [20, 8389120, 4194368, 2097160, 524289, 3584, 448, 56, 7] 4195328 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p274 (by decide) (by decide)) Certificate.p275

theorem c372 : goal 26 65564637 8 10 1 3 [20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 65564637 7 9 1 3 [20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl Certificate.c371

theorem c373 : goal 26 65568765 8 9 1 3 [524416, 4128, 20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 8 1 3 [524416, 4128, 20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 1152 (by decide +kernel) Certificate.p277 Certificate.p278

theorem c374 : goal 26 65568765 8 10 2 3 [4128, 20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 9 2 3 [4128, 20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 524416 (by decide +kernel) Certificate.p276 (expand (k' := 2) (w' := 3) Certificate.c373 (by decide) (by decide))

theorem c375 : goal 26 65568765 8 11 2 3 [20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 10 2 3 [20, 8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 4128 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.c372 (by decide) (by decide)) Certificate.c374

theorem c376 : goal 26 65568765 8 12 2 4 [8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 11 2 4 [8389120, 4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 20 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c370 (by decide) (by decide)) (expand (k' := 2) (w' := 4) Certificate.c375 (by decide) (by decide))

theorem c377 : goal 26 65568765 8 13 2 4 [4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 12 2 4 [4194368, 2097160, 524289, 28672, 3584, 448, 56, 7] 8389120 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c366 (by decide) (by decide)) Certificate.c376

theorem c378 : goal 26 65568765 8 14 2 4 [2097160, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 13 2 4 [2097160, 524289, 28672, 3584, 448, 56, 7] 4194368 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c362 (by decide) (by decide)) Certificate.c377

theorem c379 : goal 26 65568765 8 15 2 4 [524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 65568765 8 14 2 4 [524289, 28672, 3584, 448, 56, 7] 2097160 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c357 (by decide) (by decide)) Certificate.c378

theorem c380 : goal 26 51412935 6 11 1 4 [1048578, 28672, 3584, 448, 7] :=
  @splitRule 26 51412935 6 10 1 4 [1048578, 28672, 3584, 448, 7] 1048576 (by decide +kernel) Certificate.p280 (expand (k' := 1) (w' := 4) Certificate.p281 (by decide) (by decide))

theorem c381 : goal 26 51937223 7 11 1 4 [524288, 1048578, 524289, 28672, 3584, 448, 7] :=
  @pinRule 26 51937223 6 11 1 4 [524288, 1048578, 524289, 28672, 3584, 448, 7] 19 rfl Certificate.c380

theorem c382 : goal 26 51937223 7 12 1 4 [1048578, 524289, 28672, 3584, 448, 7] :=
  @splitRule 26 51937223 7 11 1 4 [1048578, 524289, 28672, 3584, 448, 7] 524288 (by decide +kernel) Certificate.p279 Certificate.c381

theorem c383 : goal 26 64520167 7 11 1 3 [524292, 12582944, 1048578, 524289, 28672, 3584, 448, 7] :=
  @splitRule 26 64520167 7 10 1 3 [524292, 12582944, 1048578, 524289, 28672, 3584, 448, 7] 5 (by decide +kernel) Certificate.p283 Certificate.p284

theorem c384 : goal 26 64520167 7 12 1 3 [12582944, 1048578, 524289, 28672, 3584, 448, 7] :=
  @splitRule 26 64520167 7 11 1 3 [12582944, 1048578, 524289, 28672, 3584, 448, 7] 524292 (by decide +kernel) Certificate.p282 Certificate.c383

theorem c385 : goal 26 64520167 7 13 2 4 [1048578, 524289, 28672, 3584, 448, 7] :=
  @splitRule 26 64520167 7 12 2 4 [1048578, 524289, 28672, 3584, 448, 7] 12582944 (by decide +kernel) Certificate.c382 (expand (k' := 1) (w' := 4) Certificate.c384 (by decide) (by decide))

theorem c386 : goal 26 64520183 8 14 2 4 [1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 64520183 7 13 2 4 [1048578, 524289, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl Certificate.c385

theorem c387 : goal 26 66615355 6 10 2 3 [2097160, 1048578, 524289, 28672, 56, 7] :=
  @splitRule 26 66615355 6 9 2 3 [2097160, 1048578, 524289, 28672, 56, 7] 6144 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p285 (by decide) (by decide)) Certificate.p286

theorem c388 : goal 26 66616379 7 11 2 3 [2097160, 1048578, 524289, 28672, 3584, 56, 7] :=
  @pairRule 26 66616379 6 10 2 3 [2097160, 1048578, 524289, 28672, 3584, 56, 7] 10 11 (by decide) rfl Certificate.c387

theorem c389 : goal 26 66617147 7 10 2 3 [272, 768, 2097160, 1048578, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 66617147 7 9 2 3 [272, 768, 2097160, 1048578, 524289, 28672, 3584, 56, 7] 4194320 (by decide +kernel) (expand (k' := 2) (w' := 3) Certificate.p288 (by decide) (by decide)) Certificate.p289

theorem c390 : goal 26 66617147 7 11 2 4 [768, 2097160, 1048578, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 66617147 7 10 2 4 [768, 2097160, 1048578, 524289, 28672, 3584, 56, 7] 272 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p287 (by decide) (by decide)) (expand (k' := 2) (w' := 4) Certificate.c389 (by decide) (by decide))

theorem c391 : goal 26 66617147 7 12 2 4 [2097160, 1048578, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 66617147 7 11 2 4 [2097160, 1048578, 524289, 28672, 3584, 56, 7] 768 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c388 (by decide) (by decide)) Certificate.c390

theorem c392 : goal 26 66617275 8 13 2 4 [2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 66617275 7 12 2 4 [2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl Certificate.c391

theorem c393 : goal 26 66615791 7 11 1 5 [68, 2097160, 1048578, 524289, 28672, 448, 56, 7] :=
  @splitRule 26 66615791 7 10 1 5 [68, 2097160, 1048578, 524289, 28672, 448, 56, 7] 132 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.p290 (by decide) (by decide)) Certificate.p291

theorem c394 : goal 26 66616815 8 12 1 5 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 66616815 7 11 1 5 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl Certificate.c393

theorem c395 : goal 26 66604927 7 9 2 3 [540672, 528, 68, 2097160, 1048578, 524289, 3584, 448, 56, 7] :=
  @splitRule 26 66604927 7 8 2 3 [540672, 528, 68, 2097160, 1048578, 524289, 3584, 448, 56, 7] 1049600 (by decide +kernel) Certificate.p293 (expand (k' := 2) (w' := 3) Certificate.p294 (by decide) (by decide))

theorem c396 : goal 26 66604927 7 10 2 4 [528, 68, 2097160, 1048578, 524289, 3584, 448, 56, 7] :=
  @splitRule 26 66604927 7 9 2 4 [528, 68, 2097160, 1048578, 524289, 3584, 448, 56, 7] 540672 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p292 (by decide) (by decide)) (expand (k' := 2) (w' := 4) Certificate.c395 (by decide) (by decide))

theorem c397 : goal 26 66613119 8 11 2 4 [528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 66613119 7 10 2 4 [528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl Certificate.c396

theorem c398 : goal 26 66609083 7 10 2 3 [4224, 528, 2097160, 1048578, 524289, 28672, 3584, 56, 7] :=
  @splitRule 26 66609083 7 9 2 3 [4224, 528, 2097160, 1048578, 524289, 28672, 3584, 56, 7] 524320 (by decide +kernel) Certificate.p295 Certificate.p296

theorem c399 : goal 26 66609147 8 10 2 3 [4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 66609147 7 10 2 3 [4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 6 rfl Certificate.c398

theorem c400 : goal 26 66617343 8 9 2 5 [4718592, 8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 8 2 5 [4718592, 8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 1048577 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p298 (by decide) (by decide)) (expand (k' := 2) (w' := 5) Certificate.p299 (by decide) (by decide))

theorem c401 : goal 26 66617343 8 10 2 5 [8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 9 2 5 [8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 4718592 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p297 (by decide) (by decide)) Certificate.c400

theorem c402 : goal 26 66617343 8 11 2 5 [4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 10 2 5 [4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 8196 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c399 (by decide) (by decide)) Certificate.c401

theorem c403 : goal 26 66617343 8 12 2 5 [528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 11 2 5 [528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 4224 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c397 (by decide) (by decide)) Certificate.c402

theorem c404 : goal 26 66617343 8 13 2 5 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 12 2 5 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 528 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c394 (by decide) (by decide)) Certificate.c403

theorem c405 : goal 26 66617343 8 14 2 5 [2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 13 2 5 [2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 68 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c392 (by decide) (by decide)) Certificate.c404

theorem c406 : goal 26 66617343 8 15 2 5 [1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 14 2 5 [1048578, 524289, 28672, 3584, 448, 56, 7] 2097160 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c386 (by decide) (by decide)) Certificate.c405

theorem c407 : goal 26 66617343 8 16 2 5 [524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 15 2 5 [524289, 28672, 3584, 448, 56, 7] 1048578 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c379 (by decide) (by decide)) Certificate.c406

theorem c408 : goal 26 66617343 8 17 2 5 [28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 16 2 5 [28672, 3584, 448, 56, 7] 524289 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c353 (by decide) (by decide)) Certificate.c407

theorem c409 : goal 26 65535744 5 9 2 5 [2101248, 768, 491520, 28672, 3584] :=
  @splitRule 26 65535744 5 8 2 5 [2101248, 768, 491520, 28672, 3584] 12615680 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.p302 (by decide) (by decide)) Certificate.p303

theorem c410 : goal 26 65535744 5 10 2 5 [768, 491520, 28672, 3584] :=
  @splitRule 26 65535744 5 9 2 5 [768, 491520, 28672, 3584] 2101248 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p301 (by decide) (by decide)) Certificate.c409

theorem c411 : goal 26 65535744 5 11 2 5 [491520, 28672, 3584] :=
  @splitRule 26 65535744 5 10 2 5 [491520, 28672, 3584] 768 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p300 (by decide) (by decide)) Certificate.c410

theorem c412 : goal 26 65535872 6 12 2 5 [491520, 28672, 3584, 448] :=
  @pairRule 26 65535872 5 11 2 5 [491520, 28672, 3584, 448] 7 8 (by decide) rfl Certificate.c411

theorem c413 : goal 26 65503072 6 10 2 4 [2097664, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65503072 6 9 2 4 [2097664, 96, 491520, 28672, 3584, 448] 12583936 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p305 (by decide) (by decide)) Certificate.p306

theorem c414 : goal 26 65503072 6 11 2 4 [96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65503072 6 10 2 4 [96, 491520, 28672, 3584, 448] 2097664 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p304 (by decide) (by decide)) Certificate.c413

theorem c415 : goal 26 65534176 5 9 2 4 [32896, 96, 491520, 28672, 448] :=
  @splitRule 26 65534176 5 8 2 4 [32896, 96, 491520, 28672, 448] 2080 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p307 (by decide) (by decide)) Certificate.p308

theorem c416 : goal 26 65535200 6 10 2 4 [32896, 96, 491520, 28672, 3584, 448] :=
  @pairRule 26 65535200 5 9 2 4 [32896, 96, 491520, 28672, 3584, 448] 10 11 (by decide) rfl Certificate.c415

theorem c417 : goal 26 65535968 6 9 2 5 [69632, 768, 32896, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 8 2 5 [69632, 768, 32896, 96, 491520, 28672, 3584, 448] 131104 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p310 (by decide) (by decide)) Certificate.p311

theorem c418 : goal 26 65535968 6 10 2 5 [768, 32896, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 9 2 5 [768, 32896, 96, 491520, 28672, 3584, 448] 69632 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p309 (by decide) (by decide)) Certificate.c417

theorem c419 : goal 26 65535968 6 11 2 5 [32896, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 10 2 5 [32896, 96, 491520, 28672, 3584, 448] 768 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c416 (by decide) (by decide)) Certificate.c418

theorem c420 : goal 26 65535968 6 12 2 5 [96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 11 2 5 [96, 491520, 28672, 3584, 448] 32896 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.c414 (by decide) (by decide)) Certificate.c419

theorem c421 : goal 26 65535968 6 13 2 5 [491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 12 2 5 [491520, 28672, 3584, 448] 96 (by decide +kernel) Certificate.c412 Certificate.c420

theorem c422 : goal 26 65535984 7 14 2 5 [491520, 28672, 3584, 448, 56] :=
  @pairRule 26 65535984 6 13 2 5 [491520, 28672, 3584, 448, 56] 4 5 (by decide) rfl Certificate.c421

theorem c423 : goal 26 50822972 6 10 1 4 [768, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 50822972 6 9 1 4 [768, 12, 491520, 28672, 3584, 56] 20 (by decide +kernel) Certificate.p313 (expand (k' := 1) (w' := 4) Certificate.p314 (by decide) (by decide))

theorem c424 : goal 26 50822972 6 11 1 4 [12, 491520, 28672, 3584, 56] :=
  @splitRule 26 50822972 6 10 1 4 [12, 491520, 28672, 3584, 56] 768 (by decide +kernel) Certificate.p312 Certificate.c423

theorem c425 : goal 26 50823100 7 12 1 4 [12, 491520, 28672, 3584, 448, 56] :=
  @pairRule 26 50823100 6 11 1 4 [12, 491520, 28672, 3584, 448, 56] 7 8 (by decide) rfl Certificate.c424

theorem c426 : goal 26 42433020 6 10 1 3 [8388672, 12, 491520, 28672, 448, 56] :=
  @splitRule 26 42433020 6 9 1 3 [8388672, 12, 491520, 28672, 448, 56] 20 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p315 (by decide) (by decide)) Certificate.p316

theorem c427 : goal 26 42434044 7 11 1 3 [8388672, 12, 491520, 28672, 3584, 448, 56] :=
  @pairRule 26 42434044 6 10 1 3 [8388672, 12, 491520, 28672, 3584, 448, 56] 10 11 (by decide) rfl Certificate.c426

theorem c428 : goal 26 59211772 7 10 1 4 [4112, 16777728, 8388672, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 59211772 7 9 1 4 [4112, 16777728, 8388672, 12, 491520, 28672, 3584, 448, 56] 25165824 (by decide +kernel) Certificate.p318 Certificate.p319

theorem c429 : goal 26 59211772 7 11 1 4 [16777728, 8388672, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 59211772 7 10 1 4 [16777728, 8388672, 12, 491520, 28672, 3584, 448, 56] 4112 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p317 (by decide) (by decide)) Certificate.c428

theorem c430 : goal 26 59211772 7 12 1 4 [8388672, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 59211772 7 11 1 4 [8388672, 12, 491520, 28672, 3584, 448, 56] 16777728 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.c427 (by decide) (by decide)) Certificate.c429

theorem c431 : goal 26 59211772 7 13 1 4 [12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 59211772 7 12 1 4 [12, 491520, 28672, 3584, 448, 56] 8388672 (by decide +kernel) Certificate.c425 Certificate.c430

theorem c432 : goal 26 63438624 5 10 1 4 [6324224, 491520, 28672, 3584] :=
  @splitRule 26 63438624 5 9 1 4 [6324224, 491520, 28672, 3584] 544 (by decide +kernel) (expand (k' := 1) (w' := 4) Certificate.p320 (by decide) (by decide)) Certificate.p321

theorem c433 : goal 26 63438632 6 10 1 4 [6324224, 12, 491520, 28672, 3584, 56] :=
  @pinRule 26 63438632 5 10 1 4 [6324224, 12, 491520, 28672, 3584, 56] 3 rfl Certificate.c432

theorem c434 : goal 26 65535788 6 10 1 5 [2097156, 6324224, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 65535788 6 9 1 5 [2097156, 6324224, 12, 491520, 28672, 3584, 56] 33024 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.p322 (by decide) (by decide)) Certificate.p323

theorem c435 : goal 26 65535788 6 11 1 5 [6324224, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 65535788 6 10 1 5 [6324224, 12, 491520, 28672, 3584, 56] 2097156 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.c433 (by decide) (by decide)) Certificate.c434

theorem c436 : goal 26 65535916 7 12 1 5 [6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pairRule 26 65535916 6 11 1 5 [6324224, 12, 491520, 28672, 3584, 448, 56] 7 8 (by decide) rfl Certificate.c435

theorem c437 : goal 26 65534332 6 9 1 5 [69632, 80, 6324224, 12, 491520, 28672, 448, 56] :=
  @splitRule 26 65534332 6 8 1 5 [69632, 80, 6324224, 12, 491520, 28672, 448, 56] 2097156 (by decide +kernel) Certificate.p325 (expand (k' := 1) (w' := 5) Certificate.p326 (by decide) (by decide))

theorem c438 : goal 26 65534332 6 10 1 5 [80, 6324224, 12, 491520, 28672, 448, 56] :=
  @splitRule 26 65534332 6 9 1 5 [80, 6324224, 12, 491520, 28672, 448, 56] 69632 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.p324 (by decide) (by decide)) Certificate.c437

theorem c439 : goal 26 65535356 7 11 1 5 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pairRule 26 65535356 6 10 1 5 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] 10 11 (by decide) rfl Certificate.c438

theorem c440 : goal 26 65535660 6 10 1 5 [640, 6324224, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 65535660 6 9 1 5 [640, 6324224, 12, 491520, 28672, 3584, 56] 4100 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.p327 (by decide) (by decide)) Certificate.p328

theorem c441 : goal 26 65535724 7 10 1 5 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pinRule 26 65535724 6 10 1 5 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 6 rfl Certificate.c440

theorem c442 : goal 26 65535952 6 9 1 4 [272, 640, 80, 6324224, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535952 6 8 1 4 [272, 640, 80, 6324224, 491520, 28672, 3584, 448] 2101248 (by decide +kernel) Certificate.p329 Certificate.p330

theorem c443 : goal 26 65535960 7 9 1 4 [272, 640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pinRule 26 65535960 6 9 1 4 [272, 640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 3 rfl Certificate.c442

theorem c444 : goal 26 65535996 7 10 1 5 [272, 640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 9 1 5 [272, 640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 36 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.c443 (by decide) (by decide)) Certificate.p331

theorem c445 : goal 26 65535996 7 11 1 5 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 10 1 5 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 272 (by decide +kernel) Certificate.c441 Certificate.c444

theorem c446 : goal 26 65535996 7 12 1 5 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 11 1 5 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] 640 (by decide +kernel) Certificate.c439 Certificate.c445

theorem c447 : goal 26 65535996 7 13 1 5 [6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 12 1 5 [6324224, 12, 491520, 28672, 3584, 448, 56] 80 (by decide +kernel) Certificate.c436 Certificate.c446

theorem c448 : goal 26 65535996 7 14 2 5 [12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 13 2 5 [12, 491520, 28672, 3584, 448, 56] 6324224 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.c431 (by decide) (by decide)) Certificate.c447

theorem c449 : goal 26 65535996 7 15 2 5 [491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 14 2 5 [491520, 28672, 3584, 448, 56] 12 (by decide +kernel) Certificate.c422 Certificate.c448

theorem c450 : goal 26 65535998 8 16 2 5 [491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 65535998 7 15 2 5 [491520, 28672, 3584, 448, 56, 7] 1 2 (by decide) rfl Certificate.c449

theorem c451 : goal 26 60292613 6 9 1 3 [33792, 8389120, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 60292613 6 8 1 3 [33792, 8389120, 1572865, 491520, 28672, 3584, 7] 6144 (by decide +kernel) Certificate.p334 Certificate.p335

theorem c452 : goal 26 60292613 6 10 1 3 [8389120, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 60292613 6 9 1 3 [8389120, 1572865, 491520, 28672, 3584, 7] 33792 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p333 (by decide) (by decide)) Certificate.c451

theorem c453 : goal 26 60292613 6 11 1 3 [1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 60292613 6 10 1 3 [1572865, 491520, 28672, 3584, 7] 8389120 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p332 (by decide) (by decide)) Certificate.c452

theorem c454 : goal 26 66584357 6 9 1 5 [4352, 544, 6291744, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 8 1 5 [4352, 544, 6291744, 1572865, 491520, 28672, 3584, 7] 36 (by decide +kernel) Certificate.p338 Certificate.p339

theorem c455 : goal 26 66584357 6 10 1 5 [544, 6291744, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 9 1 5 [544, 6291744, 1572865, 491520, 28672, 3584, 7] 4352 (by decide +kernel) Certificate.p337 Certificate.c454

theorem c456 : goal 26 66584357 6 11 1 5 [6291744, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 10 1 5 [6291744, 1572865, 491520, 28672, 3584, 7] 544 (by decide +kernel) Certificate.p336 Certificate.c455

theorem c457 : goal 26 66584357 6 12 2 5 [1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 11 2 5 [1572865, 491520, 28672, 3584, 7] 6291744 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.c453 (by decide) (by decide)) Certificate.c456

theorem c458 : goal 26 66584485 7 13 2 5 [1572865, 491520, 28672, 3584, 448, 7] :=
  @pairRule 26 66584485 6 12 2 5 [1572865, 491520, 28672, 3584, 448, 7] 7 8 (by decide) rfl Certificate.c457

theorem c459 : goal 26 59768640 6 9 1 3 [33792, 8389120, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 59768640 6 8 1 3 [33792, 8389120, 524352, 491520, 28672, 3584, 448] 6144 (by decide +kernel) Certificate.p342 Certificate.p343

theorem c460 : goal 26 59768640 6 10 1 3 [8389120, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 59768640 6 9 1 3 [8389120, 524352, 491520, 28672, 3584, 448] 33792 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p341 (by decide) (by decide)) Certificate.c459

theorem c461 : goal 26 59768640 6 11 1 3 [524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 59768640 6 10 1 3 [524352, 491520, 28672, 3584, 448] 8389120 (by decide +kernel) (expand (k' := 1) (w' := 3) Certificate.p340 (by decide) (by decide)) Certificate.c460

theorem c462 : goal 26 67108704 6 9 1 5 [1052672, 544, 7340064, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 8 1 5 [1052672, 544, 7340064, 524352, 491520, 28672, 3584, 448] 288 (by decide +kernel) Certificate.p346 Certificate.p347

theorem c463 : goal 26 67108704 6 10 1 5 [544, 7340064, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 9 1 5 [544, 7340064, 524352, 491520, 28672, 3584, 448] 1052672 (by decide +kernel) Certificate.p345 Certificate.c462

theorem c464 : goal 26 67108704 6 11 1 5 [7340064, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 10 1 5 [7340064, 524352, 491520, 28672, 3584, 448] 544 (by decide +kernel) Certificate.p344 Certificate.c463

theorem c465 : goal 26 67108704 6 12 2 5 [524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 11 2 5 [524352, 491520, 28672, 3584, 448] 7340064 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.c461 (by decide) (by decide)) Certificate.c464

theorem c466 : goal 26 67108705 7 12 2 5 [524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67108705 6 12 2 5 [524352, 1572865, 491520, 28672, 3584, 448, 7] 0 rfl Certificate.c465

theorem c467 : goal 26 67107045 6 10 2 5 [132, 524352, 1572865, 491520, 28672, 448, 7] :=
  @splitRule 26 67107045 6 9 2 5 [132, 524352, 1572865, 491520, 28672, 448, 7] 1 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p348 (by decide) (by decide)) Certificate.p349

theorem c468 : goal 26 67108069 7 11 2 5 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pairRule 26 67108069 6 10 2 5 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 10 11 (by decide) rfl Certificate.c467

theorem c469 : goal 26 66584485 6 9 2 5 [1025, 768, 132, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 66584485 6 8 2 5 [1025, 768, 132, 491520, 28672, 3584, 448, 7] 512 (by decide +kernel) Certificate.p351 Certificate.p352

theorem c470 : goal 26 66584485 6 10 2 5 [768, 132, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 66584485 6 9 2 5 [768, 132, 491520, 28672, 3584, 448, 7] 1025 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p350 (by decide) (by decide)) Certificate.c469

theorem c471 : goal 26 67108773 7 10 2 5 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67108773 6 10 2 5 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 19 rfl Certificate.c470

theorem c472 : goal 26 67108773 6 10 2 5 [768, 132, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 67108773 6 9 2 5 [768, 132, 1572865, 491520, 28672, 3584, 7] 32896 (by decide +kernel) Certificate.p353 Certificate.p354

theorem c473 : goal 26 67108837 7 10 2 5 [64, 768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67108837 6 10 2 5 [64, 768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 6 rfl Certificate.c472

theorem c474 : goal 26 67108837 7 11 2 5 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 10 2 5 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 64 (by decide +kernel) Certificate.c471 Certificate.c473

theorem c475 : goal 26 67108837 7 12 2 5 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 11 2 5 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 768 (by decide +kernel) Certificate.c468 Certificate.c474

theorem c476 : goal 26 67108837 7 13 2 5 [524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 12 2 5 [524352, 1572865, 491520, 28672, 3584, 448, 7] 132 (by decide +kernel) Certificate.c466 Certificate.c475

theorem c477 : goal 26 67108837 7 14 2 5 [1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 13 2 5 [1572865, 491520, 28672, 3584, 448, 7] 524352 (by decide +kernel) Certificate.c458 Certificate.c476

theorem c478 : goal 26 67108853 8 15 2 5 [1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67108853 7 14 2 5 [1572865, 491520, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl Certificate.c477

theorem c479 : goal 26 67104771 5 10 1 5 [1572865, 491520, 28672, 7] :=
  @splitRule 26 67104771 5 9 1 5 [1572865, 491520, 28672, 7] 557056 (by decide +kernel) (expand (k' := 1) (w' := 5) Certificate.p355 (by decide) (by decide)) Certificate.p356

theorem c480 : goal 26 67104779 6 10 1 5 [10, 1572865, 491520, 28672, 56, 7] :=
  @pinRule 26 67104779 5 10 1 5 [10, 1572865, 491520, 28672, 56, 7] 3 rfl Certificate.c479

theorem c481 : goal 26 67107115 6 9 1 5 [4352, 2336, 10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 67107115 6 8 1 5 [4352, 2336, 10, 1572865, 491520, 28672, 56, 7] 8448 (by decide +kernel) Certificate.p358 Certificate.p359

theorem c482 : goal 26 67107115 6 10 1 5 [2336, 10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 67107115 6 9 1 5 [2336, 10, 1572865, 491520, 28672, 56, 7] 4352 (by decide +kernel) Certificate.p357 Certificate.c481

theorem c483 : goal 26 67107115 6 11 2 5 [10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 67107115 6 10 2 5 [10, 1572865, 491520, 28672, 56, 7] 2336 (by decide +kernel) Certificate.c480 Certificate.c482

theorem c484 : goal 26 67108139 7 12 2 5 [10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pairRule 26 67108139 6 11 2 5 [10, 1572865, 491520, 28672, 3584, 56, 7] 10 11 (by decide) rfl Certificate.c483

theorem c485 : goal 26 66538287 6 9 2 5 [516, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 66538287 6 8 2 5 [516, 10, 1572865, 491520, 3584, 56, 7] 2080 (by decide +kernel) Certificate.p360 Certificate.p361

theorem c486 : goal 26 66546479 7 10 2 5 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pairRule 26 66546479 6 9 2 5 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] 13 14 (by decide) rfl Certificate.c485

theorem c487 : goal 26 66546223 6 9 2 5 [516, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 66546223 6 8 2 5 [516, 10, 1572865, 491520, 3584, 56, 7] 2080 (by decide +kernel) Certificate.p362 Certificate.p363

theorem c488 : goal 26 66550319 7 9 2 5 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pinRule 26 66550319 6 9 2 5 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 12 rfl Certificate.c487

theorem c489 : goal 26 66551599 7 10 2 5 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 66551599 7 9 2 5 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 1280 (by decide +kernel) Certificate.c488 Certificate.p364

theorem c490 : goal 26 66551599 7 11 2 5 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 66551599 7 10 2 5 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] 5120 (by decide +kernel) Certificate.c486 Certificate.c489

theorem c491 : goal 26 67095343 6 9 2 5 [557056, 516, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 67095343 6 8 2 5 [557056, 516, 10, 1572865, 491520, 3584, 56, 7] 1048578 (by decide +kernel) Certificate.p365 Certificate.p366

theorem c492 : goal 26 67103535 7 10 2 5 [557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pairRule 26 67103535 6 9 2 5 [557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 13 14 (by decide) rfl Certificate.c491

theorem c493 : goal 26 67106606 7 9 2 5 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67106606 7 8 2 5 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 34 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p367 (by decide) (by decide)) Certificate.p368

theorem c494 : goal 26 67108655 7 8 2 5 [524290, 2049, 5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 7 2 5 [524290, 2049, 5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 260 (by decide +kernel) Certificate.p370 Certificate.p371

theorem c495 : goal 26 67108655 7 9 2 5 [2049, 5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 8 2 5 [2049, 5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 524290 (by decide +kernel) Certificate.p369 Certificate.c494

theorem c496 : goal 26 67108655 7 10 2 5 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 9 2 5 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 2049 (by decide +kernel) Certificate.c493 Certificate.c495

theorem c497 : goal 26 67108655 7 11 2 5 [557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 10 2 5 [557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 5120 (by decide +kernel) Certificate.c492 Certificate.c496

theorem c498 : goal 26 67108655 7 12 2 5 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 11 2 5 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] 557056 (by decide +kernel) Certificate.c490 Certificate.c497

theorem c499 : goal 26 67108655 7 13 2 5 [10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 12 2 5 [10, 1572865, 491520, 28672, 3584, 56, 7] 516 (by decide +kernel) Certificate.c484 Certificate.c498

theorem c500 : goal 26 67108783 8 14 2 5 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67108783 7 13 2 5 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl Certificate.c499

theorem c501 : goal 26 66570271 5 9 2 5 [10, 1572865, 491520, 56, 7] :=
  @splitRule 26 66570271 5 8 2 5 [10, 1572865, 491520, 56, 7] 32784 (by decide +kernel) Certificate.p372 Certificate.p373

theorem c502 : goal 26 66570335 6 9 2 5 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @pinRule 26 66570335 5 9 2 5 [80, 10, 1572865, 491520, 448, 56, 7] 6 rfl Certificate.c501

theorem c503 : goal 26 67094879 6 9 2 5 [524544, 80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67094879 6 8 2 5 [524544, 80, 10, 1572865, 491520, 448, 56, 7] 2049 (by decide +kernel) Certificate.p374 Certificate.p375

theorem c504 : goal 26 67094879 6 10 2 5 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67094879 6 9 2 5 [80, 10, 1572865, 491520, 448, 56, 7] 524544 (by decide +kernel) Certificate.c502 Certificate.c503

theorem c505 : goal 26 67103071 7 11 2 5 [80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @pairRule 26 67103071 6 10 2 5 [80, 10, 1572865, 491520, 28672, 448, 56, 7] 13 14 (by decide) rfl Certificate.c504

theorem c506 : goal 26 66578695 4 9 2 5 [1572865, 491520, 7] :=
  @splitRule 26 66578695 4 8 2 5 [1572865, 491520, 7] 1081344 (by decide +kernel) Certificate.p376 Certificate.p377

theorem c507 : goal 26 66582791 5 9 2 5 [4128, 1572865, 491520, 28672, 7] :=
  @pinRule 26 66582791 4 9 2 5 [4128, 1572865, 491520, 28672, 7] 12 rfl Certificate.c506

theorem c508 : goal 26 66582799 6 9 2 5 [4128, 10, 1572865, 491520, 28672, 56, 7] :=
  @pinRule 26 66582799 5 9 2 5 [4128, 10, 1572865, 491520, 28672, 56, 7] 3 rfl Certificate.c507

theorem c509 : goal 26 66582831 6 10 2 5 [4128, 10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 66582831 6 9 2 5 [4128, 10, 1572865, 491520, 28672, 56, 7] 32 (by decide +kernel) Certificate.c508 Certificate.p378

theorem c510 : goal 26 66582895 7 10 2 5 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @pinRule 26 66582895 6 10 2 5 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 6 rfl Certificate.c509

theorem c511 : goal 26 67099006 7 9 2 5 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67099006 7 8 2 5 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 36 (by decide +kernel) Certificate.p379 Certificate.p380

theorem c512 : goal 26 67107199 7 8 2 5 [40960, 8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 7 2 5 [40960, 8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 1048584 (by decide +kernel) Certificate.p382 Certificate.p383

theorem c513 : goal 26 67107199 7 9 2 5 [8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 8 2 5 [8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 40960 (by decide +kernel) Certificate.p381 Certificate.c512

theorem c514 : goal 26 67107199 7 10 2 5 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 9 2 5 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 8193 (by decide +kernel) Certificate.c511 Certificate.c513

theorem c515 : goal 26 67107199 7 11 2 5 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 10 2 5 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 524304 (by decide +kernel) Certificate.c510 Certificate.c514

theorem c516 : goal 26 67107199 7 12 2 5 [80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 11 2 5 [80, 10, 1572865, 491520, 28672, 448, 56, 7] 4128 (by decide +kernel) Certificate.c505 Certificate.c515

theorem c517 : goal 26 67108223 8 13 2 5 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67108223 7 12 2 5 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl Certificate.c516

theorem c518 : goal 26 67094821 4 9 2 5 [1572865, 491520, 7] :=
  @splitRule 26 67094821 4 8 2 5 [1572865, 491520, 7] 32772 (by decide +kernel) Certificate.p384 Certificate.p385

theorem c519 : goal 26 67095333 5 9 2 5 [640, 1572865, 491520, 3584, 7] :=
  @pinRule 26 67095333 4 9 2 5 [640, 1572865, 491520, 3584, 7] 9 rfl Certificate.c518

theorem c520 : goal 26 67095341 6 9 2 5 [640, 10, 1572865, 491520, 3584, 56, 7] :=
  @pinRule 26 67095341 5 9 2 5 [640, 10, 1572865, 491520, 3584, 56, 7] 3 rfl Certificate.c519

theorem c521 : goal 26 67095471 6 9 2 5 [130, 640, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 67095471 6 8 2 5 [130, 640, 10, 1572865, 491520, 3584, 56, 7] 557056 (by decide +kernel) Certificate.p386 Certificate.p387

theorem c522 : goal 26 67095471 6 10 2 5 [640, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 67095471 6 9 2 5 [640, 10, 1572865, 491520, 3584, 56, 7] 130 (by decide +kernel) Certificate.c520 Certificate.c521

theorem c523 : goal 26 67095535 7 10 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67095535 6 10 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 6 rfl Certificate.c522

theorem c524 : goal 26 67095535 6 9 2 5 [34816, 640, 10, 1572865, 491520, 3584, 448, 7] :=
  @splitRule 26 67095535 6 8 2 5 [34816, 640, 10, 1572865, 491520, 3584, 448, 7] 72 (by decide +kernel) Certificate.p389 Certificate.p390

theorem c525 : goal 26 67095535 6 10 2 5 [640, 10, 1572865, 491520, 3584, 448, 7] :=
  @splitRule 26 67095535 6 9 2 5 [640, 10, 1572865, 491520, 3584, 448, 7] 34816 (by decide +kernel) Certificate.p388 Certificate.c524

theorem c526 : goal 26 67095551 7 10 2 5 [16, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67095551 6 10 2 5 [16, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 4 rfl Certificate.c525

theorem c527 : goal 26 67095551 7 11 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67095551 7 10 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 16 (by decide +kernel) Certificate.c523 Certificate.c526

theorem c528 : goal 26 67103743 8 12 2 5 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67103743 7 11 2 5 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl Certificate.c527

theorem c529 : goal 26 66578459 5 9 2 5 [10, 1572865, 491520, 56, 7] :=
  @splitRule 26 66578459 5 8 2 5 [10, 1572865, 491520, 56, 7] 2050 (by decide +kernel) (expand (k' := 2) (w' := 5) Certificate.p391 (by decide) (by decide)) Certificate.p392

theorem c530 : goal 26 66578523 6 9 2 5 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @pinRule 26 66578523 5 9 2 5 [80, 10, 1572865, 491520, 448, 56, 7] 6 rfl Certificate.c529

theorem c531 : goal 26 67103067 6 9 2 5 [524544, 80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67103067 6 8 2 5 [524544, 80, 10, 1572865, 491520, 448, 56, 7] 1 (by decide +kernel) Certificate.p393 Certificate.p394

theorem c532 : goal 26 67103067 6 10 2 5 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67103067 6 9 2 5 [80, 10, 1572865, 491520, 448, 56, 7] 524544 (by decide +kernel) Certificate.c530 Certificate.c531

theorem c533 : goal 26 67103579 7 10 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67103579 6 10 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 9 rfl Certificate.c532

theorem c534 : goal 26 67103739 7 9 1 5 [24864, 160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67103739 7 8 1 5 [24864, 160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 2056 (by decide +kernel) Certificate.p396 Certificate.p397

theorem c535 : goal 26 67103739 7 10 2 5 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67103739 7 9 2 5 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 24864 (by decide +kernel) Certificate.p395 Certificate.c534

theorem c536 : goal 26 67103739 7 11 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67103739 7 10 2 5 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 160 (by decide +kernel) Certificate.c533 Certificate.c535

theorem c537 : goal 26 67107835 8 11 2 5 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 67107835 7 11 2 5 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 12 rfl Certificate.c536

theorem c538 : goal 26 67100581 6 9 2 5 [1028, 5120, 640, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 67100581 6 8 2 5 [1028, 5120, 640, 1572865, 491520, 28672, 3584, 7] 540672 (by decide +kernel) Certificate.p398 Certificate.p399

theorem c539 : goal 26 67100645 7 9 2 5 [1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67100645 6 9 2 5 [1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] 6 rfl Certificate.c538

theorem c540 : goal 26 67108853 7 8 2 5 [320, 8208, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108853 7 7 2 5 [320, 8208, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] 32784 (by decide +kernel) Certificate.p401 Certificate.p402

theorem c541 : goal 26 67108853 7 9 2 5 [8208, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108853 7 8 2 5 [8208, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] 320 (by decide +kernel) Certificate.p400 Certificate.c540

theorem c542 : goal 26 67108853 7 10 2 5 [1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108853 7 9 2 5 [1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] 8208 (by decide +kernel) Certificate.c539 Certificate.c541

theorem c543 : goal 26 67108861 8 10 2 5 [1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 67108861 7 10 2 5 [1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 3 rfl Certificate.c542

theorem c544 : goal 26 67108861 7 9 2 5 [4104, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 67108861 7 8 2 5 [4104, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 56] 68 (by decide +kernel) Certificate.p404 (expand (k' := 2) (w' := 5) Certificate.p405 (by decide) (by decide))

theorem c545 : goal 26 67108861 7 10 2 5 [1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 67108861 7 9 2 5 [1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 56] 4104 (by decide +kernel) Certificate.p403 Certificate.c544

theorem c546 : goal 26 67108863 8 10 2 5 [2, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 67108863 7 10 2 5 [2, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 1 rfl Certificate.c545

theorem c547 : goal 26 67108863 8 11 2 5 [1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 10 2 5 [1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 2 (by decide +kernel) Certificate.c543 Certificate.c546

theorem c548 : goal 26 67108863 8 12 2 5 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 11 2 5 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 1028 (by decide +kernel) Certificate.c537 Certificate.c547

theorem c549 : goal 26 67108863 8 13 2 5 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 2 5 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 5120 (by decide +kernel) Certificate.c528 Certificate.c548

theorem c550 : goal 26 67108863 8 14 2 5 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 2 5 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 640 (by decide +kernel) Certificate.c517 Certificate.c549

theorem c551 : goal 26 67108863 8 15 2 5 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 2 5 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] 80 (by decide +kernel) Certificate.c500 Certificate.c550

theorem c552 : goal 26 67108863 8 16 2 5 [1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 2 5 [1572865, 491520, 28672, 3584, 448, 56, 7] 10 (by decide +kernel) Certificate.c478 Certificate.c551

theorem c553 : goal 26 67108863 8 17 3 5 [491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 16 3 5 [491520, 28672, 3584, 448, 56, 7] 1572865 (by decide +kernel) Certificate.c450 Certificate.c552

theorem c554 : goal 26 67108863 8 18 4 5 [28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 17 4 5 [28672, 3584, 448, 56, 7] 491520 (by decide +kernel) (expand (k' := 3) (w' := 5) Certificate.c408 (by decide) (by decide)) Certificate.c553

theorem c555 : goal 26 67108863 8 19 5 5 [3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 18 5 5 [3584, 448, 56, 7] 28672 (by decide +kernel) Certificate.c337 Certificate.c554

theorem c556 : goal 26 67108863 8 20 6 5 [448, 56, 7] :=
  @splitRule 26 67108863 8 19 6 5 [448, 56, 7] 3584 (by decide +kernel) (expand (k' := 5) (w' := 5) Certificate.c210 (by decide) (by decide)) Certificate.c555

theorem c557 : goal 26 67108863 8 21 7 5 [56, 7] :=
  @splitRule 26 67108863 8 20 7 5 [56, 7] 448 (by decide +kernel) (expand (k' := 6) (w' := 5) Certificate.c55 (by decide) (by decide)) Certificate.c556

theorem c558 : goal 26 67108863 8 22 8 5 [7] :=
  @splitRule 26 67108863 8 21 8 5 [7] 56 (by decide +kernel) (expand (k' := 7) (w' := 5) Certificate.c18 (by decide) (by decide)) Certificate.c557

theorem c559 : goal 26 67108863 8 23 9 5 [] :=
  @splitRule 26 67108863 8 22 9 5 [] 7 (by decide +kernel) (expand (k' := 8) (w' := 5) Certificate.p0 (by decide) (by decide)) Certificate.c558

end HHW.Budget.Nine.Certificate

namespace HHW.Budget

/-- One strategy has width at most 5 and uses at most 9 large tests on each path. -/
theorem five26 : Capped 5 9 26 8 23 := Nine.of_goal Nine.Certificate.c559

/-- The leading pair and singleton preserve both bounds. -/
theorem five27 : Capped 5 9 27 9 25 :=
  Capped.pair (n := 25) (d := 8) (by decide)
    (CappedTree.pair_only (by decide) (individual 0 25 9)) five26

theorem nine26 : Solvable 9 26 8 23 := five26.forget
theorem nine27 : Solvable 9 27 9 25 := five27.forget

#print axioms five26
#print axioms five27
#print axioms nine26
#print axioms nine27

end HHW.Budget
