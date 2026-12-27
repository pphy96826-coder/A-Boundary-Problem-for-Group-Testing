import Budget.TripleChunk48

namespace HHW.Budget.Joint.TripleProof

set_option maxHeartbeats 30000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c0 : goal 29 536838151 4 12 5 4 3 [7] :=
  @splitRule 29 536838151 4 11 5 4 3 [7] 229376 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p6 (by decide) (by decide) (by decide)) p7

theorem c1 : goal 29 536854535 5 13 5 4 3 [49152, 7] :=
  @pairRule 29 536854535 4 12 5 4 3 [49152, 7] 14 15 (by decide) rfl c0

theorem c2 : goal 29 536854535 5 14 5 4 3 [7] :=
  @splitRule 29 536854535 5 13 5 4 3 [7] 49152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p5 (by decide) (by decide) (by decide)) c1

theorem c3 : goal 29 536862727 6 15 5 4 3 [24576, 7] :=
  @pairRule 29 536862727 5 14 5 4 3 [24576, 7] 13 14 (by decide) rfl c2

theorem c4 : goal 29 536862727 6 16 5 4 3 [7] :=
  @splitRule 29 536862727 6 15 5 4 3 [7] 24576 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p4 (by decide) (by decide) (by decide)) c3

theorem c5 : goal 29 536866823 7 17 5 4 3 [12288, 7] :=
  @pairRule 29 536866823 6 16 5 4 3 [12288, 7] 12 13 (by decide) rfl c4

theorem c6 : goal 29 536866823 7 18 5 4 3 [7] :=
  @splitRule 29 536866823 7 17 5 4 3 [7] 12288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p3 (by decide) (by decide) (by decide)) c5

theorem c7 : goal 29 536866823 5 10 4 3 3 [163842, 20480, 73728, 57344, 4097, 7] :=
  @splitRule 29 536866823 5 9 4 3 3 [163842, 20480, 73728, 57344, 4097, 7] 65540 (by decide +kernel) p13 (expand (k' := 4) (z' := 3) (w' := 3) p14 (by decide) (by decide) (by decide))

theorem c8 : goal 29 536866823 5 11 5 4 3 [20480, 73728, 57344, 4097, 7] :=
  @splitRule 29 536866823 5 10 5 4 3 [20480, 73728, 57344, 4097, 7] 163842 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p12 (by decide) (by decide) (by decide)) c7

theorem c9 : goal 29 536866823 5 12 5 4 3 [73728, 57344, 4097, 7] :=
  @splitRule 29 536866823 5 11 5 4 3 [73728, 57344, 4097, 7] 20480 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p11 (by decide) (by decide) (by decide)) c8

theorem c10 : goal 29 536866823 5 13 5 4 3 [57344, 4097, 7] :=
  @splitRule 29 536866823 5 12 5 4 3 [57344, 4097, 7] 73728 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p10 (by decide) (by decide) (by decide)) c9

theorem c11 : goal 29 536866823 5 14 6 5 3 [4097, 7] :=
  @splitRule 29 536866823 5 13 6 5 3 [4097, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 3) p9 (by decide) (by decide) (by decide)) c10

theorem c12 : goal 29 536866823 5 15 6 5 3 [7] :=
  @splitRule 29 536866823 5 14 6 5 3 [7] 4097 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p8 (by decide) (by decide) (by decide)) c11

theorem c13 : goal 29 536868871 6 16 6 5 3 [6144, 7] :=
  @pairRule 29 536868871 5 15 6 5 3 [6144, 7] 11 12 (by decide) rfl c12

theorem c14 : goal 29 536868871 6 17 6 5 3 [7] :=
  @splitRule 29 536868871 6 16 6 5 3 [7] 6144 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c4 (by decide) (by decide) (by decide)) c13

theorem c15 : goal 29 536869895 7 18 6 5 3 [3072, 7] :=
  @pairRule 29 536869895 6 17 6 5 3 [3072, 7] 10 11 (by decide) rfl c14

theorem c16 : goal 29 536869895 7 19 6 5 3 [7] :=
  @splitRule 29 536869895 7 18 6 5 3 [7] 3072 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c6 (by decide) (by decide) (by decide)) c15

theorem c17 : goal 29 536870407 8 20 6 5 3 [1536, 7] :=
  @pairRule 29 536870407 7 19 6 5 3 [1536, 7] 9 10 (by decide) rfl c16

theorem c18 : goal 29 536870407 8 21 6 5 3 [7] :=
  @splitRule 29 536870407 8 20 6 5 3 [7] 1536 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p2 (by decide) (by decide) (by decide)) c17

theorem c19 : goal 29 536854535 5 14 4 3 3 [7] :=
  @splitRule 29 536854535 5 13 4 3 3 [7] 49152 (by decide +kernel) p16 p17

theorem c20 : goal 29 536862727 6 15 4 3 3 [24576, 7] :=
  @pairRule 29 536862727 5 14 4 3 3 [24576, 7] 13 14 (by decide) rfl c19

theorem c21 : goal 29 536862727 6 16 4 3 3 [7] :=
  @splitRule 29 536862727 6 15 4 3 3 [7] 24576 (by decide +kernel) p15 c20

theorem c22 : goal 29 536866823 7 17 4 3 3 [12288, 7] :=
  @pairRule 29 536866823 6 16 4 3 3 [12288, 7] 12 13 (by decide) rfl c21

theorem c23 : goal 29 536866823 7 18 4 3 3 [7] :=
  @splitRule 29 536866823 7 17 4 3 3 [7] 12288 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p3 (by decide) (by decide) (by decide)) c22

theorem c24 : goal 29 536809479 5 13 4 3 3 [4097, 7] :=
  @splitRule 29 536809479 5 12 4 3 3 [4097, 7] 65538 (by decide +kernel) p18 p19

theorem c25 : goal 29 536866823 5 10 4 3 3 [163842, 20480, 73728, 57344, 4097, 7] :=
  @splitRule 29 536866823 5 9 4 3 3 [163842, 20480, 73728, 57344, 4097, 7] 65540 (by decide +kernel) p23 (expand (k' := 4) (z' := 3) (w' := 3) p24 (by decide) (by decide) (by decide))

theorem c26 : goal 29 536866823 5 11 5 4 3 [20480, 73728, 57344, 4097, 7] :=
  @splitRule 29 536866823 5 10 5 4 3 [20480, 73728, 57344, 4097, 7] 163842 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p22 (by decide) (by decide) (by decide)) c25

theorem c27 : goal 29 536866823 5 12 5 4 3 [73728, 57344, 4097, 7] :=
  @splitRule 29 536866823 5 11 5 4 3 [73728, 57344, 4097, 7] 20480 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p21 (by decide) (by decide) (by decide)) c26

theorem c28 : goal 29 536866823 5 13 5 4 3 [57344, 4097, 7] :=
  @splitRule 29 536866823 5 12 5 4 3 [57344, 4097, 7] 73728 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p20 (by decide) (by decide) (by decide)) c27

theorem c29 : goal 29 536866823 5 14 6 5 3 [4097, 7] :=
  @splitRule 29 536866823 5 13 6 5 3 [4097, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 3) c24 (by decide) (by decide) (by decide)) c28

theorem c30 : goal 29 536866823 5 15 6 5 3 [7] :=
  @splitRule 29 536866823 5 14 6 5 3 [7] 4097 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p8 (by decide) (by decide) (by decide)) c29

theorem c31 : goal 29 536868871 6 16 6 5 3 [6144, 7] :=
  @pairRule 29 536868871 5 15 6 5 3 [6144, 7] 11 12 (by decide) rfl c30

theorem c32 : goal 29 536868871 6 17 6 5 3 [7] :=
  @splitRule 29 536868871 6 16 6 5 3 [7] 6144 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c21 (by decide) (by decide) (by decide)) c31

theorem c33 : goal 29 536869895 7 18 6 5 3 [3072, 7] :=
  @pairRule 29 536869895 6 17 6 5 3 [3072, 7] 10 11 (by decide) rfl c32

theorem c34 : goal 29 536869895 7 19 6 5 3 [7] :=
  @splitRule 29 536869895 7 18 6 5 3 [7] 3072 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c23 (by decide) (by decide) (by decide)) c33

theorem c35 : goal 29 536855045 6 11 5 4 3 [1835008, 147456, 114688, 516, 513, 7] :=
  @splitRule 29 536855045 6 10 5 4 3 [1835008, 147456, 114688, 516, 513, 7] 2359296 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p30 (by decide) (by decide) (by decide)) p31

theorem c36 : goal 29 536855045 6 12 6 5 3 [147456, 114688, 516, 513, 7] :=
  @splitRule 29 536855045 6 11 6 5 3 [147456, 114688, 516, 513, 7] 1835008 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 3) p29 (by decide) (by decide) (by decide)) c35

theorem c37 : goal 29 536855045 6 13 6 5 3 [114688, 516, 513, 7] :=
  @splitRule 29 536855045 6 12 6 5 3 [114688, 516, 513, 7] 147456 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p28 (by decide) (by decide) (by decide)) c36

theorem c38 : goal 29 536855045 6 14 7 6 3 [516, 513, 7] :=
  @splitRule 29 536855045 6 13 7 6 3 [516, 513, 7] 114688 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 3) p27 (by decide) (by decide) (by decide)) c37

theorem c39 : goal 29 536846853 5 11 5 3 3 [106496, 516, 513, 7] :=
  @splitRule 29 536846853 5 10 5 3 3 [106496, 516, 513, 7] 139264 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p33 (by decide) (by decide) (by decide)) p34

theorem c40 : goal 29 536846853 5 12 6 4 3 [516, 513, 7] :=
  @splitRule 29 536846853 5 11 6 4 3 [516, 513, 7] 106496 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p32 (by decide) (by decide) (by decide)) c39

theorem c41 : goal 29 536850949 6 13 6 4 3 [14336, 516, 513, 7] :=
  @pairRule 29 536850949 5 12 6 4 3 [14336, 516, 513, 7] 12 13 (by decide) rfl c40

theorem c42 : goal 29 536766981 6 11 4 3 3 [139264, 18432, 14336, 516, 513, 7] :=
  @splitRule 29 536766981 6 10 4 3 3 [139264, 18432, 14336, 516, 513, 7] 278528 (by decide +kernel) p36 p37

theorem c43 : goal 29 536766981 6 12 4 3 3 [18432, 14336, 516, 513, 7] :=
  @splitRule 29 536766981 6 11 4 3 3 [18432, 14336, 516, 513, 7] 139264 (by decide +kernel) p35 c42

theorem c44 : goal 29 536443397 6 10 5 3 3 [24576, 102400, 18432, 14336, 516, 513, 7] :=
  @splitRule 29 536443397 6 9 5 3 3 [24576, 102400, 18432, 14336, 516, 513, 7] 67584 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p39 (by decide) (by decide) (by decide)) p40

theorem c45 : goal 29 536443397 6 11 5 3 3 [102400, 18432, 14336, 516, 513, 7] :=
  @splitRule 29 536443397 6 10 5 3 3 [102400, 18432, 14336, 516, 513, 7] 24576 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p38 (by decide) (by decide) (by decide)) c44

theorem c46 : goal 29 536869381 6 11 5 3 3 [425984, 102400, 18432, 14336, 516, 513, 7] :=
  @splitRule 29 536869381 6 10 5 3 3 [425984, 102400, 18432, 14336, 516, 513, 7] 12288 (by decide +kernel) p41 (expand (k' := 5) (z' := 3) (w' := 3) p42 (by decide) (by decide) (by decide))

theorem c47 : goal 29 536869381 6 12 6 4 3 [102400, 18432, 14336, 516, 513, 7] :=
  @splitRule 29 536869381 6 11 6 4 3 [102400, 18432, 14336, 516, 513, 7] 425984 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c45 (by decide) (by decide) (by decide)) c46

theorem c48 : goal 29 536869381 6 13 7 5 3 [18432, 14336, 516, 513, 7] :=
  @splitRule 29 536869381 6 12 7 5 3 [18432, 14336, 516, 513, 7] 102400 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c43 (by decide) (by decide) (by decide)) c47

theorem c49 : goal 29 536869381 6 14 7 5 3 [14336, 516, 513, 7] :=
  @splitRule 29 536869381 6 13 7 5 3 [14336, 516, 513, 7] 18432 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c41 (by decide) (by decide) (by decide)) c48

theorem c50 : goal 29 536869381 6 15 8 6 3 [516, 513, 7] :=
  @splitRule 29 536869381 6 14 8 6 3 [516, 513, 7] 14336 (by decide +kernel) c38 c49

theorem c51 : goal 29 536869381 6 16 8 6 3 [513, 7] :=
  @splitRule 29 536869381 6 15 8 6 3 [513, 7] 516 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) p26 (by decide) (by decide) (by decide)) c50

theorem c52 : goal 29 536839174 5 11 5 3 3 [229376, 1028, 1026, 7] :=
  @splitRule 29 536839174 5 10 5 3 3 [229376, 1028, 1026, 7] 294912 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p46 (by decide) (by decide) (by decide)) p47

theorem c53 : goal 29 536839174 5 12 6 4 3 [1028, 1026, 7] :=
  @splitRule 29 536839174 5 11 6 4 3 [1028, 1026, 7] 229376 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p45 (by decide) (by decide) (by decide)) c52

theorem c54 : goal 29 536839174 5 13 6 4 3 [1026, 7] :=
  @splitRule 29 536839174 5 12 6 4 3 [1026, 7] 1028 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p44 (by decide) (by decide) (by decide)) c53

theorem c55 : goal 29 536855559 5 13 5 4 3 [16385, 1026, 7] :=
  @splitRule 29 536855559 5 12 5 4 3 [16385, 1026, 7] 98308 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p48 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 3) p49 (by decide) (by decide) (by decide))

theorem c56 : goal 29 536855559 5 14 6 4 3 [1026, 7] :=
  @splitRule 29 536855559 5 13 6 4 3 [1026, 7] 16385 (by decide +kernel) c54 (expand (k' := 6) (z' := 4) (w' := 3) c55 (by decide) (by decide) (by decide))

theorem c57 : goal 29 536856071 6 14 6 4 3 [512, 1026, 513, 7] :=
  @pinRule 29 536856071 5 14 6 4 3 [512, 1026, 513, 7] 9 rfl c56

theorem c58 : goal 29 536856071 6 15 6 4 3 [1026, 513, 7] :=
  @splitRule 29 536856071 6 14 6 4 3 [1026, 513, 7] 512 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p43 (by decide) (by decide) (by decide)) c57

theorem c59 : goal 29 536847879 5 13 6 4 3 [1026, 513, 7] :=
  @splitRule 29 536847879 5 12 6 4 3 [1026, 513, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p50 (by decide) (by decide) (by decide)) p51

theorem c60 : goal 29 536851975 6 14 6 4 3 [14336, 1026, 513, 7] :=
  @pairRule 29 536851975 5 13 6 4 3 [14336, 1026, 513, 7] 12 13 (by decide) rfl c59

theorem c61 : goal 29 536870407 6 11 5 3 3 [32772, 4097, 516, 18432, 14336, 1026, 513, 7] :=
  @splitRule 29 536870407 6 10 5 3 3 [32772, 4097, 516, 18432, 14336, 1026, 513, 7] 1024 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p55 (by decide) (by decide) (by decide)) p56

theorem c62 : goal 29 536870407 6 12 5 4 3 [4097, 516, 18432, 14336, 1026, 513, 7] :=
  @splitRule 29 536870407 6 11 5 4 3 [4097, 516, 18432, 14336, 1026, 513, 7] 32772 (by decide +kernel) p54 (expand (k' := 5) (z' := 4) (w' := 3) c61 (by decide) (by decide) (by decide))

theorem c63 : goal 29 536870407 6 13 6 4 3 [516, 18432, 14336, 1026, 513, 7] :=
  @splitRule 29 536870407 6 12 6 4 3 [516, 18432, 14336, 1026, 513, 7] 4097 (by decide +kernel) p53 (expand (k' := 6) (z' := 4) (w' := 3) c62 (by decide) (by decide) (by decide))

theorem c64 : goal 29 536870407 6 14 6 4 3 [18432, 14336, 1026, 513, 7] :=
  @splitRule 29 536870407 6 13 6 4 3 [18432, 14336, 1026, 513, 7] 516 (by decide +kernel) p52 c63

theorem c65 : goal 29 536870407 6 15 6 4 3 [14336, 1026, 513, 7] :=
  @splitRule 29 536870407 6 14 6 4 3 [14336, 1026, 513, 7] 18432 (by decide +kernel) c60 c64

theorem c66 : goal 29 536870407 6 16 7 5 3 [1026, 513, 7] :=
  @splitRule 29 536870407 6 15 7 5 3 [1026, 513, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c58 (by decide) (by decide) (by decide)) c65

theorem c67 : goal 29 536870407 6 17 8 6 3 [513, 7] :=
  @splitRule 29 536870407 6 16 8 6 3 [513, 7] 1026 (by decide +kernel) c51 (expand (k' := 8) (z' := 6) (w' := 3) c66 (by decide) (by decide) (by decide))

theorem c68 : goal 29 536870407 6 18 8 6 3 [7] :=
  @splitRule 29 536870407 6 17 8 6 3 [7] 513 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) p25 (by decide) (by decide) (by decide)) c67

theorem c69 : goal 29 536870663 7 19 8 6 3 [768, 7] :=
  @pairRule 29 536870663 6 18 8 6 3 [768, 7] 8 9 (by decide) rfl c68

theorem c70 : goal 29 536870663 7 20 8 6 3 [7] :=
  @splitRule 29 536870663 7 19 8 6 3 [7] 768 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) c34 (by decide) (by decide) (by decide)) c69

theorem c71 : goal 29 536870791 8 21 8 6 3 [384, 7] :=
  @pairRule 29 536870791 7 20 8 6 3 [384, 7] 7 8 (by decide) rfl c70

theorem c72 : goal 29 536870791 8 22 8 6 3 [7] :=
  @splitRule 29 536870791 8 21 8 6 3 [7] 384 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) c18 (by decide) (by decide) (by decide)) c71

theorem c73 : goal 29 536870855 9 23 8 6 3 [192, 7] :=
  @pairRule 29 536870855 8 22 8 6 3 [192, 7] 6 7 (by decide) rfl c72

theorem c74 : goal 29 536870855 9 24 8 6 3 [7] :=
  @splitRule 29 536870855 9 23 8 6 3 [7] 192 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) p1 (by decide) (by decide) (by decide)) c73

theorem c75 : goal 29 536346687 5 12 3 2 3 [56, 7] :=
  @splitRule 29 536346687 5 11 3 2 3 [56, 7] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p61 (by decide) (by decide) (by decide)) p62

theorem c76 : goal 29 536608831 6 13 3 2 3 [786432, 56, 7] :=
  @pairRule 29 536608831 5 12 3 2 3 [786432, 56, 7] 18 19 (by decide) rfl c75

theorem c77 : goal 29 536608831 6 14 3 2 3 [56, 7] :=
  @splitRule 29 536608831 6 13 3 2 3 [56, 7] 786432 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p60 (by decide) (by decide) (by decide)) c76

theorem c78 : goal 29 536739903 7 15 3 2 3 [393216, 56, 7] :=
  @pairRule 29 536739903 6 14 3 2 3 [393216, 56, 7] 17 18 (by decide) rfl c77

theorem c79 : goal 29 536739903 7 16 3 2 3 [56, 7] :=
  @splitRule 29 536739903 7 15 3 2 3 [56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p59 (by decide) (by decide) (by decide)) c78

theorem c80 : goal 29 536739903 5 11 3 2 3 [1048577, 917504, 56, 7] :=
  @splitRule 29 536739903 5 10 3 2 3 [1048577, 917504, 56, 7] 2097160 (by decide +kernel) p65 p66

theorem c81 : goal 29 536739903 5 12 3 2 3 [917504, 56, 7] :=
  @splitRule 29 536739903 5 11 3 2 3 [917504, 56, 7] 1048577 (by decide +kernel) p64 c80

theorem c82 : goal 29 536739903 5 13 4 3 3 [56, 7] :=
  @splitRule 29 536739903 5 12 4 3 3 [56, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p63 (by decide) (by decide) (by decide)) c81

theorem c83 : goal 29 536805439 6 14 4 3 3 [196608, 56, 7] :=
  @pairRule 29 536805439 5 13 4 3 3 [196608, 56, 7] 16 17 (by decide) rfl c82

theorem c84 : goal 29 536805439 6 15 4 3 3 [56, 7] :=
  @splitRule 29 536805439 6 14 4 3 3 [56, 7] 196608 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c77 (by decide) (by decide) (by decide)) c83

theorem c85 : goal 29 536838207 7 16 4 3 3 [98304, 56, 7] :=
  @pairRule 29 536838207 6 15 4 3 3 [98304, 56, 7] 15 16 (by decide) rfl c84

theorem c86 : goal 29 536838207 7 17 4 3 3 [56, 7] :=
  @splitRule 29 536838207 7 16 4 3 3 [56, 7] 98304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c79 (by decide) (by decide) (by decide)) c85

theorem c87 : goal 29 536854591 8 18 4 3 3 [49152, 56, 7] :=
  @pairRule 29 536854591 7 17 4 3 3 [49152, 56, 7] 14 15 (by decide) rfl c86

theorem c88 : goal 29 536854591 8 19 4 3 3 [56, 7] :=
  @splitRule 29 536854591 8 18 4 3 3 [56, 7] 49152 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p58 (by decide) (by decide) (by decide)) c87

theorem c89 : goal 29 536838200 4 12 5 4 3 [56] :=
  @splitRule 29 536838200 4 11 5 4 3 [56] 229376 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p68 (by decide) (by decide) (by decide)) p69

theorem c90 : goal 29 536838204 5 13 5 4 3 [32772, 56] :=
  @pairRule 29 536838204 4 12 5 4 3 [32772, 56] 2 15 (by decide) rfl c89

theorem c91 : goal 29 536838204 5 14 5 4 3 [56] :=
  @splitRule 29 536838204 5 13 5 4 3 [56] 32772 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p67 (by decide) (by decide) (by decide)) c90

theorem c92 : goal 29 536838206 6 15 5 4 3 [56, 7] :=
  @pairRule 29 536838206 5 14 5 4 3 [56, 7] 1 2 (by decide) rfl c91

theorem c93 : goal 29 536363069 6 13 3 3 3 [16385, 56, 7] :=
  @splitRule 29 536363069 6 12 3 3 3 [16385, 56, 7] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p70 (by decide) (by decide) (by decide)) p71

theorem c94 : goal 29 536608831 5 12 4 4 3 [262146, 56, 7] :=
  @splitRule 29 536608831 5 11 4 4 3 [262146, 56, 7] 3670016 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 3) p73 (by decide) (by decide) (by decide)) p74

theorem c95 : goal 29 536625215 6 12 4 4 3 [16384, 262146, 16385, 56, 7] :=
  @pinRule 29 536625215 5 12 4 4 3 [16384, 262146, 16385, 56, 7] 14 rfl c94

theorem c96 : goal 29 536625215 6 13 4 4 3 [262146, 16385, 56, 7] :=
  @splitRule 29 536625215 6 12 4 4 3 [262146, 16385, 56, 7] 16384 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p72 (by decide) (by decide) (by decide)) c95

theorem c97 : goal 29 536625215 6 14 4 4 3 [16385, 56, 7] :=
  @splitRule 29 536625215 6 13 4 4 3 [16385, 56, 7] 262146 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c93 (by decide) (by decide) (by decide)) c96

theorem c98 : goal 29 536854584 5 11 3 2 3 [1048584, 802816, 229376, 56] :=
  @splitRule 29 536854584 5 10 3 2 3 [1048584, 802816, 229376, 56] 2129920 (by decide +kernel) p77 p78

theorem c99 : goal 29 536854584 5 12 3 2 3 [802816, 229376, 56] :=
  @splitRule 29 536854584 5 11 3 2 3 [802816, 229376, 56] 1048584 (by decide +kernel) p76 c98

theorem c100 : goal 29 536854584 5 13 4 3 3 [229376, 56] :=
  @splitRule 29 536854584 5 12 4 3 3 [229376, 56] 802816 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p75 (by decide) (by decide) (by decide)) c99

theorem c101 : goal 29 536854585 6 13 4 3 3 [229376, 16385, 56, 7] :=
  @pinRule 29 536854585 5 13 4 3 3 [229376, 16385, 56, 7] 0 rfl c100

theorem c102 : goal 29 536854588 4 10 6 3 3 [12, 229376, 56] :=
  @splitRule 29 536854588 4 9 6 3 3 [12, 229376, 56] 32784 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p80 (by decide) (by decide) (by decide)) p81

theorem c103 : goal 29 536854588 4 11 6 3 3 [229376, 56] :=
  @splitRule 29 536854588 4 10 6 3 3 [229376, 56] 12 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p79 (by decide) (by decide) (by decide)) c102

theorem c104 : goal 29 536854589 5 12 6 3 3 [229376, 16385, 56] :=
  @pairRule 29 536854589 4 11 6 3 3 [229376, 16385, 56] 0 14 (by decide) rfl c103

theorem c105 : goal 29 536854591 6 13 6 3 3 [6, 229376, 16385, 56, 7] :=
  @pairRule 29 536854591 5 12 6 3 3 [6, 229376, 16385, 56, 7] 1 2 (by decide) rfl c104

theorem c106 : goal 29 536854591 6 14 6 3 3 [229376, 16385, 56, 7] :=
  @splitRule 29 536854591 6 13 6 3 3 [229376, 16385, 56, 7] 6 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c101 (by decide) (by decide) (by decide)) c105

theorem c107 : goal 29 536854591 6 15 7 4 3 [16385, 56, 7] :=
  @splitRule 29 536854591 6 14 7 4 3 [16385, 56, 7] 229376 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c97 (by decide) (by decide) (by decide)) c106

theorem c108 : goal 29 536854591 6 16 7 4 3 [56, 7] :=
  @splitRule 29 536854591 6 15 7 4 3 [56, 7] 16385 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c92 (by decide) (by decide) (by decide)) c107

theorem c109 : goal 29 536862783 7 17 7 4 3 [24576, 56, 7] :=
  @pairRule 29 536862783 6 16 7 4 3 [24576, 56, 7] 13 14 (by decide) rfl c108

theorem c110 : goal 29 536862783 7 18 7 4 3 [56, 7] :=
  @splitRule 29 536862783 7 17 7 4 3 [56, 7] 24576 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c86 (by decide) (by decide) (by decide)) c109

theorem c111 : goal 29 536866879 8 19 7 4 3 [12288, 56, 7] :=
  @pairRule 29 536866879 7 18 7 4 3 [12288, 56, 7] 12 13 (by decide) rfl c110

theorem c112 : goal 29 536866879 8 20 7 4 3 [56, 7] :=
  @splitRule 29 536866879 8 19 7 4 3 [56, 7] 12288 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c88 (by decide) (by decide) (by decide)) c111

theorem c113 : goal 29 536868927 9 21 7 4 3 [6144, 56, 7] :=
  @pairRule 29 536868927 8 20 7 4 3 [6144, 56, 7] 11 12 (by decide) rfl c112

theorem c114 : goal 29 536868927 9 22 7 4 3 [56, 7] :=
  @splitRule 29 536868927 9 21 7 4 3 [56, 7] 6144 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p57 (by decide) (by decide) (by decide)) c113

theorem c115 : goal 29 536346687 5 12 3 2 3 [56, 7] :=
  @splitRule 29 536346687 5 11 3 2 3 [56, 7] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p61 (by decide) (by decide) (by decide)) p82

theorem c116 : goal 29 536608831 6 13 3 2 3 [786432, 56, 7] :=
  @pairRule 29 536608831 5 12 3 2 3 [786432, 56, 7] 18 19 (by decide) rfl c115

theorem c117 : goal 29 536608831 6 14 3 2 3 [56, 7] :=
  @splitRule 29 536608831 6 13 3 2 3 [56, 7] 786432 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p60 (by decide) (by decide) (by decide)) c116

theorem c118 : goal 29 536739903 7 15 3 2 3 [393216, 56, 7] :=
  @pairRule 29 536739903 6 14 3 2 3 [393216, 56, 7] 17 18 (by decide) rfl c117

theorem c119 : goal 29 536739903 7 16 3 2 3 [56, 7] :=
  @splitRule 29 536739903 7 15 3 2 3 [56, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p59 (by decide) (by decide) (by decide)) c118

theorem c120 : goal 29 536739903 5 11 3 2 3 [1835008, 131073, 56, 7] :=
  @splitRule 29 536739903 5 10 3 2 3 [1835008, 131073, 56, 7] 2097160 (by decide +kernel) p85 p86

theorem c121 : goal 29 536739903 5 12 4 3 3 [131073, 56, 7] :=
  @splitRule 29 536739903 5 11 4 3 3 [131073, 56, 7] 1835008 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p84 (by decide) (by decide) (by decide)) c120

theorem c122 : goal 29 536739903 5 13 4 3 3 [56, 7] :=
  @splitRule 29 536739903 5 12 4 3 3 [56, 7] 131073 (by decide +kernel) p83 c121

theorem c123 : goal 29 536805439 6 14 4 3 3 [196608, 56, 7] :=
  @pairRule 29 536805439 5 13 4 3 3 [196608, 56, 7] 16 17 (by decide) rfl c122

theorem c124 : goal 29 536805439 6 15 4 3 3 [56, 7] :=
  @splitRule 29 536805439 6 14 4 3 3 [56, 7] 196608 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c117 (by decide) (by decide) (by decide)) c123

theorem c125 : goal 29 536838207 7 16 4 3 3 [98304, 56, 7] :=
  @pairRule 29 536838207 6 15 4 3 3 [98304, 56, 7] 15 16 (by decide) rfl c124

theorem c126 : goal 29 536838207 7 17 4 3 3 [56, 7] :=
  @splitRule 29 536838207 7 16 4 3 3 [56, 7] 98304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c119 (by decide) (by decide) (by decide)) c125

theorem c127 : goal 29 536838204 5 14 4 3 3 [56] :=
  @splitRule 29 536838204 5 13 4 3 3 [56] 32772 (by decide +kernel) p87 p88

theorem c128 : goal 29 536838206 6 15 4 3 3 [56, 7] :=
  @pairRule 29 536838206 5 14 4 3 3 [56, 7] 1 2 (by decide) rfl c127

theorem c129 : goal 29 536821821 6 12 5 4 3 [131080, 65540, 16385, 56, 7] :=
  @splitRule 29 536821821 6 11 5 4 3 [131080, 65540, 16385, 56, 7] 48 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p91 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 4) (w' := 3) p92 (by decide) (by decide) (by decide))

theorem c130 : goal 29 536821821 6 13 5 4 3 [65540, 16385, 56, 7] :=
  @splitRule 29 536821821 6 12 5 4 3 [65540, 16385, 56, 7] 131080 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p90 (by decide) (by decide) (by decide)) c129

theorem c131 : goal 29 536821821 6 14 5 4 3 [16385, 56, 7] :=
  @splitRule 29 536821821 6 13 5 4 3 [16385, 56, 7] 65540 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p89 (by decide) (by decide) (by decide)) c130

theorem c132 : goal 29 536789031 5 11 3 2 3 [393248, 32770, 16385, 7] :=
  @splitRule 29 536789031 5 10 3 2 3 [393248, 32770, 16385, 7] 36 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p94 (by decide) (by decide) (by decide)) p95

theorem c133 : goal 29 536789031 5 12 4 3 3 [32770, 16385, 7] :=
  @splitRule 29 536789031 5 11 4 3 3 [32770, 16385, 7] 393248 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p93 (by decide) (by decide) (by decide)) c132

theorem c134 : goal 29 536789047 6 13 4 3 3 [32770, 16385, 56, 7] :=
  @pairRule 29 536789047 5 12 4 3 3 [32770, 16385, 56, 7] 4 5 (by decide) rfl c133

theorem c135 : goal 29 536789043 5 11 3 2 3 [131120, 32770, 16385, 7] :=
  @splitRule 29 536789043 5 10 3 2 3 [131120, 32770, 16385, 7] 278528 (by decide +kernel) p97 p98

theorem c136 : goal 29 536789043 5 12 5 3 3 [32770, 16385, 7] :=
  @splitRule 29 536789043 5 11 5 3 3 [32770, 16385, 7] 131120 (by decide +kernel) p96 (expand (k' := 4) (z' := 2) (w' := 3) c135 (by decide) (by decide) (by decide))

theorem c137 : goal 29 536789051 6 12 5 3 3 [65544, 32770, 16385, 56, 7] :=
  @pinRule 29 536789051 5 12 5 3 3 [65544, 32770, 16385, 56, 7] 3 rfl c136

theorem c138 : goal 29 536657979 5 11 3 2 3 [32770, 16385, 56, 7] :=
  @splitRule 29 536657979 5 10 3 2 3 [32770, 16385, 56, 7] 278528 (by decide +kernel) p99 p100

theorem c139 : goal 29 536723515 6 11 3 2 3 [65540, 65544, 32770, 16385, 56, 7] :=
  @pinRule 29 536723515 5 11 3 2 3 [65540, 65544, 32770, 16385, 56, 7] 16 rfl c138

theorem c140 : goal 29 536854591 6 11 5 3 3 [131076, 65540, 65544, 32770, 16385, 56, 7] :=
  @splitRule 29 536854591 6 10 5 3 3 [131076, 65540, 65544, 32770, 16385, 56, 7] 16384 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p101 (by decide) (by decide) (by decide)) p102

theorem c141 : goal 29 536854591 6 12 5 3 3 [65540, 65544, 32770, 16385, 56, 7] :=
  @splitRule 29 536854591 6 11 5 3 3 [65540, 65544, 32770, 16385, 56, 7] 131076 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c139 (by decide) (by decide) (by decide)) c140

theorem c142 : goal 29 536854591 6 13 5 3 3 [65544, 32770, 16385, 56, 7] :=
  @splitRule 29 536854591 6 12 5 3 3 [65544, 32770, 16385, 56, 7] 65540 (by decide +kernel) c137 c141

theorem c143 : goal 29 536854591 6 14 5 3 3 [32770, 16385, 56, 7] :=
  @splitRule 29 536854591 6 13 5 3 3 [32770, 16385, 56, 7] 65544 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c134 (by decide) (by decide) (by decide)) c142

theorem c144 : goal 29 536854591 6 15 5 4 3 [16385, 56, 7] :=
  @splitRule 29 536854591 6 14 5 4 3 [16385, 56, 7] 32770 (by decide +kernel) c131 (expand (k' := 5) (z' := 4) (w' := 3) c143 (by decide) (by decide) (by decide))

theorem c145 : goal 29 536854591 6 16 5 4 3 [56, 7] :=
  @splitRule 29 536854591 6 15 5 4 3 [56, 7] 16385 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c128 (by decide) (by decide) (by decide)) c144

theorem c146 : goal 29 536862783 7 17 5 4 3 [24576, 56, 7] :=
  @pairRule 29 536862783 6 16 5 4 3 [24576, 56, 7] 13 14 (by decide) rfl c145

theorem c147 : goal 29 536862783 7 18 5 4 3 [56, 7] :=
  @splitRule 29 536862783 7 17 5 4 3 [56, 7] 24576 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c126 (by decide) (by decide) (by decide)) c146

theorem c148 : goal 29 536608831 5 13 4 3 3 [56, 7] :=
  @splitRule 29 536608831 5 12 4 3 3 [56, 7] 262145 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p104 (by decide) (by decide) (by decide)) p105

theorem c149 : goal 29 536739903 6 14 4 3 3 [393216, 56, 7] :=
  @pairRule 29 536739903 5 13 4 3 3 [393216, 56, 7] 17 18 (by decide) rfl c148

theorem c150 : goal 29 536739903 6 15 4 3 3 [56, 7] :=
  @splitRule 29 536739903 6 14 4 3 3 [56, 7] 393216 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p103 (by decide) (by decide) (by decide)) c149

theorem c151 : goal 29 536805439 5 13 3 3 3 [458752, 56, 7] :=
  @splitRule 29 536805439 5 12 3 3 3 [458752, 56, 7] 524289 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p107 (by decide) (by decide) (by decide)) p108

theorem c152 : goal 29 536805439 5 14 4 4 3 [56, 7] :=
  @splitRule 29 536805439 5 13 4 4 3 [56, 7] 458752 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 3) p106 (by decide) (by decide) (by decide)) c151

theorem c153 : goal 29 536838207 6 15 4 4 3 [98304, 56, 7] :=
  @pairRule 29 536838207 5 14 4 4 3 [98304, 56, 7] 15 16 (by decide) rfl c152

theorem c154 : goal 29 536838207 6 16 4 4 3 [56, 7] :=
  @splitRule 29 536838207 6 15 4 4 3 [56, 7] 98304 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c150 (by decide) (by decide) (by decide)) c153

theorem c155 : goal 29 536834108 5 10 4 3 3 [147472, 8196, 69632, 12, 28672, 56] :=
  @splitRule 29 536834108 5 9 4 3 3 [147472, 8196, 69632, 12, 28672, 56] 65568 (by decide +kernel) p113 (expand (k' := 4) (z' := 3) (w' := 3) p114 (by decide) (by decide) (by decide))

theorem c156 : goal 29 536834108 5 11 5 4 3 [8196, 69632, 12, 28672, 56] :=
  @splitRule 29 536834108 5 10 5 4 3 [8196, 69632, 12, 28672, 56] 147472 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p112 (by decide) (by decide) (by decide)) c155

theorem c157 : goal 29 536834108 5 12 5 4 3 [69632, 12, 28672, 56] :=
  @splitRule 29 536834108 5 11 5 4 3 [69632, 12, 28672, 56] 8196 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p111 (by decide) (by decide) (by decide)) c156

theorem c158 : goal 29 536834108 5 13 5 4 3 [12, 28672, 56] :=
  @splitRule 29 536834108 5 12 5 4 3 [12, 28672, 56] 69632 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p110 (by decide) (by decide) (by decide)) c157

theorem c159 : goal 29 536834108 5 14 5 4 3 [28672, 56] :=
  @splitRule 29 536834108 5 13 5 4 3 [28672, 56] 12 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p109 (by decide) (by decide) (by decide)) c158

theorem c160 : goal 29 536834110 6 15 5 4 3 [28672, 56, 7] :=
  @pairRule 29 536834110 5 14 5 4 3 [28672, 56, 7] 1 2 (by decide) rfl c159

theorem c161 : goal 29 536801319 5 10 4 3 3 [139268, 34, 4128, 32769, 28672, 7] :=
  @splitRule 29 536801319 5 9 4 3 3 [139268, 34, 4128, 32769, 28672, 7] 49152 (by decide +kernel) p118 (expand (k' := 4) (z' := 3) (w' := 3) p119 (by decide) (by decide) (by decide))

theorem c162 : goal 29 536801319 5 11 5 4 3 [34, 4128, 32769, 28672, 7] :=
  @splitRule 29 536801319 5 10 5 4 3 [34, 4128, 32769, 28672, 7] 139268 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p117 (by decide) (by decide) (by decide)) c161

theorem c163 : goal 29 536801319 5 12 5 4 3 [4128, 32769, 28672, 7] :=
  @splitRule 29 536801319 5 11 5 4 3 [4128, 32769, 28672, 7] 34 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p116 (by decide) (by decide) (by decide)) c162

theorem c164 : goal 29 536801319 5 13 5 4 3 [32769, 28672, 7] :=
  @splitRule 29 536801319 5 12 5 4 3 [32769, 28672, 7] 4128 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p115 (by decide) (by decide) (by decide)) c163

theorem c165 : goal 29 536801335 6 14 5 4 3 [32769, 28672, 56, 7] :=
  @pairRule 29 536801335 5 13 5 4 3 [32769, 28672, 56, 7] 4 5 (by decide) rfl c164

theorem c166 : goal 29 536834094 5 11 5 3 3 [65572, 4098, 65544, 28672, 56] :=
  @splitRule 29 536834094 5 10 5 3 3 [65572, 4098, 65544, 28672, 56] 6 (by decide +kernel) p122 (expand (k' := 5) (z' := 3) (w' := 3) p123 (by decide) (by decide) (by decide))

theorem c167 : goal 29 536834094 5 12 6 4 3 [4098, 65544, 28672, 56] :=
  @splitRule 29 536834094 5 11 6 4 3 [4098, 65544, 28672, 56] 65572 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p121 (by decide) (by decide) (by decide)) c166

theorem c168 : goal 29 536834094 5 13 6 4 3 [65544, 28672, 56] :=
  @splitRule 29 536834094 5 12 6 4 3 [65544, 28672, 56] 4098 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p120 (by decide) (by decide) (by decide)) c167

theorem c169 : goal 29 536834095 6 13 6 4 3 [65544, 32769, 28672, 56, 7] :=
  @pinRule 29 536834095 5 13 6 4 3 [65544, 32769, 28672, 56, 7] 0 rfl c168

theorem c170 : goal 29 536866879 6 11 5 3 3 [73728, 4128, 32784, 65544, 32769, 28672, 56, 7] :=
  @splitRule 29 536866879 6 10 5 3 3 [73728, 4128, 32784, 65544, 32769, 28672, 56, 7] 6 (by decide +kernel) p126 (expand (k' := 5) (z' := 3) (w' := 3) p127 (by decide) (by decide) (by decide))

theorem c171 : goal 29 536866879 6 12 5 3 3 [4128, 32784, 65544, 32769, 28672, 56, 7] :=
  @splitRule 29 536866879 6 11 5 3 3 [4128, 32784, 65544, 32769, 28672, 56, 7] 73728 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p125 (by decide) (by decide) (by decide)) c170

theorem c172 : goal 29 536866879 6 13 6 3 3 [32784, 65544, 32769, 28672, 56, 7] :=
  @splitRule 29 536866879 6 12 6 3 3 [32784, 65544, 32769, 28672, 56, 7] 4128 (by decide +kernel) p124 (expand (k' := 6) (z' := 3) (w' := 3) c171 (by decide) (by decide) (by decide))

theorem c173 : goal 29 536866879 6 14 6 4 3 [65544, 32769, 28672, 56, 7] :=
  @splitRule 29 536866879 6 13 6 4 3 [65544, 32769, 28672, 56, 7] 32784 (by decide +kernel) c169 (expand (k' := 6) (z' := 4) (w' := 3) c172 (by decide) (by decide) (by decide))

theorem c174 : goal 29 536866879 6 15 6 4 3 [32769, 28672, 56, 7] :=
  @splitRule 29 536866879 6 14 6 4 3 [32769, 28672, 56, 7] 65544 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c165 (by decide) (by decide) (by decide)) c173

theorem c175 : goal 29 536866879 6 16 6 4 3 [28672, 56, 7] :=
  @splitRule 29 536866879 6 15 6 4 3 [28672, 56, 7] 32769 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c160 (by decide) (by decide) (by decide)) c174

theorem c176 : goal 29 536866879 6 17 7 5 3 [56, 7] :=
  @splitRule 29 536866879 6 16 7 5 3 [56, 7] 28672 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c154 (by decide) (by decide) (by decide)) c175

theorem c177 : goal 29 536868927 7 18 7 5 3 [6144, 56, 7] :=
  @pairRule 29 536868927 6 17 7 5 3 [6144, 56, 7] 11 12 (by decide) rfl c176

theorem c178 : goal 29 536868927 7 19 7 5 3 [56, 7] :=
  @splitRule 29 536868927 7 18 7 5 3 [56, 7] 6144 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c147 (by decide) (by decide) (by decide)) c177

theorem c179 : goal 29 536869951 8 20 7 5 3 [3072, 56, 7] :=
  @pairRule 29 536869951 7 19 7 5 3 [3072, 56, 7] 10 11 (by decide) rfl c178

theorem c180 : goal 29 536869951 8 21 7 5 3 [56, 7] :=
  @splitRule 29 536869951 8 20 7 5 3 [56, 7] 3072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c112 (by decide) (by decide) (by decide)) c179

theorem c181 : goal 29 536870463 9 22 7 5 3 [1536, 56, 7] :=
  @pairRule 29 536870463 8 21 7 5 3 [1536, 56, 7] 9 10 (by decide) rfl c180

theorem c182 : goal 29 536870463 9 23 7 5 3 [56, 7] :=
  @splitRule 29 536870463 9 22 7 5 3 [56, 7] 1536 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c114 (by decide) (by decide) (by decide)) c181

theorem c183 : goal 29 536347128 5 12 3 2 3 [448, 56] :=
  @splitRule 29 536347128 5 11 3 2 3 [448, 56] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p131 (by decide) (by decide) (by decide)) p132

theorem c184 : goal 29 536609272 6 13 3 2 3 [786432, 448, 56] :=
  @pairRule 29 536609272 5 12 3 2 3 [786432, 448, 56] 18 19 (by decide) rfl c183

theorem c185 : goal 29 536609272 6 14 3 2 3 [448, 56] :=
  @splitRule 29 536609272 6 13 3 2 3 [448, 56] 786432 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p130 (by decide) (by decide) (by decide)) c184

theorem c186 : goal 29 536740344 7 15 3 2 3 [393216, 448, 56] :=
  @pairRule 29 536740344 6 14 3 2 3 [393216, 448, 56] 17 18 (by decide) rfl c185

theorem c187 : goal 29 536740344 7 16 3 2 3 [448, 56] :=
  @splitRule 29 536740344 7 15 3 2 3 [448, 56] 393216 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p129 (by decide) (by decide) (by decide)) c186

theorem c188 : goal 29 536740344 5 11 3 2 3 [1835008, 131080, 448, 56] :=
  @splitRule 29 536740344 5 10 3 2 3 [1835008, 131080, 448, 56] 2097216 (by decide +kernel) p135 p136

theorem c189 : goal 29 536740344 5 12 4 3 3 [131080, 448, 56] :=
  @splitRule 29 536740344 5 11 4 3 3 [131080, 448, 56] 1835008 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p134 (by decide) (by decide) (by decide)) c188

theorem c190 : goal 29 536740344 5 13 4 3 3 [448, 56] :=
  @splitRule 29 536740344 5 12 4 3 3 [448, 56] 131080 (by decide +kernel) p133 c189

theorem c191 : goal 29 536805880 6 14 4 3 3 [196608, 448, 56] :=
  @pairRule 29 536805880 5 13 4 3 3 [196608, 448, 56] 16 17 (by decide) rfl c190

theorem c192 : goal 29 536805880 6 15 4 3 3 [448, 56] :=
  @splitRule 29 536805880 6 14 4 3 3 [448, 56] 196608 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c185 (by decide) (by decide) (by decide)) c191

theorem c193 : goal 29 536838648 7 16 4 3 3 [98304, 448, 56] :=
  @pairRule 29 536838648 6 15 4 3 3 [98304, 448, 56] 15 16 (by decide) rfl c192

theorem c194 : goal 29 536838648 7 17 4 3 3 [448, 56] :=
  @splitRule 29 536838648 7 16 4 3 3 [448, 56] 98304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c187 (by decide) (by decide) (by decide)) c193

theorem c195 : goal 29 536838652 8 18 4 3 3 [32772, 448, 56] :=
  @pairRule 29 536838652 7 17 4 3 3 [32772, 448, 56] 2 15 (by decide) rfl c194

theorem c196 : goal 29 536838652 8 19 4 3 3 [448, 56] :=
  @splitRule 29 536838652 8 18 4 3 3 [448, 56] 32772 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p128 (by decide) (by decide) (by decide)) c195

theorem c197 : goal 29 536838654 9 20 4 3 3 [448, 56, 7] :=
  @pairRule 29 536838654 8 19 4 3 3 [448, 56, 7] 1 2 (by decide) rfl c196

theorem c198 : goal 29 536838624 5 14 4 3 3 [448] :=
  @splitRule 29 536838624 5 13 4 3 3 [448] 32800 (by decide +kernel) p139 p140

theorem c199 : goal 29 536838628 6 15 4 3 3 [36, 448] :=
  @pairRule 29 536838628 5 14 4 3 3 [36, 448] 2 5 (by decide) rfl c198

theorem c200 : goal 29 536838628 6 16 4 3 3 [448] :=
  @splitRule 29 536838628 6 15 4 3 3 [448] 36 (by decide +kernel) p138 c199

theorem c201 : goal 29 536838630 7 17 4 3 3 [6, 448] :=
  @pairRule 29 536838630 6 16 4 3 3 [6, 448] 1 2 (by decide) rfl c200

theorem c202 : goal 29 536838630 7 18 4 3 3 [448] :=
  @splitRule 29 536838630 7 17 4 3 3 [448] 6 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p137 (by decide) (by decide) (by decide)) c201

theorem c203 : goal 29 536838646 8 19 4 3 3 [448, 56] :=
  @pairRule 29 536838646 7 18 4 3 3 [448, 56] 4 5 (by decide) rfl c202

theorem c204 : goal 29 536838480 5 11 5 3 3 [229376, 272, 80, 448] :=
  @splitRule 29 536838480 5 10 5 3 3 [229376, 272, 80, 448] 294912 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p146 (by decide) (by decide) (by decide)) p147

theorem c205 : goal 29 536838480 5 12 6 4 3 [272, 80, 448] :=
  @splitRule 29 536838480 5 11 6 4 3 [272, 80, 448] 229376 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p145 (by decide) (by decide) (by decide)) c204

theorem c206 : goal 29 536838480 5 13 6 4 3 [80, 448] :=
  @splitRule 29 536838480 5 12 6 4 3 [80, 448] 272 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p144 (by decide) (by decide) (by decide)) c205

theorem c207 : goal 29 536838640 5 13 5 4 3 [160, 80, 448] :=
  @splitRule 29 536838640 5 12 5 4 3 [160, 80, 448] 98560 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p148 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 3) p149 (by decide) (by decide) (by decide))

theorem c208 : goal 29 536838640 5 14 6 4 3 [80, 448] :=
  @splitRule 29 536838640 5 13 6 4 3 [80, 448] 160 (by decide +kernel) c206 (expand (k' := 6) (z' := 4) (w' := 3) c207 (by decide) (by decide) (by decide))

theorem c209 : goal 29 536838640 5 15 6 4 3 [448] :=
  @splitRule 29 536838640 5 14 6 4 3 [448] 80 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p143 (by decide) (by decide) (by decide)) c208

theorem c210 : goal 29 536838644 6 16 6 4 3 [20, 448] :=
  @pairRule 29 536838644 5 15 6 4 3 [20, 448] 2 4 (by decide) rfl c209

theorem c211 : goal 29 536838644 6 17 6 4 3 [448] :=
  @splitRule 29 536838644 6 16 6 4 3 [448] 20 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p142 (by decide) (by decide) (by decide)) c210

theorem c212 : goal 29 536838646 7 18 6 4 3 [6, 448] :=
  @pairRule 29 536838646 6 17 6 4 3 [6, 448] 1 2 (by decide) rfl c211

theorem c213 : goal 29 536838646 7 19 6 4 3 [448] :=
  @splitRule 29 536838646 7 18 6 4 3 [448] 6 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p141 (by decide) (by decide) (by decide)) c212

theorem c214 : goal 29 536838654 8 19 6 4 3 [8, 448, 56] :=
  @pinRule 29 536838654 7 19 6 4 3 [8, 448, 56] 3 rfl c213

theorem c215 : goal 29 536838654 8 20 6 4 3 [448, 56] :=
  @splitRule 29 536838654 8 19 6 4 3 [448, 56] 8 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c203 (by decide) (by decide) (by decide)) c214

theorem c216 : goal 29 536838655 9 20 6 4 3 [1, 448, 56, 7] :=
  @pinRule 29 536838655 8 20 6 4 3 [1, 448, 56, 7] 0 rfl c215

theorem c217 : goal 29 536838655 9 21 6 4 3 [448, 56, 7] :=
  @splitRule 29 536838655 9 20 6 4 3 [448, 56, 7] 1 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c197 (by decide) (by decide) (by decide)) c216

theorem c218 : goal 29 532705788 7 15 2 2 3 [28672, 448, 56] :=
  @splitRule 29 532705788 7 14 2 2 3 [28672, 448, 56] 8 (by decide +kernel) p151 p152

theorem c219 : goal 29 532705790 8 16 2 2 3 [28672, 448, 56, 7] :=
  @pairRule 29 532705790 7 15 2 2 3 [28672, 448, 56, 7] 1 2 (by decide) rfl c218

theorem c220 : goal 29 522220029 7 11 1 1 3 [33554440, 16777220, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 522220029 7 10 1 1 3 [33554440, 16777220, 2097153, 28672, 448, 56, 7] 67108928 (by decide +kernel) p156 p157

theorem c221 : goal 29 522220029 7 12 1 1 3 [16777220, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 522220029 7 11 1 1 3 [16777220, 2097153, 28672, 448, 56, 7] 33554440 (by decide +kernel) p155 c220

theorem c222 : goal 29 522220029 7 13 1 1 3 [2097153, 28672, 448, 56, 7] :=
  @splitRule 29 522220029 7 12 1 1 3 [2097153, 28672, 448, 56, 7] 16777220 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p154 (by decide) (by decide) (by decide)) c221

theorem c223 : goal 29 530608637 8 14 1 1 3 [25165824, 2097153, 28672, 448, 56, 7] :=
  @pairRule 29 530608637 7 13 1 1 3 [25165824, 2097153, 28672, 448, 56, 7] 23 24 (by decide) rfl c222

theorem c224 : goal 29 530608637 8 15 1 1 3 [2097153, 28672, 448, 56, 7] :=
  @splitRule 29 530608637 8 14 1 1 3 [2097153, 28672, 448, 56, 7] 25165824 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p153 (by decide) (by decide) (by decide)) c223

theorem c225 : goal 29 520122855 5 11 2 2 3 [28672, 448, 7] :=
  @splitRule 29 520122855 5 10 2 2 3 [28672, 448, 7] 33 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p160 (by decide) (by decide) (by decide)) p161

theorem c226 : goal 29 524317159 6 11 2 2 3 [4194304, 4194306, 28672, 448, 7] :=
  @pinRule 29 524317159 5 11 2 2 3 [4194304, 4194306, 28672, 448, 7] 22 rfl c225

theorem c227 : goal 29 524317159 6 12 2 2 3 [4194306, 28672, 448, 7] :=
  @splitRule 29 524317159 6 11 2 2 3 [4194306, 28672, 448, 7] 4194304 (by decide +kernel) p159 c226

theorem c228 : goal 29 526414311 7 12 2 2 3 [2097152, 4194306, 2097153, 28672, 448, 7] :=
  @pinRule 29 526414311 6 12 2 2 3 [2097152, 4194306, 2097153, 28672, 448, 7] 21 rfl c227

theorem c229 : goal 29 526414311 7 13 2 2 3 [4194306, 2097153, 28672, 448, 7] :=
  @splitRule 29 526414311 7 12 2 2 3 [4194306, 2097153, 28672, 448, 7] 2097152 (by decide +kernel) p158 c228

theorem c230 : goal 29 526414327 8 14 2 2 3 [4194306, 2097153, 28672, 448, 56, 7] :=
  @pairRule 29 526414327 7 13 2 2 3 [4194306, 2097153, 28672, 448, 56, 7] 4 5 (by decide) rfl c229

theorem c231 : goal 29 515928383 6 10 1 1 3 [257, 8388616, 4194306, 28672, 56, 7] :=
  @splitRule 29 515928383 6 9 1 1 3 [257, 8388616, 4194306, 28672, 56, 7] 33558528 (by decide +kernel) p164 p165

theorem c232 : goal 29 515928383 6 11 1 1 3 [8388616, 4194306, 28672, 56, 7] :=
  @splitRule 29 515928383 6 10 1 1 3 [8388616, 4194306, 28672, 56, 7] 257 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p163 (by decide) (by decide) (by decide)) c231

theorem c233 : goal 29 518025535 7 11 1 1 3 [2097152, 8388616, 4194306, 2097153, 28672, 56, 7] :=
  @pinRule 29 518025535 6 11 1 1 3 [2097152, 8388616, 4194306, 2097153, 28672, 56, 7] 21 rfl c232

theorem c234 : goal 29 518025535 7 12 2 2 3 [8388616, 4194306, 2097153, 28672, 56, 7] :=
  @splitRule 29 518025535 7 11 2 2 3 [8388616, 4194306, 2097153, 28672, 56, 7] 2097152 (by decide +kernel) p162 (expand (k' := 2) (z' := 2) (w' := 3) c233 (by decide) (by decide) (by decide))

theorem c235 : goal 29 518025663 8 13 2 2 3 [8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @pairRule 29 518025663 7 12 2 2 3 [8388616, 4194306, 2097153, 28672, 448, 56, 7] 7 8 (by decide) rfl c234

theorem c236 : goal 29 534802799 8 9 1 1 3 [67108868, 67112960, 33554464, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802799 8 8 1 1 3 [67108868, 67112960, 33554464, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 136314880 (by decide +kernel) p169 p170

theorem c237 : goal 29 534802799 8 10 1 1 3 [67112960, 33554464, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802799 8 9 1 1 3 [67112960, 33554464, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 67108868 (by decide +kernel) p168 c236

theorem c238 : goal 29 534802799 8 11 1 1 3 [33554464, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802799 8 10 1 1 3 [33554464, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 67112960 (by decide +kernel) p167 c237

theorem c239 : goal 29 534802799 8 12 1 1 3 [16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802799 8 11 1 1 3 [16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 33554464 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p166 (by decide) (by decide) (by decide)) c238

theorem c240 : goal 29 501236223 7 9 1 1 3 [67125252, 144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] :=
  @splitRule 29 501236223 7 8 1 1 3 [67125252, 144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] 8388864 (by decide +kernel) p172 p173

theorem c241 : goal 29 501236223 7 10 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] :=
  @splitRule 29 501236223 7 9 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] 67125252 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) p171 (by decide) (by decide) (by decide)) c240

theorem c242 : goal 29 501244415 8 11 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @pairRule 29 501244415 7 10 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 13 14 (by decide) rfl c241

theorem c243 : goal 29 534802943 8 9 1 1 3 [8200, 8388640, 33558528, 144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 8 1 1 3 [8200, 8388640, 33558528, 144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 288 (by decide +kernel) p176 p177

theorem c244 : goal 29 534802943 8 10 1 1 3 [8388640, 33558528, 144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 9 1 1 3 [8388640, 33558528, 144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 8200 (by decide +kernel) p175 c243

theorem c245 : goal 29 534802943 8 11 1 1 3 [33558528, 144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 10 1 1 3 [33558528, 144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 8388640 (by decide +kernel) p174 c244

theorem c246 : goal 29 534802943 8 12 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 11 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 33558528 (by decide +kernel) c242 (expand (k' := 2) (z' := 2) (w' := 3) c245 (by decide) (by decide) (by decide))

theorem c247 : goal 29 534802943 8 13 2 2 3 [16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 12 2 2 3 [16777280, 8388616, 4194306, 2097153, 28672, 448, 56, 7] 144 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c239 (by decide) (by decide) (by decide)) c246

theorem c248 : goal 29 534802943 8 14 2 2 3 [8388616, 4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 13 2 2 3 [8388616, 4194306, 2097153, 28672, 448, 56, 7] 16777280 (by decide +kernel) c235 c247

theorem c249 : goal 29 534802943 8 15 2 2 3 [4194306, 2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 14 2 2 3 [4194306, 2097153, 28672, 448, 56, 7] 8388616 (by decide +kernel) c230 c248

theorem c250 : goal 29 534802943 8 16 2 2 3 [2097153, 28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 15 2 2 3 [2097153, 28672, 448, 56, 7] 4194306 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c224 (by decide) (by decide) (by decide)) c249

theorem c251 : goal 29 534802943 8 17 2 2 3 [28672, 448, 56, 7] :=
  @splitRule 29 534802943 8 16 2 2 3 [28672, 448, 56, 7] 2097153 (by decide +kernel) c219 c250

theorem c252 : goal 29 535851519 9 18 2 2 3 [3145728, 28672, 448, 56, 7] :=
  @pairRule 29 535851519 8 17 2 2 3 [3145728, 28672, 448, 56, 7] 20 21 (by decide) rfl c251

theorem c253 : goal 29 535851519 9 19 2 2 3 [28672, 448, 56, 7] :=
  @splitRule 29 535851519 9 18 2 2 3 [28672, 448, 56, 7] 3145728 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p150 (by decide) (by decide) (by decide)) c252

theorem c254 : goal 29 528511480 5 11 2 2 3 [28672, 448, 56] :=
  @splitRule 29 528511480 5 10 2 2 3 [28672, 448, 56] 8388616 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p179 (by decide) (by decide) (by decide)) p180

theorem c255 : goal 29 532705784 6 12 2 2 3 [12582912, 28672, 448, 56] :=
  @pairRule 29 532705784 5 11 2 2 3 [12582912, 28672, 448, 56] 22 23 (by decide) rfl c254

theorem c256 : goal 29 532705784 6 13 2 2 3 [28672, 448, 56] :=
  @splitRule 29 532705784 6 12 2 2 3 [28672, 448, 56] 12582912 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p178 (by decide) (by decide) (by decide)) c255

theorem c257 : goal 29 534802936 5 10 4 2 3 [4194368, 2097160, 28672, 448, 56] :=
  @splitRule 29 534802936 5 9 4 2 3 [4194368, 2097160, 28672, 448, 56] 8388752 (by decide +kernel) p183 (expand (k' := 3) (z' := 1) (w' := 3) p184 (by decide) (by decide) (by decide))

theorem c258 : goal 29 534802936 5 11 4 2 3 [2097160, 28672, 448, 56] :=
  @splitRule 29 534802936 5 10 4 2 3 [2097160, 28672, 448, 56] 4194368 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p182 (by decide) (by decide) (by decide)) c257

theorem c259 : goal 29 534802936 5 12 4 2 3 [28672, 448, 56] :=
  @splitRule 29 534802936 5 11 4 2 3 [28672, 448, 56] 2097160 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p181 (by decide) (by decide) (by decide)) c258

theorem c260 : goal 29 534802940 6 13 4 2 3 [2097156, 28672, 448, 56] :=
  @pairRule 29 534802940 5 12 4 2 3 [2097156, 28672, 448, 56] 2 21 (by decide) rfl c259

theorem c261 : goal 29 534802940 6 14 4 2 3 [28672, 448, 56] :=
  @splitRule 29 534802940 6 13 4 2 3 [28672, 448, 56] 2097156 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c256 (by decide) (by decide) (by decide)) c260

theorem c262 : goal 29 534802942 7 15 4 2 3 [28672, 448, 56, 7] :=
  @pairRule 29 534802942 6 14 4 2 3 [28672, 448, 56, 7] 1 2 (by decide) rfl c261

theorem c263 : goal 29 470839805 6 11 0 0 3 [1048577, 28672, 448, 56, 7] :=
  @splitRule 29 470839805 6 10 0 0 3 [1048577, 28672, 448, 56, 7] 1048580 (by decide +kernel) p186 p187

theorem c264 : goal 29 504394237 7 12 0 0 3 [100663296, 1048577, 28672, 448, 56, 7] :=
  @pairRule 29 504394237 6 11 0 0 3 [100663296, 1048577, 28672, 448, 56, 7] 25 26 (by decide) rfl c263

theorem c265 : goal 29 504394237 7 13 0 0 3 [1048577, 28672, 448, 56, 7] :=
  @splitRule 29 504394237 7 12 0 0 3 [1048577, 28672, 448, 56, 7] 100663296 (by decide +kernel) p185 c264

theorem c266 : goal 29 520122876 5 11 2 2 3 [28672, 448, 56] :=
  @splitRule 29 520122876 5 10 2 2 3 [28672, 448, 56] 12 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p179 (by decide) (by decide) (by decide)) p188

theorem c267 : goal 29 520122878 6 12 2 2 3 [16777218, 28672, 448, 56] :=
  @pairRule 29 520122878 5 11 2 2 3 [16777218, 28672, 448, 56] 1 24 (by decide) rfl c266

theorem c268 : goal 29 520122879 7 12 2 2 3 [16777218, 1048577, 28672, 448, 56, 7] :=
  @pinRule 29 520122879 6 12 2 2 3 [16777218, 1048577, 28672, 448, 56, 7] 0 rfl c267

theorem c269 : goal 29 520122879 6 10 1 1 3 [67108928, 33554440, 16777218, 28672, 448, 56, 7] :=
  @splitRule 29 520122879 6 9 1 1 3 [67108928, 33554440, 16777218, 28672, 448, 56, 7] 4097 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p191 (by decide) (by decide) (by decide)) p192

theorem c270 : goal 29 520122879 6 11 1 1 3 [33554440, 16777218, 28672, 448, 56, 7] :=
  @splitRule 29 520122879 6 10 1 1 3 [33554440, 16777218, 28672, 448, 56, 7] 67108928 (by decide +kernel) p190 c269

theorem c271 : goal 29 520122879 6 12 1 1 3 [16777218, 28672, 448, 56, 7] :=
  @splitRule 29 520122879 6 11 1 1 3 [16777218, 28672, 448, 56, 7] 33554440 (by decide +kernel) p189 c270

theorem c272 : goal 29 521171455 7 12 1 1 3 [1048576, 16777218, 1048577, 28672, 448, 56, 7] :=
  @pinRule 29 521171455 6 12 1 1 3 [1048576, 16777218, 1048577, 28672, 448, 56, 7] 20 rfl c271

theorem c273 : goal 29 521171455 7 13 2 2 3 [16777218, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 521171455 7 12 2 2 3 [16777218, 1048577, 28672, 448, 56, 7] 1048576 (by decide +kernel) c268 (expand (k' := 2) (z' := 2) (w' := 3) c272 (by decide) (by decide) (by decide))

theorem c274 : goal 29 521171455 7 14 2 2 3 [1048577, 28672, 448, 56, 7] :=
  @splitRule 29 521171455 7 13 2 2 3 [1048577, 28672, 448, 56, 7] 16777218 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c265 (by decide) (by decide) (by decide)) c273

theorem c275 : goal 29 519074279 6 10 2 2 3 [34, 96, 14680064, 1048577, 28672, 448, 7] :=
  @splitRule 29 519074279 6 9 2 2 3 [34, 96, 14680064, 1048577, 28672, 448, 7] 33554434 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p195 (by decide) (by decide) (by decide)) p196

theorem c276 : goal 29 519074279 6 11 2 2 3 [96, 14680064, 1048577, 28672, 448, 7] :=
  @splitRule 29 519074279 6 10 2 2 3 [96, 14680064, 1048577, 28672, 448, 7] 34 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p194 (by decide) (by decide) (by decide)) c275

theorem c277 : goal 29 519074279 6 12 2 2 3 [14680064, 1048577, 28672, 448, 7] :=
  @splitRule 29 519074279 6 11 2 2 3 [14680064, 1048577, 28672, 448, 7] 96 (by decide +kernel) p193 c276

theorem c278 : goal 29 519074295 7 13 2 2 3 [14680064, 1048577, 28672, 448, 56, 7] :=
  @pairRule 29 519074295 6 12 2 2 3 [14680064, 1048577, 28672, 448, 56, 7] 4 5 (by decide) rfl c277

theorem c279 : goal 29 502297069 7 11 2 2 3 [67108928, 16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 502297069 7 10 2 2 3 [67108928, 16777224, 14680064, 1048577, 28672, 448, 56, 7] 135266308 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) p198 (by decide) (by decide) (by decide)) p199

theorem c280 : goal 29 502297069 7 12 2 2 3 [16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 502297069 7 11 2 2 3 [16777224, 14680064, 1048577, 28672, 448, 56, 7] 67108928 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p197 (by decide) (by decide) (by decide)) c279

theorem c281 : goal 29 535851499 7 10 1 1 3 [96, 33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851499 7 9 1 1 3 [96, 33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] 1048704 (by decide +kernel) p201 (expand (k' := 1) (z' := 1) (w' := 3) p202 (by decide) (by decide) (by decide))

theorem c282 : goal 29 535851499 7 11 1 1 3 [33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851499 7 10 1 1 3 [33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] 96 (by decide +kernel) p200 c281

theorem c283 : goal 29 535851519 7 10 2 2 3 [66, 20, 33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 9 2 2 3 [66, 20, 33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] 1048578 (by decide +kernel) p204 (expand (k' := 2) (z' := 2) (w' := 3) p205 (by decide) (by decide) (by decide))

theorem c284 : goal 29 535851519 7 11 2 2 3 [20, 33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 10 2 2 3 [20, 33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] 66 (by decide +kernel) p203 c283

theorem c285 : goal 29 535851519 7 12 2 2 3 [33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 11 2 2 3 [33554450, 16777224, 14680064, 1048577, 28672, 448, 56, 7] 20 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c282 (by decide) (by decide) (by decide)) c284

theorem c286 : goal 29 535851519 7 13 3 3 3 [16777224, 14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 12 3 3 3 [16777224, 14680064, 1048577, 28672, 448, 56, 7] 33554450 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 3) c280 (by decide) (by decide) (by decide)) c285

theorem c287 : goal 29 535851519 7 14 3 3 3 [14680064, 1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 13 3 3 3 [14680064, 1048577, 28672, 448, 56, 7] 16777224 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) c278 (by decide) (by decide) (by decide)) c286

theorem c288 : goal 29 535851519 7 15 4 4 3 [1048577, 28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 14 4 4 3 [1048577, 28672, 448, 56, 7] 14680064 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 3) c274 (by decide) (by decide) (by decide)) c287

theorem c289 : goal 29 535851519 7 16 4 4 3 [28672, 448, 56, 7] :=
  @splitRule 29 535851519 7 15 4 4 3 [28672, 448, 56, 7] 1048577 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c262 (by decide) (by decide) (by decide)) c288

theorem c290 : goal 29 536375807 8 17 4 4 3 [1572864, 28672, 448, 56, 7] :=
  @pairRule 29 536375807 7 16 4 4 3 [1572864, 28672, 448, 56, 7] 19 20 (by decide) rfl c289

theorem c291 : goal 29 536375807 8 18 4 4 3 [28672, 448, 56, 7] :=
  @splitRule 29 536375807 8 17 4 4 3 [28672, 448, 56, 7] 1572864 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c251 (by decide) (by decide) (by decide)) c290

theorem c292 : goal 29 536637951 9 19 4 4 3 [786432, 28672, 448, 56, 7] :=
  @pairRule 29 536637951 8 18 4 4 3 [786432, 28672, 448, 56, 7] 18 19 (by decide) rfl c291

theorem c293 : goal 29 536637951 9 20 4 4 3 [28672, 448, 56, 7] :=
  @splitRule 29 536637951 9 19 4 4 3 [28672, 448, 56, 7] 786432 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c253 (by decide) (by decide) (by decide)) c292

theorem c294 : goal 29 536604672 5 12 3 2 3 [229376, 28672] :=
  @splitRule 29 536604672 5 11 3 2 3 [229376, 28672] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p207 (by decide) (by decide) (by decide)) p208

theorem c295 : goal 29 536604928 6 13 3 2 3 [524544, 229376, 28672] :=
  @pairRule 29 536604928 5 12 3 2 3 [524544, 229376, 28672] 8 19 (by decide) rfl c294

theorem c296 : goal 29 536604928 6 14 3 2 3 [229376, 28672] :=
  @splitRule 29 536604928 6 13 3 2 3 [229376, 28672] 524544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p206 (by decide) (by decide) (by decide)) c295

theorem c297 : goal 29 536605056 7 15 3 2 3 [229376, 28672, 448] :=
  @pairRule 29 536605056 6 14 3 2 3 [229376, 28672, 448] 7 8 (by decide) rfl c296

theorem c298 : goal 29 536068576 6 10 3 2 3 [65792, 1081344, 16512, 96, 229376, 448] :=
  @splitRule 29 536068576 6 9 3 2 3 [65792, 1081344, 16512, 96, 229376, 448] 6422528 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p212 (by decide) (by decide) (by decide)) p213

theorem c299 : goal 29 536068576 6 11 3 3 3 [1081344, 16512, 96, 229376, 448] :=
  @splitRule 29 536068576 6 10 3 3 3 [1081344, 16512, 96, 229376, 448] 65792 (by decide +kernel) p211 (expand (k' := 3) (z' := 3) (w' := 3) c298 (by decide) (by decide) (by decide))

theorem c300 : goal 29 536068576 6 12 3 3 3 [16512, 96, 229376, 448] :=
  @splitRule 29 536068576 6 11 3 3 3 [16512, 96, 229376, 448] 1081344 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p210 (by decide) (by decide) (by decide)) c299

theorem c301 : goal 29 536068576 6 13 3 3 3 [96, 229376, 448] :=
  @splitRule 29 536068576 6 12 3 3 3 [96, 229376, 448] 16512 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p209 (by decide) (by decide) (by decide)) c300

theorem c302 : goal 29 536076768 7 14 3 3 3 [96, 229376, 28672, 448] :=
  @pairRule 29 536076768 6 13 3 3 3 [96, 229376, 28672, 448] 13 14 (by decide) rfl c301

theorem c303 : goal 29 536596832 7 9 3 2 3 [4194560, 81920, 2129920, 1048608, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536596832 7 8 3 2 3 [4194560, 81920, 2129920, 1048608, 528384, 96, 229376, 28672, 448] 655360 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p218 (by decide) (by decide) (by decide)) p219

theorem c304 : goal 29 536596832 7 10 3 2 3 [81920, 2129920, 1048608, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536596832 7 9 3 2 3 [81920, 2129920, 1048608, 528384, 96, 229376, 28672, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p217 (by decide) (by decide) (by decide)) c303

theorem c305 : goal 29 536596832 7 11 3 3 3 [2129920, 1048608, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536596832 7 10 3 3 3 [2129920, 1048608, 528384, 96, 229376, 28672, 448] 81920 (by decide +kernel) p216 (expand (k' := 3) (z' := 3) (w' := 3) c304 (by decide) (by decide) (by decide))

theorem c306 : goal 29 536596832 7 12 3 3 3 [1048608, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536596832 7 11 3 3 3 [1048608, 528384, 96, 229376, 28672, 448] 2129920 (by decide +kernel) p215 c305

theorem c307 : goal 29 536596832 7 13 3 3 3 [528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536596832 7 12 3 3 3 [528384, 96, 229376, 28672, 448] 1048608 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p214 (by decide) (by decide) (by decide)) c306

theorem c308 : goal 29 535458272 6 9 4 3 3 [131328, 6422528, 8320, 528384, 96, 28672, 448] :=
  @splitRule 29 535458272 6 8 4 3 3 [131328, 6422528, 8320, 528384, 96, 28672, 448] 10502144 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p222 (by decide) (by decide) (by decide)) p223

theorem c309 : goal 29 535458272 6 10 4 3 3 [6422528, 8320, 528384, 96, 28672, 448] :=
  @splitRule 29 535458272 6 9 4 3 3 [6422528, 8320, 528384, 96, 28672, 448] 131328 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p221 (by decide) (by decide) (by decide)) c308

theorem c310 : goal 29 535458272 6 11 5 4 3 [8320, 528384, 96, 28672, 448] :=
  @splitRule 29 535458272 6 10 5 4 3 [8320, 528384, 96, 28672, 448] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p220 (by decide) (by decide) (by decide)) c309

theorem c311 : goal 29 535523808 7 12 5 4 3 [8320, 528384, 96, 229376, 28672, 448] :=
  @pairRule 29 535523808 6 11 5 4 3 [8320, 528384, 96, 229376, 28672, 448] 16 17 (by decide) rfl c310

theorem c312 : goal 29 533426656 6 9 4 3 3 [65792, 4390912, 8320, 528384, 96, 28672, 448] :=
  @splitRule 29 533426656 6 8 4 3 3 [65792, 4390912, 8320, 528384, 96, 28672, 448] 8536064 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p225 (by decide) (by decide) (by decide)) p226

theorem c313 : goal 29 533426656 6 10 4 3 3 [4390912, 8320, 528384, 96, 28672, 448] :=
  @splitRule 29 533426656 6 9 4 3 3 [4390912, 8320, 528384, 96, 28672, 448] 65792 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p224 (by decide) (by decide) (by decide)) c312

theorem c314 : goal 29 533426656 6 11 5 4 3 [8320, 528384, 96, 28672, 448] :=
  @splitRule 29 533426656 6 10 5 4 3 [8320, 528384, 96, 28672, 448] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p220 (by decide) (by decide) (by decide)) c313

theorem c315 : goal 29 533459424 7 11 5 4 3 [1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @pinRule 29 533459424 6 11 5 4 3 [1081344, 8320, 528384, 96, 229376, 28672, 448] 15 rfl c314

theorem c316 : goal 29 536604800 6 10 4 3 3 [3145728, 1081344, 8320, 528384, 229376, 28672] :=
  @splitRule 29 536604800 6 9 4 3 3 [3145728, 1081344, 8320, 528384, 229376, 28672] 12599296 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p227 (by decide) (by decide) (by decide)) p228

theorem c317 : goal 29 536604864 7 10 4 3 3 [3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @pinRule 29 536604864 6 10 4 3 3 [3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] 6 rfl c316

theorem c318 : goal 29 532328928 7 9 3 2 3 [288, 3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 532328928 7 8 3 2 3 [288, 3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p229 (by decide) (by decide) (by decide)) p230

theorem c319 : goal 29 536605152 7 9 4 3 3 [4276224, 288, 3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 8 4 3 3 [4276224, 288, 3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p231 (by decide) (by decide) (by decide)) p232

theorem c320 : goal 29 536605152 7 10 5 4 3 [288, 3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 9 5 4 3 [288, 3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] 4276224 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c318 (by decide) (by decide) (by decide)) c319

theorem c321 : goal 29 536605152 7 11 5 4 3 [3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 10 5 4 3 [3145728, 1081344, 8320, 528384, 96, 229376, 28672, 448] 288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c317 (by decide) (by decide) (by decide)) c320

theorem c322 : goal 29 536605152 7 12 5 4 3 [1081344, 8320, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 11 5 4 3 [1081344, 8320, 528384, 96, 229376, 28672, 448] 3145728 (by decide +kernel) c315 c321

theorem c323 : goal 29 536605152 7 13 5 4 3 [8320, 528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 12 5 4 3 [8320, 528384, 96, 229376, 28672, 448] 1081344 (by decide +kernel) c311 c322

theorem c324 : goal 29 536605152 7 14 5 4 3 [528384, 96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 13 5 4 3 [528384, 96, 229376, 28672, 448] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c307 (by decide) (by decide) (by decide)) c323

theorem c325 : goal 29 536605152 7 15 5 4 3 [96, 229376, 28672, 448] :=
  @splitRule 29 536605152 7 14 5 4 3 [96, 229376, 28672, 448] 528384 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c302 (by decide) (by decide) (by decide)) c324

theorem c326 : goal 29 536605152 7 16 5 4 3 [229376, 28672, 448] :=
  @splitRule 29 536605152 7 15 5 4 3 [229376, 28672, 448] 96 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c297 (by decide) (by decide) (by decide)) c325

theorem c327 : goal 29 536605168 8 17 5 4 3 [229376, 28672, 448, 56] :=
  @pairRule 29 536605168 7 16 5 4 3 [229376, 28672, 448, 56] 4 5 (by decide) rfl c326

theorem c328 : goal 29 536068156 6 10 3 2 3 [65568, 1081344, 16400, 12, 229376, 56] :=
  @splitRule 29 536068156 6 9 3 2 3 [65568, 1081344, 16400, 12, 229376, 56] 6422528 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p236 (by decide) (by decide) (by decide)) p237

theorem c329 : goal 29 536068156 6 11 3 3 3 [1081344, 16400, 12, 229376, 56] :=
  @splitRule 29 536068156 6 10 3 3 3 [1081344, 16400, 12, 229376, 56] 65568 (by decide +kernel) p235 (expand (k' := 3) (z' := 3) (w' := 3) c328 (by decide) (by decide) (by decide))

theorem c330 : goal 29 536068156 6 12 3 3 3 [16400, 12, 229376, 56] :=
  @splitRule 29 536068156 6 11 3 3 3 [16400, 12, 229376, 56] 1081344 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p234 (by decide) (by decide) (by decide)) c329

theorem c331 : goal 29 536068156 6 13 3 3 3 [12, 229376, 56] :=
  @splitRule 29 536068156 6 12 3 3 3 [12, 229376, 56] 16400 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p233 (by decide) (by decide) (by decide)) c330

theorem c332 : goal 29 536076348 7 14 3 3 3 [12, 229376, 28672, 56] :=
  @pairRule 29 536076348 6 13 3 3 3 [12, 229376, 28672, 56] 13 14 (by decide) rfl c331

theorem c333 : goal 29 536072492 7 9 3 2 3 [4194308, 65792, 2129920, 1048608, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536072492 7 8 3 2 3 [4194308, 65792, 2129920, 1048608, 4352, 12, 229376, 28672, 56] 147456 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p242 (by decide) (by decide) (by decide)) p243

theorem c334 : goal 29 536072492 7 10 3 2 3 [65792, 2129920, 1048608, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536072492 7 9 3 2 3 [65792, 2129920, 1048608, 4352, 12, 229376, 28672, 56] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p241 (by decide) (by decide) (by decide)) c333

theorem c335 : goal 29 536072492 7 11 3 3 3 [2129920, 1048608, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536072492 7 10 3 3 3 [2129920, 1048608, 4352, 12, 229376, 28672, 56] 65792 (by decide +kernel) p240 (expand (k' := 3) (z' := 3) (w' := 3) c334 (by decide) (by decide) (by decide))

theorem c336 : goal 29 536072492 7 12 3 3 3 [1048608, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536072492 7 11 3 3 3 [1048608, 4352, 12, 229376, 28672, 56] 2129920 (by decide +kernel) p239 c335

theorem c337 : goal 29 536072492 7 13 3 3 3 [4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536072492 7 12 3 3 3 [4352, 12, 229376, 28672, 56] 1048608 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p238 (by decide) (by decide) (by decide)) c336

theorem c338 : goal 29 534933820 6 9 4 3 3 [131104, 6422528, 8208, 4352, 12, 28672, 56] :=
  @splitRule 29 534933820 6 8 4 3 3 [131104, 6422528, 8208, 4352, 12, 28672, 56] 10502144 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p246 (by decide) (by decide) (by decide)) p247

theorem c339 : goal 29 534933820 6 10 4 3 3 [6422528, 8208, 4352, 12, 28672, 56] :=
  @splitRule 29 534933820 6 9 4 3 3 [6422528, 8208, 4352, 12, 28672, 56] 131104 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p245 (by decide) (by decide) (by decide)) c338

theorem c340 : goal 29 534933820 6 11 5 4 3 [8208, 4352, 12, 28672, 56] :=
  @splitRule 29 534933820 6 10 5 4 3 [8208, 4352, 12, 28672, 56] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p244 (by decide) (by decide) (by decide)) c339

theorem c341 : goal 29 534999356 7 12 5 4 3 [8208, 4352, 12, 229376, 28672, 56] :=
  @pairRule 29 534999356 6 11 5 4 3 [8208, 4352, 12, 229376, 28672, 56] 16 17 (by decide) rfl c340

theorem c342 : goal 29 532902204 6 9 4 3 3 [65568, 4390912, 8208, 4352, 12, 28672, 56] :=
  @splitRule 29 532902204 6 8 4 3 3 [65568, 4390912, 8208, 4352, 12, 28672, 56] 8536064 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p249 (by decide) (by decide) (by decide)) p250

theorem c343 : goal 29 532902204 6 10 4 3 3 [4390912, 8208, 4352, 12, 28672, 56] :=
  @splitRule 29 532902204 6 9 4 3 3 [4390912, 8208, 4352, 12, 28672, 56] 65568 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p248 (by decide) (by decide) (by decide)) c342

theorem c344 : goal 29 532902204 6 11 5 4 3 [8208, 4352, 12, 28672, 56] :=
  @splitRule 29 532902204 6 10 5 4 3 [8208, 4352, 12, 28672, 56] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p244 (by decide) (by decide) (by decide)) c343

theorem c345 : goal 29 532934972 7 11 5 4 3 [1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @pinRule 29 532934972 6 11 5 4 3 [1081344, 8208, 4352, 12, 229376, 28672, 56] 15 rfl c344

theorem c346 : goal 29 536059964 6 10 4 3 3 [3145728, 1081344, 8208, 12, 229376, 56] :=
  @splitRule 29 536059964 6 9 4 3 3 [3145728, 1081344, 8208, 12, 229376, 56] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p251 (by decide) (by decide) (by decide)) p252

theorem c347 : goal 29 536064060 7 10 4 3 3 [3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @pinRule 29 536064060 6 10 4 3 3 [3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] 12 rfl c346

theorem c348 : goal 29 531820828 7 9 3 2 3 [16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 531820828 7 8 3 2 3 [16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p253 (by decide) (by decide) (by decide)) p254

theorem c349 : goal 29 536080700 7 8 3 2 3 [25165828, 4259872, 16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 7 3 2 3 [25165828, 4259872, 16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] 131080 (by decide +kernel) p256 (expand (k' := 3) (z' := 2) (w' := 3) p257 (by decide) (by decide) (by decide))

theorem c350 : goal 29 536080700 7 9 4 3 3 [4259872, 16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 8 4 3 3 [4259872, 16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] 25165828 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p255 (by decide) (by decide) (by decide)) c349

theorem c351 : goal 29 536080700 7 10 5 4 3 [16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 9 5 4 3 [16640, 3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] 4259872 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c348 (by decide) (by decide) (by decide)) c350

theorem c352 : goal 29 536080700 7 11 5 4 3 [3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 10 5 4 3 [3145728, 1081344, 8208, 4352, 12, 229376, 28672, 56] 16640 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c347 (by decide) (by decide) (by decide)) c351

theorem c353 : goal 29 536080700 7 12 5 4 3 [1081344, 8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 11 5 4 3 [1081344, 8208, 4352, 12, 229376, 28672, 56] 3145728 (by decide +kernel) c345 c352

theorem c354 : goal 29 536080700 7 13 5 4 3 [8208, 4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 12 5 4 3 [8208, 4352, 12, 229376, 28672, 56] 1081344 (by decide +kernel) c341 c353

theorem c355 : goal 29 536080700 7 14 5 4 3 [4352, 12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 13 5 4 3 [4352, 12, 229376, 28672, 56] 8208 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c337 (by decide) (by decide) (by decide)) c354

theorem c356 : goal 29 536080700 7 15 5 4 3 [12, 229376, 28672, 56] :=
  @splitRule 29 536080700 7 14 5 4 3 [12, 229376, 28672, 56] 4352 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c332 (by decide) (by decide) (by decide)) c355

theorem c357 : goal 29 536080828 8 16 5 4 3 [12, 229376, 28672, 448, 56] :=
  @pairRule 29 536080828 7 15 5 4 3 [12, 229376, 28672, 448, 56] 7 8 (by decide) rfl c356

theorem c358 : goal 29 535544172 7 9 3 2 3 [4210688, 65792, 2129920, 16416, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544172 7 8 3 2 3 [4210688, 65792, 2129920, 16416, 524352, 12, 229376, 448, 56] 655360 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p262 (by decide) (by decide) (by decide)) p263

theorem c359 : goal 29 535544172 7 10 3 2 3 [65792, 2129920, 16416, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544172 7 9 3 2 3 [65792, 2129920, 16416, 524352, 12, 229376, 448, 56] 4210688 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p261 (by decide) (by decide) (by decide)) c358

theorem c360 : goal 29 535544172 7 11 3 3 3 [2129920, 16416, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544172 7 10 3 3 3 [2129920, 16416, 524352, 12, 229376, 448, 56] 65792 (by decide +kernel) p260 (expand (k' := 3) (z' := 3) (w' := 3) c359 (by decide) (by decide) (by decide))

theorem c361 : goal 29 535544172 7 12 3 3 3 [16416, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544172 7 11 3 3 3 [16416, 524352, 12, 229376, 448, 56] 2129920 (by decide +kernel) p259 c360

theorem c362 : goal 29 535544172 7 13 3 3 3 [524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544172 7 12 3 3 3 [524352, 12, 229376, 448, 56] 16416 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p258 (by decide) (by decide) (by decide)) c361

theorem c363 : goal 29 535429628 6 9 4 3 3 [131104, 6422528, 144, 524352, 12, 448, 56] :=
  @splitRule 29 535429628 6 8 4 3 3 [131104, 6422528, 144, 524352, 12, 448, 56] 10486016 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p266 (by decide) (by decide) (by decide)) p267

theorem c364 : goal 29 535429628 6 10 4 3 3 [6422528, 144, 524352, 12, 448, 56] :=
  @splitRule 29 535429628 6 9 4 3 3 [6422528, 144, 524352, 12, 448, 56] 131104 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p265 (by decide) (by decide) (by decide)) c363

theorem c365 : goal 29 535429628 6 11 5 4 3 [144, 524352, 12, 448, 56] :=
  @splitRule 29 535429628 6 10 5 4 3 [144, 524352, 12, 448, 56] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p264 (by decide) (by decide) (by decide)) c364

theorem c366 : goal 29 535495164 7 12 5 4 3 [144, 524352, 12, 229376, 448, 56] :=
  @pairRule 29 535495164 6 11 5 4 3 [144, 524352, 12, 229376, 448, 56] 16 17 (by decide) rfl c365

theorem c367 : goal 29 533398012 6 9 4 3 3 [65568, 4390912, 144, 524352, 12, 448, 56] :=
  @splitRule 29 533398012 6 8 4 3 3 [65568, 4390912, 144, 524352, 12, 448, 56] 8519936 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p269 (by decide) (by decide) (by decide)) p270

theorem c368 : goal 29 533398012 6 10 4 3 3 [4390912, 144, 524352, 12, 448, 56] :=
  @splitRule 29 533398012 6 9 4 3 3 [4390912, 144, 524352, 12, 448, 56] 65568 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p268 (by decide) (by decide) (by decide)) c367

theorem c369 : goal 29 533398012 6 11 5 4 3 [144, 524352, 12, 448, 56] :=
  @splitRule 29 533398012 6 10 5 4 3 [144, 524352, 12, 448, 56] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p264 (by decide) (by decide) (by decide)) c368

theorem c370 : goal 29 533430780 7 11 5 4 3 [49152, 144, 524352, 12, 229376, 448, 56] :=
  @pinRule 29 533430780 6 11 5 4 3 [49152, 144, 524352, 12, 229376, 448, 56] 15 rfl c369

theorem c371 : goal 29 535544272 6 10 4 3 3 [2113536, 49152, 144, 524352, 229376, 448] :=
  @splitRule 29 535544272 6 9 4 3 3 [2113536, 49152, 144, 524352, 229376, 448] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p271 (by decide) (by decide) (by decide)) p272

theorem c372 : goal 29 535544280 7 10 4 3 3 [2113536, 49152, 144, 524352, 12, 229376, 448, 56] :=
  @pinRule 29 535544280 6 10 4 3 3 [2113536, 49152, 144, 524352, 12, 229376, 448, 56] 3 rfl c371

theorem c373 : goal 29 531284220 7 9 3 2 3 [36, 2113536, 49152, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 531284220 7 8 3 2 3 [36, 2113536, 49152, 144, 524352, 12, 229376, 448, 56] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p273 (by decide) (by decide) (by decide)) p274

theorem c374 : goal 29 535544316 7 9 4 3 3 [4260096, 36, 2113536, 49152, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544316 7 8 4 3 3 [4260096, 36, 2113536, 49152, 144, 524352, 12, 229376, 448, 56] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p275 (by decide) (by decide) (by decide)) p276

theorem c375 : goal 29 535544316 7 10 5 4 3 [36, 2113536, 49152, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544316 7 9 5 4 3 [36, 2113536, 49152, 144, 524352, 12, 229376, 448, 56] 4260096 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c373 (by decide) (by decide) (by decide)) c374

theorem c376 : goal 29 535544316 7 11 5 4 3 [2113536, 49152, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544316 7 10 5 4 3 [2113536, 49152, 144, 524352, 12, 229376, 448, 56] 36 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c372 (by decide) (by decide) (by decide)) c375

theorem c377 : goal 29 535544316 7 12 5 4 3 [49152, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544316 7 11 5 4 3 [49152, 144, 524352, 12, 229376, 448, 56] 2113536 (by decide +kernel) c370 c376

theorem c378 : goal 29 535544316 7 13 5 4 3 [144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544316 7 12 5 4 3 [144, 524352, 12, 229376, 448, 56] 49152 (by decide +kernel) c366 c377

theorem c379 : goal 29 535544316 7 14 5 4 3 [524352, 12, 229376, 448, 56] :=
  @splitRule 29 535544316 7 13 5 4 3 [524352, 12, 229376, 448, 56] 144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c362 (by decide) (by decide) (by decide)) c378

theorem c380 : goal 29 535552508 8 15 5 4 3 [524352, 12, 229376, 28672, 448, 56] :=
  @pairRule 29 535552508 7 14 5 4 3 [524352, 12, 229376, 28672, 448, 56] 13 14 (by decide) rfl c379

theorem c381 : goal 29 534278640 6 9 4 3 3 [272, 4194352, 8320, 1052672, 524352, 28672, 448] :=
  @splitRule 29 534278640 6 8 4 3 3 [272, 4194352, 8320, 1052672, 524352, 28672, 448] 8405024 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p280 (by decide) (by decide) (by decide)) p281

theorem c382 : goal 29 534278640 6 10 4 3 3 [4194352, 8320, 1052672, 524352, 28672, 448] :=
  @splitRule 29 534278640 6 9 4 3 3 [4194352, 8320, 1052672, 524352, 28672, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p279 (by decide) (by decide) (by decide)) c381

theorem c383 : goal 29 534278640 6 11 5 4 3 [8320, 1052672, 524352, 28672, 448] :=
  @splitRule 29 534278640 6 10 5 4 3 [8320, 1052672, 524352, 28672, 448] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p278 (by decide) (by decide) (by decide)) c382

theorem c384 : goal 29 534278640 6 12 5 4 3 [1052672, 524352, 28672, 448] :=
  @splitRule 29 534278640 6 11 5 4 3 [1052672, 524352, 28672, 448] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p277 (by decide) (by decide) (by decide)) c383

theorem c385 : goal 29 534278648 7 12 5 4 3 [1052672, 524352, 12, 28672, 448, 56] :=
  @pinRule 29 534278648 6 12 5 4 3 [1052672, 524352, 12, 28672, 448, 56] 3 rfl c384

theorem c386 : goal 29 534409580 7 9 3 2 3 [4194336, 8448, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409580 7 8 3 2 3 [4194336, 8448, 131076, 1052672, 524352, 12, 28672, 448, 56] 540672 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p284 (by decide) (by decide) (by decide)) p285

theorem c387 : goal 29 534409580 7 10 3 2 3 [8448, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409580 7 9 3 2 3 [8448, 131076, 1052672, 524352, 12, 28672, 448, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p283 (by decide) (by decide) (by decide)) c386

theorem c388 : goal 29 534409580 7 11 3 3 3 [131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409580 7 10 3 3 3 [131076, 1052672, 524352, 12, 28672, 448, 56] 8448 (by decide +kernel) p282 (expand (k' := 3) (z' := 3) (w' := 3) c387 (by decide) (by decide) (by decide))

theorem c389 : goal 29 534270456 6 9 3 2 3 [12583168, 144, 1052672, 524352, 28672, 448, 56] :=
  @splitRule 29 534270456 6 8 3 2 3 [12583168, 144, 1052672, 524352, 28672, 448, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p287 (by decide) (by decide) (by decide)) p288

theorem c390 : goal 29 534270456 6 10 4 3 3 [144, 1052672, 524352, 28672, 448, 56] :=
  @splitRule 29 534270456 6 9 4 3 3 [144, 1052672, 524352, 28672, 448, 56] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p286 (by decide) (by decide) (by decide)) c389

theorem c391 : goal 29 534270460 7 10 4 3 3 [144, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @pinRule 29 534270460 6 10 4 3 3 [144, 131076, 1052672, 524352, 12, 28672, 448, 56] 2 rfl c390

theorem c392 : goal 29 533356796 6 9 3 2 3 [139264, 144, 131076, 524352, 12, 448, 56] :=
  @splitRule 29 533356796 6 8 3 2 3 [139264, 144, 131076, 524352, 12, 448, 56] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p289 (by decide) (by decide) (by decide)) p290

theorem c393 : goal 29 533360892 7 9 3 2 3 [139264, 144, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @pinRule 29 533360892 6 9 3 2 3 [139264, 144, 131076, 1052672, 524352, 12, 28672, 448, 56] 12 rfl c392

theorem c394 : goal 29 534409724 7 9 3 2 3 [1048832, 139264, 144, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409724 7 8 3 2 3 [1048832, 139264, 144, 131076, 1052672, 524352, 12, 28672, 448, 56] 524320 (by decide +kernel) p291 p292

theorem c395 : goal 29 534409724 7 10 3 2 3 [139264, 144, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409724 7 9 3 2 3 [139264, 144, 131076, 1052672, 524352, 12, 28672, 448, 56] 1048832 (by decide +kernel) c393 c394

theorem c396 : goal 29 534409724 7 11 4 3 3 [144, 131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409724 7 10 4 3 3 [144, 131076, 1052672, 524352, 12, 28672, 448, 56] 139264 (by decide +kernel) c391 (expand (k' := 4) (z' := 3) (w' := 3) c395 (by decide) (by decide) (by decide))

theorem c397 : goal 29 534409724 7 12 4 3 3 [131076, 1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409724 7 11 4 3 3 [131076, 1052672, 524352, 12, 28672, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c388 (by decide) (by decide) (by decide)) c396

theorem c398 : goal 29 534409724 7 13 5 4 3 [1052672, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 534409724 7 12 5 4 3 [1052672, 524352, 12, 28672, 448, 56] 131076 (by decide +kernel) c385 (expand (k' := 5) (z' := 4) (w' := 3) c397 (by decide) (by decide) (by decide))

theorem c399 : goal 29 534475260 8 14 5 4 3 [1052672, 524352, 12, 229376, 28672, 448, 56] :=
  @pairRule 29 534475260 7 13 5 4 3 [1052672, 524352, 12, 229376, 28672, 448, 56] 16 17 (by decide) rfl c398

theorem c400 : goal 29 536080768 6 9 4 3 3 [16512, 4194688, 73728, 2129920, 1052672, 229376, 28672] :=
  @splitRule 29 536080768 6 8 4 3 3 [16512, 4194688, 73728, 2129920, 1052672, 229376, 28672] 8519936 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p296 (by decide) (by decide) (by decide)) p297

theorem c401 : goal 29 536080768 6 10 4 3 3 [4194688, 73728, 2129920, 1052672, 229376, 28672] :=
  @splitRule 29 536080768 6 9 4 3 3 [4194688, 73728, 2129920, 1052672, 229376, 28672] 16512 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p295 (by decide) (by decide) (by decide)) c400

theorem c402 : goal 29 536080768 6 11 5 4 3 [73728, 2129920, 1052672, 229376, 28672] :=
  @splitRule 29 536080768 6 10 5 4 3 [73728, 2129920, 1052672, 229376, 28672] 4194688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p294 (by decide) (by decide) (by decide)) c401

theorem c403 : goal 29 536080768 6 12 5 4 3 [2129920, 1052672, 229376, 28672] :=
  @splitRule 29 536080768 6 11 5 4 3 [2129920, 1052672, 229376, 28672] 73728 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p293 (by decide) (by decide) (by decide)) c402

theorem c404 : goal 29 536080832 7 12 5 4 3 [2129920, 1052672, 524352, 229376, 28672, 448] :=
  @pinRule 29 536080832 6 12 5 4 3 [2129920, 1052672, 524352, 229376, 28672, 448] 6 rfl c403

theorem c405 : goal 29 536596804 7 9 3 2 3 [4194560, 81920, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536596804 7 8 3 2 3 [4194560, 81920, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 1179648 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p300 (by decide) (by decide) (by decide)) p301

theorem c406 : goal 29 536596804 7 10 3 2 3 [81920, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536596804 7 9 3 2 3 [81920, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p299 (by decide) (by decide) (by decide)) c405

theorem c407 : goal 29 536596804 7 11 3 3 3 [524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536596804 7 10 3 3 3 [524292, 2129920, 1052672, 524352, 229376, 28672, 448] 81920 (by decide +kernel) p298 (expand (k' := 3) (z' := 3) (w' := 3) c406 (by decide) (by decide) (by decide))

theorem c408 : goal 29 536015296 6 9 3 2 3 [12599296, 8320, 2129920, 1052672, 229376, 28672, 448] :=
  @splitRule 29 536015296 6 8 3 2 3 [12599296, 8320, 2129920, 1052672, 229376, 28672, 448] 4194368 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p303 (by decide) (by decide) (by decide)) p304

theorem c409 : goal 29 536015296 6 10 4 3 3 [8320, 2129920, 1052672, 229376, 28672, 448] :=
  @splitRule 29 536015296 6 9 4 3 3 [8320, 2129920, 1052672, 229376, 28672, 448] 12599296 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p302 (by decide) (by decide) (by decide)) c408

theorem c410 : goal 29 536539584 7 10 4 3 3 [8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @pinRule 29 536539584 6 10 4 3 3 [8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 19 rfl c409

theorem c411 : goal 29 534458820 6 9 3 2 3 [65540, 8320, 524292, 1052672, 524352, 28672, 448] :=
  @splitRule 29 534458820 6 8 3 2 3 [65540, 8320, 524292, 1052672, 524352, 28672, 448] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p305 (by decide) (by decide) (by decide)) p306

theorem c412 : goal 29 534491588 7 9 3 2 3 [65540, 8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @pinRule 29 534491588 6 9 3 2 3 [65540, 8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 15 rfl c411

theorem c413 : goal 29 536605124 7 9 3 2 3 [2113536, 65540, 8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605124 7 8 3 2 3 [2113536, 65540, 8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 1048832 (by decide +kernel) p307 p308

theorem c414 : goal 29 536605124 7 10 3 2 3 [65540, 8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605124 7 9 3 2 3 [65540, 8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 2113536 (by decide +kernel) c412 c413

theorem c415 : goal 29 536605124 7 11 4 3 3 [8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605124 7 10 4 3 3 [8320, 524292, 2129920, 1052672, 524352, 229376, 28672, 448] 65540 (by decide +kernel) c410 (expand (k' := 4) (z' := 3) (w' := 3) c414 (by decide) (by decide) (by decide))

theorem c416 : goal 29 536605124 7 12 4 3 3 [524292, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605124 7 11 4 3 3 [524292, 2129920, 1052672, 524352, 229376, 28672, 448] 8320 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c407 (by decide) (by decide) (by decide)) c415

theorem c417 : goal 29 536605124 7 13 5 4 3 [2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605124 7 12 5 4 3 [2129920, 1052672, 524352, 229376, 28672, 448] 524292 (by decide +kernel) c404 (expand (k' := 5) (z' := 4) (w' := 3) c416 (by decide) (by decide) (by decide))

theorem c418 : goal 29 536605132 8 13 5 4 3 [2129920, 1052672, 524352, 12, 229376, 28672, 448, 56] :=
  @pinRule 29 536605132 7 13 5 4 3 [2129920, 1052672, 524352, 12, 229376, 28672, 448, 56] 3 rfl c417

theorem c419 : goal 29 536596804 6 9 6 4 3 [4259844, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536596804 6 8 6 4 3 [4259844, 2129920, 1052672, 524352, 229376, 28672, 448] 655616 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p310 (by decide) (by decide) (by decide)) p311

theorem c420 : goal 29 536596804 6 10 7 5 3 [2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536596804 6 9 7 5 3 [2129920, 1052672, 524352, 229376, 28672, 448] 4259844 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p309 (by decide) (by decide) (by decide)) c419

theorem c421 : goal 29 536080544 5 9 6 4 3 [8352, 2129920, 1052672, 229376, 28672] :=
  @splitRule 29 536080544 5 8 6 4 3 [8352, 2129920, 1052672, 229376, 28672] 4276224 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p312 (by decide) (by decide) (by decide)) p313

theorem c422 : goal 29 536080608 6 9 6 4 3 [8352, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @pinRule 29 536080608 5 9 6 4 3 [8352, 2129920, 1052672, 524352, 229376, 28672, 448] 6 rfl c421

theorem c423 : goal 29 536605156 6 8 5 2 3 [2113568, 524548, 8352, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605156 6 7 5 2 3 [2113568, 524548, 8352, 2129920, 1052672, 524352, 229376, 28672, 448] 73732 (by decide +kernel) p315 p316

theorem c424 : goal 29 536605156 6 9 6 3 3 [524548, 8352, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605156 6 8 6 3 3 [524548, 8352, 2129920, 1052672, 524352, 229376, 28672, 448] 2113568 (by decide +kernel) p314 c423

theorem c425 : goal 29 536605156 6 10 7 4 3 [8352, 2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605156 6 9 7 4 3 [8352, 2129920, 1052672, 524352, 229376, 28672, 448] 524548 (by decide +kernel) c422 c424

theorem c426 : goal 29 536605156 6 11 8 5 3 [2129920, 1052672, 524352, 229376, 28672, 448] :=
  @splitRule 29 536605156 6 10 8 5 3 [2129920, 1052672, 524352, 229376, 28672, 448] 8352 (by decide +kernel) c420 c425

theorem c427 : goal 29 536605164 7 12 8 5 3 [2129920, 1052672, 524352, 12, 229376, 28672, 448] :=
  @pairRule 29 536605164 6 11 8 5 3 [2129920, 1052672, 524352, 12, 229376, 28672, 448] 3 2 (by decide) rfl c426

theorem c428 : goal 29 536605180 8 13 8 5 3 [48, 2129920, 1052672, 524352, 12, 229376, 28672, 448, 56] :=
  @pairRule 29 536605180 7 12 8 5 3 [48, 2129920, 1052672, 524352, 12, 229376, 28672, 448, 56] 4 5 (by decide) rfl c427

theorem c429 : goal 29 536605180 8 14 8 5 3 [2129920, 1052672, 524352, 12, 229376, 28672, 448, 56] :=
  @splitRule 29 536605180 8 13 8 5 3 [2129920, 1052672, 524352, 12, 229376, 28672, 448, 56] 48 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c418 (by decide) (by decide) (by decide)) c428

theorem c430 : goal 29 536605180 8 15 8 5 3 [1052672, 524352, 12, 229376, 28672, 448, 56] :=
  @splitRule 29 536605180 8 14 8 5 3 [1052672, 524352, 12, 229376, 28672, 448, 56] 2129920 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c399 (by decide) (by decide) (by decide)) c429

theorem c431 : goal 29 536605180 8 16 8 5 3 [524352, 12, 229376, 28672, 448, 56] :=
  @splitRule 29 536605180 8 15 8 5 3 [524352, 12, 229376, 28672, 448, 56] 1052672 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c380 (by decide) (by decide) (by decide)) c430

theorem c432 : goal 29 536605180 8 17 8 5 3 [12, 229376, 28672, 448, 56] :=
  @splitRule 29 536605180 8 16 8 5 3 [12, 229376, 28672, 448, 56] 524352 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c357 (by decide) (by decide) (by decide)) c431

theorem c433 : goal 29 536605180 8 18 8 5 3 [229376, 28672, 448, 56] :=
  @splitRule 29 536605180 8 17 8 5 3 [229376, 28672, 448, 56] 12 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c327 (by decide) (by decide) (by decide)) c432

theorem c434 : goal 29 536605182 9 19 8 5 3 [229376, 28672, 448, 56, 7] :=
  @pairRule 29 536605182 8 18 8 5 3 [229376, 28672, 448, 56, 7] 1 2 (by decide) rfl c433

theorem c435 : goal 29 536330247 6 10 3 2 3 [65540, 1081344, 16386, 262145, 229376, 7] :=
  @splitRule 29 536330247 6 9 3 2 3 [65540, 1081344, 16386, 262145, 229376, 7] 6422528 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p320 (by decide) (by decide) (by decide)) p321

theorem c436 : goal 29 536330247 6 11 3 3 3 [1081344, 16386, 262145, 229376, 7] :=
  @splitRule 29 536330247 6 10 3 3 3 [1081344, 16386, 262145, 229376, 7] 65540 (by decide +kernel) p319 (expand (k' := 3) (z' := 3) (w' := 3) c435 (by decide) (by decide) (by decide))

theorem c437 : goal 29 536330247 6 12 3 3 3 [16386, 262145, 229376, 7] :=
  @splitRule 29 536330247 6 11 3 3 3 [16386, 262145, 229376, 7] 1081344 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p318 (by decide) (by decide) (by decide)) c436

theorem c438 : goal 29 536330247 6 13 3 3 3 [262145, 229376, 7] :=
  @splitRule 29 536330247 6 12 3 3 3 [262145, 229376, 7] 16386 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p317 (by decide) (by decide) (by decide)) c437

theorem c439 : goal 29 536338439 7 14 3 3 3 [262145, 229376, 28672, 7] :=
  @pairRule 29 536338439 6 13 3 3 3 [262145, 229376, 28672, 7] 13 14 (by decide) rfl c438

theorem c440 : goal 29 536334597 7 9 3 2 3 [4456448, 65792, 2129920, 1048580, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536334597 7 8 3 2 3 [4456448, 65792, 2129920, 1048580, 4352, 262145, 229376, 28672, 7] 147456 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p326 (by decide) (by decide) (by decide)) p327

theorem c441 : goal 29 536334597 7 10 3 2 3 [65792, 2129920, 1048580, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536334597 7 9 3 2 3 [65792, 2129920, 1048580, 4352, 262145, 229376, 28672, 7] 4456448 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p325 (by decide) (by decide) (by decide)) c440

theorem c442 : goal 29 536334597 7 11 3 3 3 [2129920, 1048580, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536334597 7 10 3 3 3 [2129920, 1048580, 4352, 262145, 229376, 28672, 7] 65792 (by decide +kernel) p324 (expand (k' := 3) (z' := 3) (w' := 3) c441 (by decide) (by decide) (by decide))

theorem c443 : goal 29 536334597 7 12 3 3 3 [1048580, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536334597 7 11 3 3 3 [1048580, 4352, 262145, 229376, 28672, 7] 2129920 (by decide +kernel) p323 c442

theorem c444 : goal 29 536334597 7 13 3 3 3 [4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536334597 7 12 3 3 3 [4352, 262145, 229376, 28672, 7] 1048580 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p322 (by decide) (by decide) (by decide)) c443

theorem c445 : goal 29 535195911 6 9 4 3 3 [131076, 6422528, 8194, 4352, 262145, 28672, 7] :=
  @splitRule 29 535195911 6 8 4 3 3 [131076, 6422528, 8194, 4352, 262145, 28672, 7] 10502144 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p330 (by decide) (by decide) (by decide)) p331

theorem c446 : goal 29 535195911 6 10 4 3 3 [6422528, 8194, 4352, 262145, 28672, 7] :=
  @splitRule 29 535195911 6 9 4 3 3 [6422528, 8194, 4352, 262145, 28672, 7] 131076 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p329 (by decide) (by decide) (by decide)) c445

theorem c447 : goal 29 535195911 6 11 5 4 3 [8194, 4352, 262145, 28672, 7] :=
  @splitRule 29 535195911 6 10 5 4 3 [8194, 4352, 262145, 28672, 7] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p328 (by decide) (by decide) (by decide)) c446

theorem c448 : goal 29 535261447 7 12 5 4 3 [8194, 4352, 262145, 229376, 28672, 7] :=
  @pairRule 29 535261447 6 11 5 4 3 [8194, 4352, 262145, 229376, 28672, 7] 16 17 (by decide) rfl c447

theorem c449 : goal 29 533164295 6 9 4 3 3 [65540, 4390912, 8194, 4352, 262145, 28672, 7] :=
  @splitRule 29 533164295 6 8 4 3 3 [65540, 4390912, 8194, 4352, 262145, 28672, 7] 8536064 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p333 (by decide) (by decide) (by decide)) p334

theorem c450 : goal 29 533164295 6 10 4 3 3 [4390912, 8194, 4352, 262145, 28672, 7] :=
  @splitRule 29 533164295 6 9 4 3 3 [4390912, 8194, 4352, 262145, 28672, 7] 65540 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p332 (by decide) (by decide) (by decide)) c449

theorem c451 : goal 29 533164295 6 11 5 4 3 [8194, 4352, 262145, 28672, 7] :=
  @splitRule 29 533164295 6 10 5 4 3 [8194, 4352, 262145, 28672, 7] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p328 (by decide) (by decide) (by decide)) c450

theorem c452 : goal 29 533197063 7 11 5 4 3 [1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @pinRule 29 533197063 6 11 5 4 3 [1081344, 8194, 4352, 262145, 229376, 28672, 7] 15 rfl c451

theorem c453 : goal 29 536322055 6 10 4 3 3 [3145728, 1081344, 8194, 262145, 229376, 7] :=
  @splitRule 29 536322055 6 9 4 3 3 [3145728, 1081344, 8194, 262145, 229376, 7] 12582916 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p335 (by decide) (by decide) (by decide)) p336

theorem c454 : goal 29 536326151 7 10 4 3 3 [3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @pinRule 29 536326151 6 10 4 3 3 [3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] 12 rfl c453

theorem c455 : goal 29 532082947 7 9 3 2 3 [16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 532082947 7 8 3 2 3 [16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p337 (by decide) (by decide) (by decide)) p338

theorem c456 : goal 29 536342791 7 8 3 2 3 [25427968, 4259844, 16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 7 3 2 3 [25427968, 4259844, 16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] 131073 (by decide +kernel) p340 (expand (k' := 3) (z' := 2) (w' := 3) p341 (by decide) (by decide) (by decide))

theorem c457 : goal 29 536342791 7 9 4 3 3 [4259844, 16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 8 4 3 3 [4259844, 16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] 25427968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p339 (by decide) (by decide) (by decide)) c456

theorem c458 : goal 29 536342791 7 10 5 4 3 [16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 9 5 4 3 [16640, 3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] 4259844 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c455 (by decide) (by decide) (by decide)) c457

theorem c459 : goal 29 536342791 7 11 5 4 3 [3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 10 5 4 3 [3145728, 1081344, 8194, 4352, 262145, 229376, 28672, 7] 16640 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c454 (by decide) (by decide) (by decide)) c458

theorem c460 : goal 29 536342791 7 12 5 4 3 [1081344, 8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 11 5 4 3 [1081344, 8194, 4352, 262145, 229376, 28672, 7] 3145728 (by decide +kernel) c452 c459

theorem c461 : goal 29 536342791 7 13 5 4 3 [8194, 4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 12 5 4 3 [8194, 4352, 262145, 229376, 28672, 7] 1081344 (by decide +kernel) c448 c460

theorem c462 : goal 29 536342791 7 14 5 4 3 [4352, 262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 13 5 4 3 [4352, 262145, 229376, 28672, 7] 8194 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c444 (by decide) (by decide) (by decide)) c461

theorem c463 : goal 29 536342791 7 15 5 4 3 [262145, 229376, 28672, 7] :=
  @splitRule 29 536342791 7 14 5 4 3 [262145, 229376, 28672, 7] 4352 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c439 (by decide) (by decide) (by decide)) c462

theorem c464 : goal 29 536342919 8 16 5 4 3 [262145, 229376, 28672, 448, 7] :=
  @pairRule 29 536342919 7 15 5 4 3 [262145, 229376, 28672, 448, 7] 7 8 (by decide) rfl c463

theorem c465 : goal 29 535282021 7 9 3 2 3 [4210688, 65792, 2129920, 16388, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282021 7 8 3 2 3 [4210688, 65792, 2129920, 16388, 96, 262145, 229376, 448, 7] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p346 (by decide) (by decide) (by decide)) p347

theorem c466 : goal 29 535282021 7 10 3 2 3 [65792, 2129920, 16388, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282021 7 9 3 2 3 [65792, 2129920, 16388, 96, 262145, 229376, 448, 7] 4210688 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p345 (by decide) (by decide) (by decide)) c465

theorem c467 : goal 29 535282021 7 11 3 3 3 [2129920, 16388, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282021 7 10 3 3 3 [2129920, 16388, 96, 262145, 229376, 448, 7] 65792 (by decide +kernel) p344 (expand (k' := 3) (z' := 3) (w' := 3) c466 (by decide) (by decide) (by decide))

theorem c468 : goal 29 535282021 7 12 3 3 3 [16388, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282021 7 11 3 3 3 [16388, 96, 262145, 229376, 448, 7] 2129920 (by decide +kernel) p343 c467

theorem c469 : goal 29 535282021 7 13 3 3 3 [96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282021 7 12 3 3 3 [96, 262145, 229376, 448, 7] 16388 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p342 (by decide) (by decide) (by decide)) c468

theorem c470 : goal 29 535167463 6 9 4 3 3 [131076, 6422528, 130, 96, 262145, 448, 7] :=
  @splitRule 29 535167463 6 8 4 3 3 [131076, 6422528, 130, 96, 262145, 448, 7] 10486016 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p350 (by decide) (by decide) (by decide)) p351

theorem c471 : goal 29 535167463 6 10 4 3 3 [6422528, 130, 96, 262145, 448, 7] :=
  @splitRule 29 535167463 6 9 4 3 3 [6422528, 130, 96, 262145, 448, 7] 131076 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p349 (by decide) (by decide) (by decide)) c470

theorem c472 : goal 29 535167463 6 11 5 4 3 [130, 96, 262145, 448, 7] :=
  @splitRule 29 535167463 6 10 5 4 3 [130, 96, 262145, 448, 7] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p348 (by decide) (by decide) (by decide)) c471

theorem c473 : goal 29 535232999 7 12 5 4 3 [130, 96, 262145, 229376, 448, 7] :=
  @pairRule 29 535232999 6 11 5 4 3 [130, 96, 262145, 229376, 448, 7] 16 17 (by decide) rfl c472

theorem c474 : goal 29 533135847 6 9 4 3 3 [65540, 4390912, 130, 96, 262145, 448, 7] :=
  @splitRule 29 533135847 6 8 4 3 3 [65540, 4390912, 130, 96, 262145, 448, 7] 8519936 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p353 (by decide) (by decide) (by decide)) p354

theorem c475 : goal 29 533135847 6 10 4 3 3 [4390912, 130, 96, 262145, 448, 7] :=
  @splitRule 29 533135847 6 9 4 3 3 [4390912, 130, 96, 262145, 448, 7] 65540 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p352 (by decide) (by decide) (by decide)) c474

theorem c476 : goal 29 533135847 6 11 5 4 3 [130, 96, 262145, 448, 7] :=
  @splitRule 29 533135847 6 10 5 4 3 [130, 96, 262145, 448, 7] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p348 (by decide) (by decide) (by decide)) c475

theorem c477 : goal 29 533168615 7 11 5 4 3 [49152, 130, 96, 262145, 229376, 448, 7] :=
  @pinRule 29 533168615 6 11 5 4 3 [49152, 130, 96, 262145, 229376, 448, 7] 15 rfl c476

theorem c478 : goal 29 535020002 6 10 4 3 3 [2113536, 49152, 130, 96, 229376, 448] :=
  @splitRule 29 535020002 6 9 4 3 3 [2113536, 49152, 130, 96, 229376, 448] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p355 (by decide) (by decide) (by decide)) p356

theorem c479 : goal 29 535020003 7 10 4 3 3 [2113536, 49152, 130, 96, 262145, 229376, 448, 7] :=
  @pinRule 29 535020003 6 10 4 3 3 [2113536, 49152, 130, 96, 262145, 229376, 448, 7] 0 rfl c478

theorem c480 : goal 29 531022055 7 9 3 2 3 [262148, 2113536, 49152, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 531022055 7 8 3 2 3 [262148, 2113536, 49152, 130, 96, 262145, 229376, 448, 7] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p357 (by decide) (by decide) (by decide)) p358

theorem c481 : goal 29 535282151 7 9 4 3 3 [4260096, 262148, 2113536, 49152, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282151 7 8 4 3 3 [4260096, 262148, 2113536, 49152, 130, 96, 262145, 229376, 448, 7] 25165856 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p359 (by decide) (by decide) (by decide)) p360

theorem c482 : goal 29 535282151 7 10 5 4 3 [262148, 2113536, 49152, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282151 7 9 5 4 3 [262148, 2113536, 49152, 130, 96, 262145, 229376, 448, 7] 4260096 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c480 (by decide) (by decide) (by decide)) c481

theorem c483 : goal 29 535282151 7 11 5 4 3 [2113536, 49152, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282151 7 10 5 4 3 [2113536, 49152, 130, 96, 262145, 229376, 448, 7] 262148 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c479 (by decide) (by decide) (by decide)) c482

theorem c484 : goal 29 535282151 7 12 5 4 3 [49152, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282151 7 11 5 4 3 [49152, 130, 96, 262145, 229376, 448, 7] 2113536 (by decide +kernel) c477 c483

theorem c485 : goal 29 535282151 7 13 5 4 3 [130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282151 7 12 5 4 3 [130, 96, 262145, 229376, 448, 7] 49152 (by decide +kernel) c473 c484

theorem c486 : goal 29 535282151 7 14 5 4 3 [96, 262145, 229376, 448, 7] :=
  @splitRule 29 535282151 7 13 5 4 3 [96, 262145, 229376, 448, 7] 130 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c469 (by decide) (by decide) (by decide)) c485

theorem c487 : goal 29 535290343 8 15 5 4 3 [96, 262145, 229376, 28672, 448, 7] :=
  @pairRule 29 535290343 7 14 5 4 3 [96, 262145, 229376, 28672, 448, 7] 13 14 (by decide) rfl c486

theorem c488 : goal 29 533754342 6 9 4 3 3 [258, 4194310, 8320, 1052672, 96, 28672, 448] :=
  @splitRule 29 533754342 6 8 4 3 3 [258, 4194310, 8320, 1052672, 96, 28672, 448] 8404996 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p364 (by decide) (by decide) (by decide)) p365

theorem c489 : goal 29 533754342 6 10 4 3 3 [4194310, 8320, 1052672, 96, 28672, 448] :=
  @splitRule 29 533754342 6 9 4 3 3 [4194310, 8320, 1052672, 96, 28672, 448] 258 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p363 (by decide) (by decide) (by decide)) c488

theorem c490 : goal 29 533754342 6 11 5 4 3 [8320, 1052672, 96, 28672, 448] :=
  @splitRule 29 533754342 6 10 5 4 3 [8320, 1052672, 96, 28672, 448] 4194310 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p362 (by decide) (by decide) (by decide)) c489

theorem c491 : goal 29 533754342 6 12 5 4 3 [1052672, 96, 28672, 448] :=
  @splitRule 29 533754342 6 11 5 4 3 [1052672, 96, 28672, 448] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p361 (by decide) (by decide) (by decide)) c490

theorem c492 : goal 29 533754343 7 12 5 4 3 [1052672, 96, 262145, 28672, 448, 7] :=
  @pinRule 29 533754343 6 12 5 4 3 [1052672, 96, 262145, 28672, 448, 7] 0 rfl c491

theorem c493 : goal 29 534147429 7 9 3 2 3 [4194308, 8448, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147429 7 8 3 2 3 [4194308, 8448, 393216, 1052672, 96, 262145, 28672, 448, 7] 16416 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p368 (by decide) (by decide) (by decide)) p369

theorem c494 : goal 29 534147429 7 10 3 2 3 [8448, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147429 7 9 3 2 3 [8448, 393216, 1052672, 96, 262145, 28672, 448, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p367 (by decide) (by decide) (by decide)) c493

theorem c495 : goal 29 534147429 7 11 3 3 3 [393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147429 7 10 3 3 3 [393216, 1052672, 96, 262145, 28672, 448, 7] 8448 (by decide +kernel) p366 (expand (k' := 3) (z' := 3) (w' := 3) c494 (by decide) (by decide) (by decide))

theorem c496 : goal 29 533746151 6 9 3 2 3 [12583168, 130, 1052672, 96, 28672, 448, 7] :=
  @splitRule 29 533746151 6 8 3 2 3 [12583168, 130, 1052672, 96, 28672, 448, 7] 4194305 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p371 (by decide) (by decide) (by decide)) p372

theorem c497 : goal 29 533746151 6 10 4 3 3 [130, 1052672, 96, 28672, 448, 7] :=
  @splitRule 29 533746151 6 9 4 3 3 [130, 1052672, 96, 28672, 448, 7] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p370 (by decide) (by decide) (by decide)) c496

theorem c498 : goal 29 534008295 7 10 4 3 3 [130, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @pinRule 29 534008295 6 10 4 3 3 [130, 393216, 1052672, 96, 262145, 28672, 448, 7] 18 rfl c497

theorem c499 : goal 29 533094631 6 9 3 2 3 [139264, 130, 393216, 96, 262145, 448, 7] :=
  @splitRule 29 533094631 6 8 3 2 3 [139264, 130, 393216, 96, 262145, 448, 7] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p373 (by decide) (by decide) (by decide)) p374

theorem c500 : goal 29 533098727 7 9 3 2 3 [139264, 130, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @pinRule 29 533098727 6 9 3 2 3 [139264, 130, 393216, 1052672, 96, 262145, 28672, 448, 7] 12 rfl c499

theorem c501 : goal 29 534147559 7 9 3 2 3 [1048832, 139264, 130, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147559 7 8 3 2 3 [1048832, 139264, 130, 393216, 1052672, 96, 262145, 28672, 448, 7] 36 (by decide +kernel) p375 p376

theorem c502 : goal 29 534147559 7 10 3 2 3 [139264, 130, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147559 7 9 3 2 3 [139264, 130, 393216, 1052672, 96, 262145, 28672, 448, 7] 1048832 (by decide +kernel) c500 c501

theorem c503 : goal 29 534147559 7 11 4 3 3 [130, 393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147559 7 10 4 3 3 [130, 393216, 1052672, 96, 262145, 28672, 448, 7] 139264 (by decide +kernel) c498 (expand (k' := 4) (z' := 3) (w' := 3) c502 (by decide) (by decide) (by decide))

theorem c504 : goal 29 534147559 7 12 4 3 3 [393216, 1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147559 7 11 4 3 3 [393216, 1052672, 96, 262145, 28672, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c495 (by decide) (by decide) (by decide)) c503

theorem c505 : goal 29 534147559 7 13 5 4 3 [1052672, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 534147559 7 12 5 4 3 [1052672, 96, 262145, 28672, 448, 7] 393216 (by decide +kernel) c492 (expand (k' := 5) (z' := 4) (w' := 3) c504 (by decide) (by decide) (by decide))

theorem c506 : goal 29 534213095 8 14 5 4 3 [1052672, 96, 262145, 229376, 28672, 448, 7] :=
  @pairRule 29 534213095 7 13 5 4 3 [1052672, 96, 262145, 229376, 28672, 448, 7] 16 17 (by decide) rfl c505

theorem c507 : goal 29 536080832 7 12 5 4 3 [2129920, 1052672, 96, 229376, 28672, 448] :=
  @pinRule 29 536080832 6 12 5 4 3 [2129920, 1052672, 96, 229376, 28672, 448] 6 rfl c403

theorem c508 : goal 29 536334688 7 9 3 2 3 [4194560, 81920, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536334688 7 8 3 2 3 [4194560, 81920, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 1179648 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p379 (by decide) (by decide) (by decide)) p380

theorem c509 : goal 29 536334688 7 10 3 2 3 [81920, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536334688 7 9 3 2 3 [81920, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p378 (by decide) (by decide) (by decide)) c508

theorem c510 : goal 29 536334688 7 11 3 3 3 [262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536334688 7 10 3 3 3 [262176, 2129920, 1052672, 96, 229376, 28672, 448] 81920 (by decide +kernel) p377 (expand (k' := 3) (z' := 3) (w' := 3) c509 (by decide) (by decide) (by decide))

theorem c511 : goal 29 536015328 7 10 4 3 3 [8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @pinRule 29 536015328 6 10 4 3 3 [8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 5 rfl c409

theorem c512 : goal 29 534196704 6 9 3 2 3 [327680, 8320, 262176, 1052672, 96, 28672, 448] :=
  @splitRule 29 534196704 6 8 3 2 3 [327680, 8320, 262176, 1052672, 96, 28672, 448] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p381 (by decide) (by decide) (by decide)) p382

theorem c513 : goal 29 534229472 7 9 3 2 3 [327680, 8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @pinRule 29 534229472 6 9 3 2 3 [327680, 8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 15 rfl c512

theorem c514 : goal 29 536343008 7 9 3 2 3 [2113536, 327680, 8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343008 7 8 3 2 3 [2113536, 327680, 8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 1048832 (by decide +kernel) p383 p384

theorem c515 : goal 29 536343008 7 10 3 2 3 [327680, 8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343008 7 9 3 2 3 [327680, 8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 2113536 (by decide +kernel) c513 c514

theorem c516 : goal 29 536343008 7 11 4 3 3 [8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343008 7 10 4 3 3 [8320, 262176, 2129920, 1052672, 96, 229376, 28672, 448] 327680 (by decide +kernel) c511 (expand (k' := 4) (z' := 3) (w' := 3) c515 (by decide) (by decide) (by decide))

theorem c517 : goal 29 536343008 7 12 4 3 3 [262176, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343008 7 11 4 3 3 [262176, 2129920, 1052672, 96, 229376, 28672, 448] 8320 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c510 (by decide) (by decide) (by decide)) c516

theorem c518 : goal 29 536343008 7 13 5 4 3 [2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343008 7 12 5 4 3 [2129920, 1052672, 96, 229376, 28672, 448] 262176 (by decide +kernel) c507 (expand (k' := 5) (z' := 4) (w' := 3) c517 (by decide) (by decide) (by decide))

theorem c519 : goal 29 536343009 8 13 5 4 3 [2129920, 1052672, 96, 262145, 229376, 28672, 448, 7] :=
  @pinRule 29 536343009 7 13 5 4 3 [2129920, 1052672, 96, 262145, 229376, 28672, 448, 7] 0 rfl c518

theorem c520 : goal 29 536334688 6 9 6 4 3 [4521984, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536334688 6 8 6 4 3 [4521984, 2129920, 1052672, 96, 229376, 28672, 448] 131360 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p386 (by decide) (by decide) (by decide)) p387

theorem c521 : goal 29 536334688 6 10 7 5 3 [2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536334688 6 9 7 5 3 [2129920, 1052672, 96, 229376, 28672, 448] 4521984 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p385 (by decide) (by decide) (by decide)) c520

theorem c522 : goal 29 536080516 5 9 6 4 3 [8324, 2129920, 1052672, 229376, 28672] :=
  @splitRule 29 536080516 5 8 6 4 3 [8324, 2129920, 1052672, 229376, 28672] 4276224 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p388 (by decide) (by decide) (by decide)) p389

theorem c523 : goal 29 536080580 6 9 6 4 3 [8324, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @pinRule 29 536080580 5 9 6 4 3 [8324, 2129920, 1052672, 96, 229376, 28672, 448] 6 rfl c522

theorem c524 : goal 29 536343012 6 8 5 2 3 [2113540, 262432, 8324, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343012 6 7 5 2 3 [2113540, 262432, 8324, 2129920, 1052672, 96, 229376, 28672, 448] 335872 (by decide +kernel) p391 p392

theorem c525 : goal 29 536343012 6 9 6 3 3 [262432, 8324, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343012 6 8 6 3 3 [262432, 8324, 2129920, 1052672, 96, 229376, 28672, 448] 2113540 (by decide +kernel) p390 c524

theorem c526 : goal 29 536343012 6 10 7 4 3 [8324, 2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343012 6 9 7 4 3 [8324, 2129920, 1052672, 96, 229376, 28672, 448] 262432 (by decide +kernel) c523 c525

theorem c527 : goal 29 536343012 6 11 8 5 3 [2129920, 1052672, 96, 229376, 28672, 448] :=
  @splitRule 29 536343012 6 10 8 5 3 [2129920, 1052672, 96, 229376, 28672, 448] 8324 (by decide +kernel) c521 c526

theorem c528 : goal 29 536343013 7 12 8 5 3 [2129920, 1052672, 96, 262145, 229376, 28672, 448] :=
  @pairRule 29 536343013 6 11 8 5 3 [2129920, 1052672, 96, 262145, 229376, 28672, 448] 0 18 (by decide) rfl c527

theorem c529 : goal 29 536343015 8 13 8 5 3 [6, 2129920, 1052672, 96, 262145, 229376, 28672, 448, 7] :=
  @pairRule 29 536343015 7 12 8 5 3 [6, 2129920, 1052672, 96, 262145, 229376, 28672, 448, 7] 1 2 (by decide) rfl c528

theorem c530 : goal 29 536343015 8 14 8 5 3 [2129920, 1052672, 96, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 536343015 8 13 8 5 3 [2129920, 1052672, 96, 262145, 229376, 28672, 448, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c519 (by decide) (by decide) (by decide)) c529

theorem c531 : goal 29 536343015 8 15 8 5 3 [1052672, 96, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 536343015 8 14 8 5 3 [1052672, 96, 262145, 229376, 28672, 448, 7] 2129920 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c506 (by decide) (by decide) (by decide)) c530

theorem c532 : goal 29 536343015 8 16 8 5 3 [96, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 536343015 8 15 8 5 3 [96, 262145, 229376, 28672, 448, 7] 1052672 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c487 (by decide) (by decide) (by decide)) c531

theorem c533 : goal 29 536343015 8 17 8 5 3 [262145, 229376, 28672, 448, 7] :=
  @splitRule 29 536343015 8 16 8 5 3 [262145, 229376, 28672, 448, 7] 96 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c464 (by decide) (by decide) (by decide)) c532

theorem c534 : goal 29 536343031 9 18 8 5 3 [262145, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 536343031 8 17 8 5 3 [262145, 229376, 28672, 448, 56, 7] 4 5 (by decide) rfl c533

theorem c535 : goal 29 535805997 7 9 3 2 3 [4210688, 65568, 2129920, 16388, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535805997 7 8 3 2 3 [4210688, 65568, 2129920, 16388, 524296, 262145, 229376, 56, 7] 655360 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p397 (by decide) (by decide) (by decide)) p398

theorem c536 : goal 29 535805997 7 10 3 2 3 [65568, 2129920, 16388, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535805997 7 9 3 2 3 [65568, 2129920, 16388, 524296, 262145, 229376, 56, 7] 4210688 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p396 (by decide) (by decide) (by decide)) c535

theorem c537 : goal 29 535805997 7 11 3 3 3 [2129920, 16388, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535805997 7 10 3 3 3 [2129920, 16388, 524296, 262145, 229376, 56, 7] 65568 (by decide +kernel) p395 (expand (k' := 3) (z' := 3) (w' := 3) c536 (by decide) (by decide) (by decide))

theorem c538 : goal 29 535805997 7 12 3 3 3 [16388, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535805997 7 11 3 3 3 [16388, 524296, 262145, 229376, 56, 7] 2129920 (by decide +kernel) p394 c537

theorem c539 : goal 29 535805997 7 13 3 3 3 [524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535805997 7 12 3 3 3 [524296, 262145, 229376, 56, 7] 16388 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p393 (by decide) (by decide) (by decide)) c538

theorem c540 : goal 29 535691327 6 9 4 3 3 [131076, 6422528, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 535691327 6 8 4 3 3 [131076, 6422528, 18, 524296, 262145, 56, 7] 10485792 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p401 (by decide) (by decide) (by decide)) p402

theorem c541 : goal 29 535691327 6 10 4 3 3 [6422528, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 535691327 6 9 4 3 3 [6422528, 18, 524296, 262145, 56, 7] 131076 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p400 (by decide) (by decide) (by decide)) c540

theorem c542 : goal 29 535691327 6 11 5 4 3 [18, 524296, 262145, 56, 7] :=
  @splitRule 29 535691327 6 10 5 4 3 [18, 524296, 262145, 56, 7] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p399 (by decide) (by decide) (by decide)) c541

theorem c543 : goal 29 535756863 7 12 5 4 3 [18, 524296, 262145, 229376, 56, 7] :=
  @pairRule 29 535756863 6 11 5 4 3 [18, 524296, 262145, 229376, 56, 7] 16 17 (by decide) rfl c542

theorem c544 : goal 29 533659711 6 9 4 3 3 [65540, 4390912, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 533659711 6 8 4 3 3 [65540, 4390912, 18, 524296, 262145, 56, 7] 8519712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p404 (by decide) (by decide) (by decide)) p405

theorem c545 : goal 29 533659711 6 10 4 3 3 [4390912, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 533659711 6 9 4 3 3 [4390912, 18, 524296, 262145, 56, 7] 65540 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p403 (by decide) (by decide) (by decide)) c544

theorem c546 : goal 29 533659711 6 11 5 4 3 [18, 524296, 262145, 56, 7] :=
  @splitRule 29 533659711 6 10 5 4 3 [18, 524296, 262145, 56, 7] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p399 (by decide) (by decide) (by decide)) c545

theorem c547 : goal 29 533692479 7 11 5 4 3 [49152, 18, 524296, 262145, 229376, 56, 7] :=
  @pinRule 29 533692479 6 11 5 4 3 [49152, 18, 524296, 262145, 229376, 56, 7] 15 rfl c546

theorem c548 : goal 29 535543866 6 10 4 3 3 [2113536, 49152, 18, 524296, 229376, 56] :=
  @splitRule 29 535543866 6 9 4 3 3 [2113536, 49152, 18, 524296, 229376, 56] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p406 (by decide) (by decide) (by decide)) p407

theorem c549 : goal 29 535543867 7 10 4 3 3 [2113536, 49152, 18, 524296, 262145, 229376, 56, 7] :=
  @pinRule 29 535543867 6 10 4 3 3 [2113536, 49152, 18, 524296, 262145, 229376, 56, 7] 0 rfl c548

theorem c550 : goal 29 531546143 7 9 3 2 3 [262148, 2113536, 49152, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 531546143 7 8 3 2 3 [262148, 2113536, 49152, 18, 524296, 262145, 229376, 56, 7] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p408 (by decide) (by decide) (by decide)) p409

theorem c551 : goal 29 535806015 7 9 4 3 3 [4259872, 262148, 2113536, 49152, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535806015 7 8 4 3 3 [4259872, 262148, 2113536, 49152, 18, 524296, 262145, 229376, 56, 7] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p410 (by decide) (by decide) (by decide)) p411

theorem c552 : goal 29 535806015 7 10 5 4 3 [262148, 2113536, 49152, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535806015 7 9 5 4 3 [262148, 2113536, 49152, 18, 524296, 262145, 229376, 56, 7] 4259872 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c550 (by decide) (by decide) (by decide)) c551

theorem c553 : goal 29 535806015 7 11 5 4 3 [2113536, 49152, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535806015 7 10 5 4 3 [2113536, 49152, 18, 524296, 262145, 229376, 56, 7] 262148 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c549 (by decide) (by decide) (by decide)) c552

theorem c554 : goal 29 535806015 7 12 5 4 3 [49152, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535806015 7 11 5 4 3 [49152, 18, 524296, 262145, 229376, 56, 7] 2113536 (by decide +kernel) c547 c553

theorem c555 : goal 29 535806015 7 13 5 4 3 [18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535806015 7 12 5 4 3 [18, 524296, 262145, 229376, 56, 7] 49152 (by decide +kernel) c543 c554

theorem c556 : goal 29 535806015 7 14 5 4 3 [524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535806015 7 13 5 4 3 [524296, 262145, 229376, 56, 7] 18 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c539 (by decide) (by decide) (by decide)) c555

theorem c557 : goal 29 535814207 8 15 5 4 3 [524296, 262145, 229376, 28672, 56, 7] :=
  @pairRule 29 535814207 7 14 5 4 3 [524296, 262145, 229376, 28672, 56, 7] 13 14 (by decide) rfl c556

theorem c558 : goal 29 533229886 6 9 4 3 3 [34, 4194310, 8208, 4352, 524296, 28672, 56] :=
  @splitRule 29 533229886 6 8 4 3 3 [34, 4194310, 8208, 4352, 524296, 28672, 56] 8404996 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p415 (by decide) (by decide) (by decide)) p416

theorem c559 : goal 29 533229886 6 10 4 3 3 [4194310, 8208, 4352, 524296, 28672, 56] :=
  @splitRule 29 533229886 6 9 4 3 3 [4194310, 8208, 4352, 524296, 28672, 56] 34 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p414 (by decide) (by decide) (by decide)) c558

theorem c560 : goal 29 533229886 6 11 5 4 3 [8208, 4352, 524296, 28672, 56] :=
  @splitRule 29 533229886 6 10 5 4 3 [8208, 4352, 524296, 28672, 56] 4194310 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p413 (by decide) (by decide) (by decide)) c559

theorem c561 : goal 29 533229886 6 12 5 4 3 [4352, 524296, 28672, 56] :=
  @splitRule 29 533229886 6 11 5 4 3 [4352, 524296, 28672, 56] 8208 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p412 (by decide) (by decide) (by decide)) c560

theorem c562 : goal 29 533229887 7 12 5 4 3 [4352, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 533229887 6 12 5 4 3 [4352, 524296, 262145, 28672, 56, 7] 0 rfl c561

theorem c563 : goal 29 533623085 7 9 3 2 3 [4194308, 8224, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623085 7 8 3 2 3 [4194308, 8224, 393216, 4352, 524296, 262145, 28672, 56, 7] 540672 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p419 (by decide) (by decide) (by decide)) p420

theorem c564 : goal 29 533623085 7 10 3 2 3 [8224, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623085 7 9 3 2 3 [8224, 393216, 4352, 524296, 262145, 28672, 56, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p418 (by decide) (by decide) (by decide)) c563

theorem c565 : goal 29 533623085 7 11 3 3 3 [393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623085 7 10 3 3 3 [393216, 4352, 524296, 262145, 28672, 56, 7] 8224 (by decide +kernel) p417 (expand (k' := 3) (z' := 3) (w' := 3) c564 (by decide) (by decide) (by decide))

theorem c566 : goal 29 533221695 6 9 3 2 3 [12582944, 18, 4352, 524296, 28672, 56, 7] :=
  @splitRule 29 533221695 6 8 3 2 3 [12582944, 18, 4352, 524296, 28672, 56, 7] 4194305 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p422 (by decide) (by decide) (by decide)) p423

theorem c567 : goal 29 533221695 6 10 4 3 3 [18, 4352, 524296, 28672, 56, 7] :=
  @splitRule 29 533221695 6 9 4 3 3 [18, 4352, 524296, 28672, 56, 7] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p421 (by decide) (by decide) (by decide)) c566

theorem c568 : goal 29 533483839 7 10 4 3 3 [18, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 533483839 6 10 4 3 3 [18, 393216, 4352, 524296, 262145, 28672, 56, 7] 18 rfl c567

theorem c569 : goal 29 533618719 6 9 3 2 3 [139264, 18, 393216, 524296, 262145, 56, 7] :=
  @splitRule 29 533618719 6 8 3 2 3 [139264, 18, 393216, 524296, 262145, 56, 7] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p424 (by decide) (by decide) (by decide)) p425

theorem c570 : goal 29 533622815 7 9 3 2 3 [139264, 18, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 533622815 6 9 3 2 3 [139264, 18, 393216, 4352, 524296, 262145, 28672, 56, 7] 12 rfl c569

theorem c571 : goal 29 533623103 7 9 3 2 3 [288, 139264, 18, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623103 7 8 3 2 3 [288, 139264, 18, 393216, 4352, 524296, 262145, 28672, 56, 7] 524292 (by decide +kernel) p426 p427

theorem c572 : goal 29 533623103 7 10 3 2 3 [139264, 18, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623103 7 9 3 2 3 [139264, 18, 393216, 4352, 524296, 262145, 28672, 56, 7] 288 (by decide +kernel) c570 c571

theorem c573 : goal 29 533623103 7 11 4 3 3 [18, 393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623103 7 10 4 3 3 [18, 393216, 4352, 524296, 262145, 28672, 56, 7] 139264 (by decide +kernel) c568 (expand (k' := 4) (z' := 3) (w' := 3) c572 (by decide) (by decide) (by decide))

theorem c574 : goal 29 533623103 7 12 4 3 3 [393216, 4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623103 7 11 4 3 3 [393216, 4352, 524296, 262145, 28672, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c565 (by decide) (by decide) (by decide)) c573

theorem c575 : goal 29 533623103 7 13 5 4 3 [4352, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 533623103 7 12 5 4 3 [4352, 524296, 262145, 28672, 56, 7] 393216 (by decide +kernel) c562 (expand (k' := 5) (z' := 4) (w' := 3) c574 (by decide) (by decide) (by decide))

theorem c576 : goal 29 533688639 8 14 5 4 3 [4352, 524296, 262145, 229376, 28672, 56, 7] :=
  @pairRule 29 533688639 7 13 5 4 3 [4352, 524296, 262145, 229376, 28672, 56, 7] 16 17 (by decide) rfl c575

theorem c577 : goal 29 535032112 6 9 4 3 3 [16400, 4194352, 73728, 2129920, 4352, 229376, 28672] :=
  @splitRule 29 535032112 6 8 4 3 3 [16400, 4194352, 73728, 2129920, 4352, 229376, 28672] 8519712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p431 (by decide) (by decide) (by decide)) p432

theorem c578 : goal 29 535032112 6 10 4 3 3 [4194352, 73728, 2129920, 4352, 229376, 28672] :=
  @splitRule 29 535032112 6 9 4 3 3 [4194352, 73728, 2129920, 4352, 229376, 28672] 16400 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p430 (by decide) (by decide) (by decide)) c577

theorem c579 : goal 29 535032112 6 11 5 4 3 [73728, 2129920, 4352, 229376, 28672] :=
  @splitRule 29 535032112 6 10 5 4 3 [73728, 2129920, 4352, 229376, 28672] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p429 (by decide) (by decide) (by decide)) c578

theorem c580 : goal 29 535032112 6 12 5 4 3 [2129920, 4352, 229376, 28672] :=
  @splitRule 29 535032112 6 11 5 4 3 [2129920, 4352, 229376, 28672] 73728 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p428 (by decide) (by decide) (by decide)) c579

theorem c581 : goal 29 535032120 7 12 5 4 3 [2129920, 4352, 524296, 229376, 28672, 56] :=
  @pinRule 29 535032120 6 12 5 4 3 [2129920, 4352, 524296, 229376, 28672, 56] 3 rfl c580

theorem c582 : goal 29 535810344 7 9 3 2 3 [4194336, 81920, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535810344 7 8 3 2 3 [4194336, 81920, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 131328 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p435 (by decide) (by decide) (by decide)) p436

theorem c583 : goal 29 535810344 7 10 3 2 3 [81920, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535810344 7 9 3 2 3 [81920, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p434 (by decide) (by decide) (by decide)) c582

theorem c584 : goal 29 535810344 7 11 3 3 3 [786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535810344 7 10 3 3 3 [786432, 2129920, 4352, 524296, 229376, 28672, 56] 81920 (by decide +kernel) p433 (expand (k' := 3) (z' := 3) (w' := 3) c583 (by decide) (by decide) (by decide))

theorem c585 : goal 29 534966584 6 9 3 2 3 [12599296, 8208, 2129920, 4352, 229376, 28672, 56] :=
  @splitRule 29 534966584 6 8 3 2 3 [12599296, 8208, 2129920, 4352, 229376, 28672, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p438 (by decide) (by decide) (by decide)) p439

theorem c586 : goal 29 534966584 6 10 4 3 3 [8208, 2129920, 4352, 229376, 28672, 56] :=
  @splitRule 29 534966584 6 9 4 3 3 [8208, 2129920, 4352, 229376, 28672, 56] 12599296 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p437 (by decide) (by decide) (by decide)) c585

theorem c587 : goal 29 535490872 7 10 4 3 3 [8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @pinRule 29 535490872 6 10 4 3 3 [8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 19 rfl c586

theorem c588 : goal 29 533672248 6 9 3 2 3 [327680, 8208, 786432, 4352, 524296, 28672, 56] :=
  @splitRule 29 533672248 6 8 3 2 3 [327680, 8208, 786432, 4352, 524296, 28672, 56] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p440 (by decide) (by decide) (by decide)) p441

theorem c589 : goal 29 533705016 7 9 3 2 3 [327680, 8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @pinRule 29 533705016 6 9 3 2 3 [327680, 8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 15 rfl c588

theorem c590 : goal 29 535818552 7 9 3 2 3 [2113536, 327680, 8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818552 7 8 3 2 3 [2113536, 327680, 8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 288 (by decide +kernel) p442 p443

theorem c591 : goal 29 535818552 7 10 3 2 3 [327680, 8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818552 7 9 3 2 3 [327680, 8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 2113536 (by decide +kernel) c589 c590

theorem c592 : goal 29 535818552 7 11 4 3 3 [8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818552 7 10 4 3 3 [8208, 786432, 2129920, 4352, 524296, 229376, 28672, 56] 327680 (by decide +kernel) c587 (expand (k' := 4) (z' := 3) (w' := 3) c591 (by decide) (by decide) (by decide))

theorem c593 : goal 29 535818552 7 12 4 3 3 [786432, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818552 7 11 4 3 3 [786432, 2129920, 4352, 524296, 229376, 28672, 56] 8208 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c584 (by decide) (by decide) (by decide)) c592

theorem c594 : goal 29 535818552 7 13 5 4 3 [2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818552 7 12 5 4 3 [2129920, 4352, 524296, 229376, 28672, 56] 786432 (by decide +kernel) c581 (expand (k' := 5) (z' := 4) (w' := 3) c593 (by decide) (by decide) (by decide))

theorem c595 : goal 29 535818553 8 13 5 4 3 [2129920, 4352, 524296, 262145, 229376, 28672, 56, 7] :=
  @pinRule 29 535818553 7 13 5 4 3 [2129920, 4352, 524296, 262145, 229376, 28672, 56, 7] 0 rfl c594

theorem c596 : goal 29 535810344 6 9 6 4 3 [4521984, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535810344 6 8 6 4 3 [4521984, 2129920, 4352, 524296, 229376, 28672, 56] 655392 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p445 (by decide) (by decide) (by decide)) p446

theorem c597 : goal 29 535810344 6 10 7 5 3 [2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535810344 6 9 7 5 3 [2129920, 4352, 524296, 229376, 28672, 56] 4521984 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p444 (by decide) (by decide) (by decide)) c596

theorem c598 : goal 29 535032084 5 9 6 4 3 [8212, 2129920, 4352, 229376, 28672] :=
  @splitRule 29 535032084 5 8 6 4 3 [8212, 2129920, 4352, 229376, 28672] 4276224 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p447 (by decide) (by decide) (by decide)) p448

theorem c599 : goal 29 535032092 6 9 6 4 3 [8212, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @pinRule 29 535032092 5 9 6 4 3 [8212, 2129920, 4352, 524296, 229376, 28672, 56] 3 rfl c598

theorem c600 : goal 29 535818556 6 8 5 2 3 [2113540, 786464, 8212, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818556 6 7 5 2 3 [2113540, 786464, 8212, 2129920, 4352, 524296, 229376, 28672, 56] 335872 (by decide +kernel) p450 p451

theorem c601 : goal 29 535818556 6 9 6 3 3 [786464, 8212, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818556 6 8 6 3 3 [786464, 8212, 2129920, 4352, 524296, 229376, 28672, 56] 2113540 (by decide +kernel) p449 c600

theorem c602 : goal 29 535818556 6 10 7 4 3 [8212, 2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818556 6 9 7 4 3 [8212, 2129920, 4352, 524296, 229376, 28672, 56] 786464 (by decide +kernel) c599 c601

theorem c603 : goal 29 535818556 6 11 8 5 3 [2129920, 4352, 524296, 229376, 28672, 56] :=
  @splitRule 29 535818556 6 10 8 5 3 [2129920, 4352, 524296, 229376, 28672, 56] 8212 (by decide +kernel) c597 c602

theorem c604 : goal 29 535818557 7 12 8 5 3 [2129920, 4352, 524296, 262145, 229376, 28672, 56] :=
  @pairRule 29 535818557 6 11 8 5 3 [2129920, 4352, 524296, 262145, 229376, 28672, 56] 0 18 (by decide) rfl c603

theorem c605 : goal 29 535818559 8 13 8 5 3 [6, 2129920, 4352, 524296, 262145, 229376, 28672, 56, 7] :=
  @pairRule 29 535818559 7 12 8 5 3 [6, 2129920, 4352, 524296, 262145, 229376, 28672, 56, 7] 1 2 (by decide) rfl c604

theorem c606 : goal 29 535818559 8 14 8 5 3 [2129920, 4352, 524296, 262145, 229376, 28672, 56, 7] :=
  @splitRule 29 535818559 8 13 8 5 3 [2129920, 4352, 524296, 262145, 229376, 28672, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c595 (by decide) (by decide) (by decide)) c605

theorem c607 : goal 29 535818559 8 15 8 5 3 [4352, 524296, 262145, 229376, 28672, 56, 7] :=
  @splitRule 29 535818559 8 14 8 5 3 [4352, 524296, 262145, 229376, 28672, 56, 7] 2129920 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c576 (by decide) (by decide) (by decide)) c606

theorem c608 : goal 29 535818559 8 16 8 5 3 [524296, 262145, 229376, 28672, 56, 7] :=
  @splitRule 29 535818559 8 15 8 5 3 [524296, 262145, 229376, 28672, 56, 7] 4352 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c557 (by decide) (by decide) (by decide)) c607

theorem c609 : goal 29 535818687 9 17 8 5 3 [524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 535818687 8 16 8 5 3 [524296, 262145, 229376, 28672, 448, 56, 7] 7 8 (by decide) rfl c608

theorem c610 : goal 29 534249982 6 9 4 3 3 [34, 4194310, 144, 1048640, 524296, 448, 56] :=
  @splitRule 29 534249982 6 8 4 3 3 [34, 4194310, 144, 1048640, 524296, 448, 56] 8388868 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p455 (by decide) (by decide) (by decide)) p456

theorem c611 : goal 29 534249982 6 10 4 3 3 [4194310, 144, 1048640, 524296, 448, 56] :=
  @splitRule 29 534249982 6 9 4 3 3 [4194310, 144, 1048640, 524296, 448, 56] 34 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p454 (by decide) (by decide) (by decide)) c610

theorem c612 : goal 29 534249982 6 11 5 4 3 [144, 1048640, 524296, 448, 56] :=
  @splitRule 29 534249982 6 10 5 4 3 [144, 1048640, 524296, 448, 56] 4194310 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p453 (by decide) (by decide) (by decide)) c611

theorem c613 : goal 29 534249982 6 12 5 4 3 [1048640, 524296, 448, 56] :=
  @splitRule 29 534249982 6 11 5 4 3 [1048640, 524296, 448, 56] 144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p452 (by decide) (by decide) (by decide)) c612

theorem c614 : goal 29 534249983 7 12 5 4 3 [1048640, 524296, 262145, 448, 56, 7] :=
  @pinRule 29 534249983 6 12 5 4 3 [1048640, 524296, 262145, 448, 56, 7] 0 rfl c613

theorem c615 : goal 29 534643181 7 9 3 2 3 [4194308, 160, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643181 7 8 3 2 3 [4194308, 160, 393216, 1048640, 524296, 262145, 448, 56, 7] 524544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p459 (by decide) (by decide) (by decide)) p460

theorem c616 : goal 29 534643181 7 10 3 2 3 [160, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643181 7 9 3 2 3 [160, 393216, 1048640, 524296, 262145, 448, 56, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p458 (by decide) (by decide) (by decide)) c615

theorem c617 : goal 29 534643181 7 11 3 3 3 [393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643181 7 10 3 3 3 [393216, 1048640, 524296, 262145, 448, 56, 7] 160 (by decide +kernel) p457 (expand (k' := 3) (z' := 3) (w' := 3) c616 (by decide) (by decide) (by decide))

theorem c618 : goal 29 534249855 6 9 3 2 3 [12582944, 18, 1048640, 524296, 448, 56, 7] :=
  @splitRule 29 534249855 6 8 3 2 3 [12582944, 18, 1048640, 524296, 448, 56, 7] 4194305 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p462 (by decide) (by decide) (by decide)) p463

theorem c619 : goal 29 534249855 6 10 4 3 3 [18, 1048640, 524296, 448, 56, 7] :=
  @splitRule 29 534249855 6 9 4 3 3 [18, 1048640, 524296, 448, 56, 7] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p461 (by decide) (by decide) (by decide)) c618

theorem c620 : goal 29 534511999 7 10 4 3 3 [18, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @pinRule 29 534511999 6 10 4 3 3 [18, 393216, 1048640, 524296, 262145, 448, 56, 7] 18 rfl c619

theorem c621 : goal 29 533594527 6 9 3 2 3 [131200, 18, 393216, 524296, 262145, 56, 7] :=
  @splitRule 29 533594527 6 8 3 2 3 [131200, 18, 393216, 524296, 262145, 56, 7] 384 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p464 (by decide) (by decide) (by decide)) p465

theorem c622 : goal 29 533594591 7 9 3 2 3 [131200, 18, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @pinRule 29 533594591 6 9 3 2 3 [131200, 18, 393216, 1048640, 524296, 262145, 448, 56, 7] 6 rfl c621

theorem c623 : goal 29 534643199 7 9 3 2 3 [1048608, 131200, 18, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643199 7 8 3 2 3 [1048608, 131200, 18, 393216, 1048640, 524296, 262145, 448, 56, 7] 524292 (by decide +kernel) p466 p467

theorem c624 : goal 29 534643199 7 10 3 2 3 [131200, 18, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643199 7 9 3 2 3 [131200, 18, 393216, 1048640, 524296, 262145, 448, 56, 7] 1048608 (by decide +kernel) c622 c623

theorem c625 : goal 29 534643199 7 11 4 3 3 [18, 393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643199 7 10 4 3 3 [18, 393216, 1048640, 524296, 262145, 448, 56, 7] 131200 (by decide +kernel) c620 (expand (k' := 4) (z' := 3) (w' := 3) c624 (by decide) (by decide) (by decide))

theorem c626 : goal 29 534643199 7 12 4 3 3 [393216, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643199 7 11 4 3 3 [393216, 1048640, 524296, 262145, 448, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c617 (by decide) (by decide) (by decide)) c625

theorem c627 : goal 29 534643199 7 13 5 4 3 [1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534643199 7 12 5 4 3 [1048640, 524296, 262145, 448, 56, 7] 393216 (by decide +kernel) c614 (expand (k' := 5) (z' := 4) (w' := 3) c626 (by decide) (by decide) (by decide))

theorem c628 : goal 29 534708735 8 14 5 4 3 [1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @pairRule 29 534708735 7 13 5 4 3 [1048640, 524296, 262145, 229376, 448, 56, 7] 16 17 (by decide) rfl c627

theorem c629 : goal 29 533971440 6 9 4 3 3 [272, 4194352, 65664, 49152, 1048640, 229376, 448] :=
  @splitRule 29 533971440 6 8 4 3 3 [272, 4194352, 65664, 49152, 1048640, 229376, 448] 8519712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p471 (by decide) (by decide) (by decide)) p472

theorem c630 : goal 29 533971440 6 10 4 3 3 [4194352, 65664, 49152, 1048640, 229376, 448] :=
  @splitRule 29 533971440 6 9 4 3 3 [4194352, 65664, 49152, 1048640, 229376, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p470 (by decide) (by decide) (by decide)) c629

theorem c631 : goal 29 533971440 6 11 5 4 3 [65664, 49152, 1048640, 229376, 448] :=
  @splitRule 29 533971440 6 10 5 4 3 [65664, 49152, 1048640, 229376, 448] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p469 (by decide) (by decide) (by decide)) c630

theorem c632 : goal 29 533971440 6 12 5 4 3 [49152, 1048640, 229376, 448] :=
  @splitRule 29 533971440 6 11 5 4 3 [49152, 1048640, 229376, 448] 65664 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p468 (by decide) (by decide) (by decide)) c631

theorem c633 : goal 29 533971448 7 12 5 4 3 [49152, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 533971448 6 12 5 4 3 [49152, 1048640, 524296, 229376, 448, 56] 3 rfl c632

theorem c634 : goal 29 534757736 7 9 3 2 3 [4194336, 65792, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757736 7 8 3 2 3 [4194336, 65792, 786432, 49152, 1048640, 524296, 229376, 448, 56] 1179648 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p475 (by decide) (by decide) (by decide)) p476

theorem c635 : goal 29 534757736 7 10 3 2 3 [65792, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757736 7 9 3 2 3 [65792, 786432, 49152, 1048640, 524296, 229376, 448, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p474 (by decide) (by decide) (by decide)) c634

theorem c636 : goal 29 534757736 7 11 3 3 3 [786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757736 7 10 3 3 3 [786432, 49152, 1048640, 524296, 229376, 448, 56] 65792 (by decide +kernel) p473 (expand (k' := 3) (z' := 3) (w' := 3) c635 (by decide) (by decide) (by decide))

theorem c637 : goal 29 533905912 6 9 3 2 3 [12583168, 144, 49152, 1048640, 229376, 448, 56] :=
  @splitRule 29 533905912 6 8 3 2 3 [12583168, 144, 49152, 1048640, 229376, 448, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p478 (by decide) (by decide) (by decide)) p479

theorem c638 : goal 29 533905912 6 10 4 3 3 [144, 49152, 1048640, 229376, 448, 56] :=
  @splitRule 29 533905912 6 9 4 3 3 [144, 49152, 1048640, 229376, 448, 56] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p477 (by decide) (by decide) (by decide)) c637

theorem c639 : goal 29 534430200 7 10 4 3 3 [144, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 534430200 6 10 4 3 3 [144, 786432, 49152, 1048640, 524296, 229376, 448, 56] 19 rfl c638

theorem c640 : goal 29 534708472 6 9 3 2 3 [327680, 144, 786432, 1048640, 524296, 448, 56] :=
  @splitRule 29 534708472 6 8 3 2 3 [327680, 144, 786432, 1048640, 524296, 448, 56] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p480 (by decide) (by decide) (by decide)) p481

theorem c641 : goal 29 534741240 7 9 3 2 3 [327680, 144, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 534741240 6 9 3 2 3 [327680, 144, 786432, 49152, 1048640, 524296, 229376, 448, 56] 15 rfl c640

theorem c642 : goal 29 534757880 7 9 3 2 3 [16640, 327680, 144, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757880 7 8 3 2 3 [16640, 327680, 144, 786432, 49152, 1048640, 524296, 229376, 448, 56] 1048608 (by decide +kernel) p482 p483

theorem c643 : goal 29 534757880 7 10 3 2 3 [327680, 144, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757880 7 9 3 2 3 [327680, 144, 786432, 49152, 1048640, 524296, 229376, 448, 56] 16640 (by decide +kernel) c641 c642

theorem c644 : goal 29 534757880 7 11 4 3 3 [144, 786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757880 7 10 4 3 3 [144, 786432, 49152, 1048640, 524296, 229376, 448, 56] 327680 (by decide +kernel) c639 (expand (k' := 4) (z' := 3) (w' := 3) c643 (by decide) (by decide) (by decide))

theorem c645 : goal 29 534757880 7 12 4 3 3 [786432, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757880 7 11 4 3 3 [786432, 49152, 1048640, 524296, 229376, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c636 (by decide) (by decide) (by decide)) c644

theorem c646 : goal 29 534757880 7 13 5 4 3 [49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757880 7 12 5 4 3 [49152, 1048640, 524296, 229376, 448, 56] 786432 (by decide +kernel) c633 (expand (k' := 5) (z' := 4) (w' := 3) c645 (by decide) (by decide) (by decide))

theorem c647 : goal 29 534757881 8 13 5 4 3 [49152, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @pinRule 29 534757881 7 13 5 4 3 [49152, 1048640, 524296, 262145, 229376, 448, 56, 7] 0 rfl c646

theorem c648 : goal 29 534757736 6 9 6 4 3 [4521984, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757736 6 8 6 4 3 [4521984, 49152, 1048640, 524296, 229376, 448, 56] 655392 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p485 (by decide) (by decide) (by decide)) p486

theorem c649 : goal 29 534757736 6 10 7 5 3 [49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757736 6 9 7 5 3 [49152, 1048640, 524296, 229376, 448, 56] 4521984 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p484 (by decide) (by decide) (by decide)) c648

theorem c650 : goal 29 533971412 5 9 6 4 3 [148, 49152, 1048640, 229376, 448] :=
  @splitRule 29 533971412 5 8 6 4 3 [148, 49152, 1048640, 229376, 448] 4260096 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p487 (by decide) (by decide) (by decide)) p488

theorem c651 : goal 29 533971420 6 9 6 4 3 [148, 49152, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 533971420 5 9 6 4 3 [148, 49152, 1048640, 524296, 229376, 448, 56] 3 rfl c650

theorem c652 : goal 29 534757884 6 8 5 2 3 [16644, 786464, 148, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757884 6 7 5 2 3 [16644, 786464, 148, 49152, 1048640, 524296, 229376, 448, 56] 327808 (by decide +kernel) p490 p491

theorem c653 : goal 29 534757884 6 9 6 3 3 [786464, 148, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757884 6 8 6 3 3 [786464, 148, 49152, 1048640, 524296, 229376, 448, 56] 16644 (by decide +kernel) p489 c652

theorem c654 : goal 29 534757884 6 10 7 4 3 [148, 49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757884 6 9 7 4 3 [148, 49152, 1048640, 524296, 229376, 448, 56] 786464 (by decide +kernel) c651 c653

theorem c655 : goal 29 534757884 6 11 8 5 3 [49152, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534757884 6 10 8 5 3 [49152, 1048640, 524296, 229376, 448, 56] 148 (by decide +kernel) c649 c654

theorem c656 : goal 29 534757885 7 12 8 5 3 [49152, 1048640, 524296, 262145, 229376, 448, 56] :=
  @pairRule 29 534757885 6 11 8 5 3 [49152, 1048640, 524296, 262145, 229376, 448, 56] 0 18 (by decide) rfl c655

theorem c657 : goal 29 534757887 8 13 8 5 3 [6, 49152, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @pairRule 29 534757887 7 12 8 5 3 [6, 49152, 1048640, 524296, 262145, 229376, 448, 56, 7] 1 2 (by decide) rfl c656

theorem c658 : goal 29 534757887 8 14 8 5 3 [49152, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @splitRule 29 534757887 8 13 8 5 3 [49152, 1048640, 524296, 262145, 229376, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c647 (by decide) (by decide) (by decide)) c657

theorem c659 : goal 29 534757887 8 15 8 5 3 [1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @splitRule 29 534757887 8 14 8 5 3 [1048640, 524296, 262145, 229376, 448, 56, 7] 49152 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c628 (by decide) (by decide) (by decide)) c658

theorem c660 : goal 29 534766079 9 16 8 5 3 [1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 534766079 8 15 8 5 3 [1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 13 14 (by decide) rfl c659

theorem c661 : goal 29 531788272 6 9 4 3 3 [272, 131120, 8320, 2101248, 1048640, 28672, 448] :=
  @splitRule 29 531788272 6 8 4 3 3 [272, 131120, 8320, 2101248, 1048640, 28672, 448] 8405024 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p495 (by decide) (by decide) (by decide)) p496

theorem c662 : goal 29 531788272 6 10 4 3 3 [131120, 8320, 2101248, 1048640, 28672, 448] :=
  @splitRule 29 531788272 6 9 4 3 3 [131120, 8320, 2101248, 1048640, 28672, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p494 (by decide) (by decide) (by decide)) c661

theorem c663 : goal 29 531788272 6 11 5 4 3 [8320, 2101248, 1048640, 28672, 448] :=
  @splitRule 29 531788272 6 10 5 4 3 [8320, 2101248, 1048640, 28672, 448] 131120 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p493 (by decide) (by decide) (by decide)) c662

theorem c664 : goal 29 531788272 6 12 5 4 3 [2101248, 1048640, 28672, 448] :=
  @splitRule 29 531788272 6 11 5 4 3 [2101248, 1048640, 28672, 448] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p492 (by decide) (by decide) (by decide)) c663

theorem c665 : goal 29 531788280 7 12 5 4 3 [2101248, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 531788280 6 12 5 4 3 [2101248, 1048640, 524296, 28672, 448, 56] 3 rfl c664

theorem c666 : goal 29 532574568 7 9 3 2 3 [131104, 8448, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574568 7 8 3 2 3 [131104, 8448, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 1064960 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p499 (by decide) (by decide) (by decide)) p500

theorem c667 : goal 29 532574568 7 10 3 2 3 [8448, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574568 7 9 3 2 3 [8448, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p498 (by decide) (by decide) (by decide)) c666

theorem c668 : goal 29 532574568 7 11 3 3 3 [786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574568 7 10 3 3 3 [786432, 2101248, 1048640, 524296, 28672, 448, 56] 8448 (by decide +kernel) p497 (expand (k' := 3) (z' := 3) (w' := 3) c667 (by decide) (by decide) (by decide))

theorem c669 : goal 29 531780088 6 9 3 2 3 [8519936, 144, 2101248, 1048640, 28672, 448, 56] :=
  @splitRule 29 531780088 6 8 3 2 3 [8519936, 144, 2101248, 1048640, 28672, 448, 56] 131080 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p502 (by decide) (by decide) (by decide)) p503

theorem c670 : goal 29 531780088 6 10 4 3 3 [144, 2101248, 1048640, 28672, 448, 56] :=
  @splitRule 29 531780088 6 9 4 3 3 [144, 2101248, 1048640, 28672, 448, 56] 8519936 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p501 (by decide) (by decide) (by decide)) c669

theorem c671 : goal 29 532304376 7 10 4 3 3 [144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 532304376 6 10 4 3 3 [144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 19 rfl c670

theorem c672 : goal 29 530473208 6 9 3 2 3 [270336, 144, 786432, 1048640, 524296, 448, 56] :=
  @splitRule 29 530473208 6 8 3 2 3 [270336, 144, 786432, 1048640, 524296, 448, 56] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p504 (by decide) (by decide) (by decide)) p505

theorem c673 : goal 29 530477304 7 9 3 2 3 [270336, 144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 530477304 6 9 3 2 3 [270336, 144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 12 rfl c672

theorem c674 : goal 29 532574712 7 9 3 2 3 [2097408, 270336, 144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574712 7 8 3 2 3 [2097408, 270336, 144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 1048608 (by decide +kernel) p506 p507

theorem c675 : goal 29 532574712 7 10 3 2 3 [270336, 144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574712 7 9 3 2 3 [270336, 144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 2097408 (by decide +kernel) c673 c674

theorem c676 : goal 29 532574712 7 11 4 3 3 [144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574712 7 10 4 3 3 [144, 786432, 2101248, 1048640, 524296, 28672, 448, 56] 270336 (by decide +kernel) c671 (expand (k' := 4) (z' := 3) (w' := 3) c675 (by decide) (by decide) (by decide))

theorem c677 : goal 29 532574712 7 12 4 3 3 [786432, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574712 7 11 4 3 3 [786432, 2101248, 1048640, 524296, 28672, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c668 (by decide) (by decide) (by decide)) c676

theorem c678 : goal 29 532574712 7 13 5 4 3 [2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574712 7 12 5 4 3 [2101248, 1048640, 524296, 28672, 448, 56] 786432 (by decide +kernel) c665 (expand (k' := 5) (z' := 4) (w' := 3) c677 (by decide) (by decide) (by decide))

theorem c679 : goal 29 532574713 8 13 5 4 3 [2101248, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @pinRule 29 532574713 7 13 5 4 3 [2101248, 1048640, 524296, 262145, 28672, 448, 56, 7] 0 rfl c678

theorem c680 : goal 29 532574568 6 9 6 4 3 [401408, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574568 6 8 6 4 3 [401408, 2101248, 1048640, 524296, 28672, 448, 56] 540704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p509 (by decide) (by decide) (by decide)) p510

theorem c681 : goal 29 532574568 6 10 7 5 3 [2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574568 6 9 7 5 3 [2101248, 1048640, 524296, 28672, 448, 56] 401408 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p508 (by decide) (by decide) (by decide)) c680

theorem c682 : goal 29 531788244 5 9 6 4 3 [148, 2101248, 1048640, 28672, 448] :=
  @splitRule 29 531788244 5 8 6 4 3 [148, 2101248, 1048640, 28672, 448] 139520 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p511 (by decide) (by decide) (by decide)) p512

theorem c683 : goal 29 531788252 6 9 6 4 3 [148, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 531788252 5 9 6 4 3 [148, 2101248, 1048640, 524296, 28672, 448, 56] 3 rfl c682

theorem c684 : goal 29 532574716 6 8 5 2 3 [2097412, 786464, 148, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574716 6 7 5 2 3 [2097412, 786464, 148, 2101248, 1048640, 524296, 28672, 448, 56] 270464 (by decide +kernel) p514 p515

theorem c685 : goal 29 532574716 6 9 6 3 3 [786464, 148, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574716 6 8 6 3 3 [786464, 148, 2101248, 1048640, 524296, 28672, 448, 56] 2097412 (by decide +kernel) p513 c684

theorem c686 : goal 29 532574716 6 10 7 4 3 [148, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574716 6 9 7 4 3 [148, 2101248, 1048640, 524296, 28672, 448, 56] 786464 (by decide +kernel) c683 c685

theorem c687 : goal 29 532574716 6 11 8 5 3 [2101248, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 532574716 6 10 8 5 3 [2101248, 1048640, 524296, 28672, 448, 56] 148 (by decide +kernel) c681 c686

theorem c688 : goal 29 532574717 7 12 8 5 3 [2101248, 1048640, 524296, 262145, 28672, 448, 56] :=
  @pairRule 29 532574717 6 11 8 5 3 [2101248, 1048640, 524296, 262145, 28672, 448, 56] 0 18 (by decide) rfl c687

theorem c689 : goal 29 532574719 8 13 8 5 3 [6, 2101248, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @pairRule 29 532574719 7 12 8 5 3 [6, 2101248, 1048640, 524296, 262145, 28672, 448, 56, 7] 1 2 (by decide) rfl c688

theorem c690 : goal 29 532574719 8 14 8 5 3 [2101248, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @splitRule 29 532574719 8 13 8 5 3 [2101248, 1048640, 524296, 262145, 28672, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c679 (by decide) (by decide) (by decide)) c689

theorem c691 : goal 29 532640255 9 15 8 5 3 [2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 532640255 8 14 8 5 3 [2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 16 17 (by decide) rfl c690

theorem c692 : goal 29 536604676 6 8 2 1 3 [4325376, 16388, 1572868, 73728, 4227072, 2101248, 229376, 28672] :=
  @splitRule 29 536604676 6 7 2 1 3 [4325376, 16388, 1572868, 73728, 4227072, 2101248, 229376, 28672] 10485760 (by decide +kernel) p520 p521

theorem c693 : goal 29 536604676 6 9 3 2 3 [16388, 1572868, 73728, 4227072, 2101248, 229376, 28672] :=
  @splitRule 29 536604676 6 8 3 2 3 [16388, 1572868, 73728, 4227072, 2101248, 229376, 28672] 4325376 (by decide +kernel) p519 (expand (k' := 3) (z' := 2) (w' := 3) c692 (by decide) (by decide) (by decide))

theorem c694 : goal 29 536604676 6 10 4 3 3 [1572868, 73728, 4227072, 2101248, 229376, 28672] :=
  @splitRule 29 536604676 6 9 4 3 3 [1572868, 73728, 4227072, 2101248, 229376, 28672] 16388 (by decide +kernel) p518 (expand (k' := 4) (z' := 3) (w' := 3) c693 (by decide) (by decide) (by decide))

theorem c695 : goal 29 536604676 6 11 5 4 3 [73728, 4227072, 2101248, 229376, 28672] :=
  @splitRule 29 536604676 6 10 5 4 3 [73728, 4227072, 2101248, 229376, 28672] 1572868 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p517 (by decide) (by decide) (by decide)) c694

theorem c696 : goal 29 536604676 6 12 5 4 3 [4227072, 2101248, 229376, 28672] :=
  @splitRule 29 536604676 6 11 5 4 3 [4227072, 2101248, 229376, 28672] 73728 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p516 (by decide) (by decide) (by decide)) c695

theorem c697 : goal 29 536604684 7 12 5 4 3 [4227072, 2101248, 524296, 229376, 28672, 56] :=
  @pinRule 29 536604684 6 12 5 4 3 [4227072, 2101248, 524296, 229376, 28672, 56] 3 rfl c696

theorem c698 : goal 29 536576046 6 10 3 2 3 [65540, 34, 4227072, 524296, 229376, 56] :=
  @splitRule 29 536576046 6 9 3 2 3 [65540, 34, 4227072, 524296, 229376, 56] 3276800 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p523 (by decide) (by decide) (by decide)) p524

theorem c699 : goal 29 536576046 6 11 3 3 3 [34, 4227072, 524296, 229376, 56] :=
  @splitRule 29 536576046 6 10 3 3 3 [34, 4227072, 524296, 229376, 56] 65540 (by decide +kernel) p522 (expand (k' := 3) (z' := 3) (w' := 3) c698 (by decide) (by decide) (by decide))

theorem c700 : goal 29 536580142 7 11 3 3 3 [34, 4227072, 2101248, 524296, 229376, 28672, 56] :=
  @pinRule 29 536580142 6 11 3 3 3 [34, 4227072, 2101248, 524296, 229376, 28672, 56] 12 rfl c699

theorem c701 : goal 29 536592430 5 9 5 4 3 [34, 4227072, 524296, 229376, 56] :=
  @splitRule 29 536592430 5 8 5 4 3 [34, 4227072, 524296, 229376, 56] 4210692 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p525 (by decide) (by decide) (by decide)) p526

theorem c702 : goal 29 536596526 6 10 5 4 3 [34, 4227072, 2101248, 524296, 229376, 56] :=
  @pairRule 29 536596526 5 9 5 4 3 [34, 4227072, 2101248, 524296, 229376, 56] 12 21 (by decide) rfl c701

theorem c703 : goal 29 536604718 7 11 5 4 3 [24576, 34, 4227072, 2101248, 524296, 229376, 28672, 56] :=
  @pairRule 29 536604718 6 10 5 4 3 [24576, 34, 4227072, 2101248, 524296, 229376, 28672, 56] 13 14 (by decide) rfl c702

theorem c704 : goal 29 536604718 7 12 5 4 3 [34, 4227072, 2101248, 524296, 229376, 28672, 56] :=
  @splitRule 29 536604718 7 11 5 4 3 [34, 4227072, 2101248, 524296, 229376, 28672, 56] 24576 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c700 (by decide) (by decide) (by decide)) c703

theorem c705 : goal 29 536604718 7 13 5 4 3 [4227072, 2101248, 524296, 229376, 28672, 56] :=
  @splitRule 29 536604718 7 12 5 4 3 [4227072, 2101248, 524296, 229376, 28672, 56] 34 (by decide +kernel) c697 c704

theorem c706 : goal 29 536604782 8 13 5 4 3 [4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @pinRule 29 536604782 7 13 5 4 3 [4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 6 rfl c705

theorem c707 : goal 29 530276700 6 9 3 3 3 [8196, 524292, 272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530276700 6 8 3 3 3 [8196, 524292, 272, 1048640, 524296, 448, 56] 24576 (by decide +kernel) p529 (expand (k' := 3) (z' := 3) (w' := 3) p530 (by decide) (by decide) (by decide))

theorem c708 : goal 29 530276700 6 10 3 3 3 [524292, 272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530276700 6 9 3 3 3 [524292, 272, 1048640, 524296, 448, 56] 8196 (by decide +kernel) p528 c707

theorem c709 : goal 29 530276700 6 11 3 3 3 [272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530276700 6 10 3 3 3 [272, 1048640, 524296, 448, 56] 524292 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p527 (by decide) (by decide) (by decide)) c708

theorem c710 : goal 29 530309468 7 11 3 3 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 530309468 6 11 3 3 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] 15 rfl c709

theorem c711 : goal 29 533979474 6 10 3 3 3 [4194306, 272, 4227072, 1048640, 229376, 448] :=
  @splitRule 29 533979474 6 9 3 3 3 [4194306, 272, 4227072, 1048640, 229376, 448] 8194 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p531 (by decide) (by decide) (by decide)) p532

theorem c712 : goal 29 533979482 7 10 3 3 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 533979482 6 10 3 3 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 3 rfl c711

theorem c713 : goal 29 534503774 7 9 4 3 3 [24578, 524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534503774 7 8 4 3 3 [24578, 524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 4194304 (by decide +kernel) p534 (expand (k' := 4) (z' := 3) (w' := 3) p535 (by decide) (by decide) (by decide))

theorem c714 : goal 29 534503774 7 10 5 4 3 [524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534503774 7 9 5 4 3 [524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 24578 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p533 (by decide) (by decide) (by decide)) c713

theorem c715 : goal 29 534503774 7 11 5 4 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534503774 7 10 5 4 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 524292 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c712 (by decide) (by decide) (by decide)) c714

theorem c716 : goal 29 534503774 7 12 5 4 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534503774 7 11 5 4 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] 4194306 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c710 (by decide) (by decide) (by decide)) c715

theorem c717 : goal 29 534507870 8 12 5 4 3 [272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @pinRule 29 534507870 7 12 5 4 3 [272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 12 rfl c716

theorem c718 : goal 29 536080756 7 9 3 2 3 [8196, 20, 2097184, 272, 4227072, 2101248, 1048640, 229376, 28672, 448] :=
  @splitRule 29 536080756 7 8 3 2 3 [8196, 20, 2097184, 272, 4227072, 2101248, 1048640, 229376, 28672, 448] 69632 (by decide +kernel) p538 (expand (k' := 3) (z' := 2) (w' := 3) p539 (by decide) (by decide) (by decide))

theorem c719 : goal 29 536080756 7 10 3 2 3 [20, 2097184, 272, 4227072, 2101248, 1048640, 229376, 28672, 448] :=
  @splitRule 29 536080756 7 9 3 2 3 [20, 2097184, 272, 4227072, 2101248, 1048640, 229376, 28672, 448] 8196 (by decide +kernel) p537 c718

theorem c720 : goal 29 536080756 7 11 3 3 3 [2097184, 272, 4227072, 2101248, 1048640, 229376, 28672, 448] :=
  @splitRule 29 536080756 7 10 3 3 3 [2097184, 272, 4227072, 2101248, 1048640, 229376, 28672, 448] 20 (by decide +kernel) p536 (expand (k' := 3) (z' := 3) (w' := 3) c719 (by decide) (by decide) (by decide))

theorem c721 : goal 29 536080764 8 11 3 3 3 [2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @pinRule 29 536080764 7 11 3 3 3 [2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 3 rfl c720

theorem c722 : goal 29 531853686 6 10 5 3 3 [2097184, 272, 2101248, 1048640, 28672, 448, 56] :=
  @splitRule 29 531853686 6 9 5 3 3 [2097184, 272, 2101248, 1048640, 28672, 448, 56] 256 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p540 (by decide) (by decide) (by decide)) p541

theorem c723 : goal 29 532377974 7 10 5 3 3 [524290, 2097184, 272, 2101248, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 532377974 6 10 5 3 3 [524290, 2097184, 272, 2101248, 1048640, 524296, 28672, 448, 56] 19 rfl c722

theorem c724 : goal 29 532410742 8 10 5 3 3 [524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @pinRule 29 532410742 7 10 5 3 3 [524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 15 rfl c723

theorem c725 : goal 29 536605054 8 9 4 2 3 [8194, 4194312, 524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536605054 8 8 4 2 3 [8194, 4194312, 524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 589824 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p543 (by decide) (by decide) (by decide)) p544

theorem c726 : goal 29 536605054 8 10 4 2 3 [4194312, 524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536605054 8 9 4 2 3 [4194312, 524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 8194 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p542 (by decide) (by decide) (by decide)) c725

theorem c727 : goal 29 536605054 8 11 5 3 3 [524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536605054 8 10 5 3 3 [524290, 2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 4194312 (by decide +kernel) c724 (expand (k' := 5) (z' := 3) (w' := 3) c726 (by decide) (by decide) (by decide))

theorem c728 : goal 29 536605054 8 12 5 3 3 [2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536605054 8 11 5 3 3 [2097184, 272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 524290 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c721 (by decide) (by decide) (by decide)) c727

theorem c729 : goal 29 536605054 8 13 5 4 3 [272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536605054 8 12 5 4 3 [272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 2097184 (by decide +kernel) c717 (expand (k' := 5) (z' := 4) (w' := 3) c728 (by decide) (by decide) (by decide))

theorem c730 : goal 29 536605054 8 14 5 4 3 [4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536605054 8 13 5 4 3 [4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 272 (by decide +kernel) c706 c729

theorem c731 : goal 29 536605055 9 14 5 4 3 [4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 536605055 8 14 5 4 3 [4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 0 rfl c730

theorem c732 : goal 29 528449733 7 9 1 1 3 [52428800, 524292, 262272, 4227072, 1048640, 262145, 229376, 448, 7] :=
  @splitRule 29 528449733 7 8 1 1 3 [52428800, 524292, 262272, 4227072, 1048640, 262145, 229376, 448, 7] 589824 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p547 (by decide) (by decide) (by decide)) p548

theorem c733 : goal 29 528449733 7 10 2 2 3 [524292, 262272, 4227072, 1048640, 262145, 229376, 448, 7] :=
  @splitRule 29 528449733 7 9 2 2 3 [524292, 262272, 4227072, 1048640, 262145, 229376, 448, 7] 52428800 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) p546 (by decide) (by decide) (by decide)) c732

theorem c734 : goal 29 528449733 7 11 2 2 3 [262272, 4227072, 1048640, 262145, 229376, 448, 7] :=
  @splitRule 29 528449733 7 10 2 2 3 [262272, 4227072, 1048640, 262145, 229376, 448, 7] 524292 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p545 (by decide) (by decide) (by decide)) c733

theorem c735 : goal 29 528453829 8 11 2 2 3 [262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @pinRule 29 528453829 7 11 2 2 3 [262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 12 rfl c734

theorem c736 : goal 29 528470469 8 11 4 3 3 [16640, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528470469 8 10 4 3 3 [16640, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 128 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p549 (by decide) (by decide) (by decide)) p550

theorem c737 : goal 29 528470469 8 12 4 3 3 [262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528470469 8 11 4 3 3 [262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 16640 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c735 (by decide) (by decide) (by decide)) c736

theorem c738 : goal 29 526361031 7 11 4 3 3 [8194, 262272, 4227072, 1048640, 262145, 229376, 448, 7] :=
  @splitRule 29 526361031 7 10 4 3 3 [8194, 262272, 4227072, 1048640, 262145, 229376, 448, 7] 196608 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p551 (by decide) (by decide) (by decide)) p552

theorem c739 : goal 29 526365127 8 11 4 3 3 [8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @pinRule 29 526365127 7 11 4 3 3 [8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 12 rfl c738

theorem c740 : goal 29 526377159 7 9 3 2 3 [1114112, 8194, 262272, 4227072, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 526377159 7 8 3 2 3 [1114112, 8194, 262272, 4227072, 1048640, 262145, 229376, 28672, 448, 7] 131074 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p554 (by decide) (by decide) (by decide)) (expand (k' := 3) (z' := 2) (w' := 3) p555 (by decide) (by decide) (by decide))

theorem c741 : goal 29 526377159 7 10 3 3 3 [8194, 262272, 4227072, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 526377159 7 9 3 3 3 [8194, 262272, 4227072, 1048640, 262145, 229376, 28672, 448, 7] 1114112 (by decide +kernel) p553 (expand (k' := 3) (z' := 3) (w' := 3) c740 (by decide) (by decide) (by decide))

theorem c742 : goal 29 528474311 8 10 3 3 3 [2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @pinRule 29 528474311 7 10 3 3 3 [2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 21 rfl c741

theorem c743 : goal 29 528150982 7 9 5 3 3 [4352, 2113536, 8194, 4227072, 2101248, 1048640, 229376, 28672, 448, 7] :=
  @splitRule 29 528150982 7 8 5 3 3 [4352, 2113536, 8194, 4227072, 2101248, 1048640, 229376, 28672, 448, 7] 16384 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p556 (by decide) (by decide) (by decide)) p557

theorem c744 : goal 29 528413126 8 9 5 3 3 [4352, 2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @pinRule 29 528413126 7 9 5 3 3 [4352, 2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 18 rfl c743

theorem c745 : goal 29 528478663 8 9 4 2 3 [65537, 4352, 2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528478663 8 8 4 2 3 [65537, 4352, 2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 147456 (by decide +kernel) p558 p559

theorem c746 : goal 29 528478663 8 10 5 3 3 [4352, 2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528478663 8 9 5 3 3 [4352, 2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 65537 (by decide +kernel) c744 (expand (k' := 5) (z' := 3) (w' := 3) c745 (by decide) (by decide) (by decide))

theorem c747 : goal 29 528478663 8 11 5 3 3 [2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528478663 8 10 5 3 3 [2113536, 8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 4352 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c742 (by decide) (by decide) (by decide)) c746

theorem c748 : goal 29 528478663 8 12 5 3 3 [8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528478663 8 11 5 3 3 [8194, 262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 2113536 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c739 (by decide) (by decide) (by decide)) c747

theorem c749 : goal 29 528478663 8 13 5 3 3 [262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] :=
  @splitRule 29 528478663 8 12 5 3 3 [262272, 4227072, 2101248, 1048640, 262145, 229376, 28672, 448, 7] 8194 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c737 (by decide) (by decide) (by decide)) c748

theorem c750 : goal 29 528478671 9 13 5 3 3 [262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 528478671 8 13 5 3 3 [262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 3 rfl c749

theorem c751 : goal 29 536793336 8 9 3 2 3 [9437184, 17039360, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536793336 8 8 3 2 3 [9437184, 17039360, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 540672 (by decide +kernel) p562 (expand (k' := 3) (z' := 2) (w' := 3) p563 (by decide) (by decide) (by decide))

theorem c752 : goal 29 536793336 8 10 4 3 3 [17039360, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536793336 8 9 4 3 3 [17039360, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 9437184 (by decide +kernel) p561 (expand (k' := 4) (z' := 3) (w' := 3) c751 (by decide) (by decide) (by decide))

theorem c753 : goal 29 536793336 8 11 4 3 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] :=
  @splitRule 29 536793336 8 10 4 3 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56] 17039360 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p560 (by decide) (by decide) (by decide)) c752

theorem c754 : goal 29 536793337 9 11 4 3 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 536793337 8 11 4 3 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 0 rfl c753

theorem c755 : goal 29 519819325 7 9 2 2 3 [8388609, 65540, 8388656, 4227072, 2101248, 524296, 229376, 28672, 56, 7] :=
  @splitRule 29 519819325 7 8 2 2 3 [8388609, 65540, 8388656, 4227072, 2101248, 524296, 229376, 28672, 56, 7] 4210688 (by decide +kernel) p565 (expand (k' := 2) (z' := 2) (w' := 3) p566 (by decide) (by decide) (by decide))

theorem c756 : goal 29 519819325 7 10 3 2 3 [65540, 8388656, 4227072, 2101248, 524296, 229376, 28672, 56, 7] :=
  @splitRule 29 519819325 7 9 3 2 3 [65540, 8388656, 4227072, 2101248, 524296, 229376, 28672, 56, 7] 8388609 (by decide +kernel) p564 (expand (k' := 3) (z' := 2) (w' := 3) c755 (by decide) (by decide) (by decide))

theorem c757 : goal 29 520081469 8 10 3 2 3 [65540, 8388656, 262272, 4227072, 2101248, 524296, 262145, 229376, 28672, 56, 7] :=
  @pinRule 29 520081469 7 10 3 2 3 [65540, 8388656, 262272, 4227072, 2101248, 524296, 262145, 229376, 28672, 56, 7] 18 rfl c756

theorem c758 : goal 29 520081533 9 10 3 2 3 [65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 520081533 8 10 3 2 3 [65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 6 rfl c757

theorem c759 : goal 29 536858877 9 9 4 2 3 [16400, 16777344, 65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536858877 9 8 4 2 3 [16400, 16777344, 65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 1179648 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p568 (by decide) (by decide) (by decide)) p569

theorem c760 : goal 29 536858877 9 10 4 2 3 [16777344, 65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536858877 9 9 4 2 3 [16777344, 65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 16400 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p567 (by decide) (by decide) (by decide)) c759

theorem c761 : goal 29 536858877 9 11 4 2 3 [65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536858877 9 10 4 2 3 [65540, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 16777344 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c758 (by decide) (by decide) (by decide)) c760

theorem c762 : goal 29 536858877 9 12 4 3 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536858877 9 11 4 3 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 65540 (by decide +kernel) c754 (expand (k' := 4) (z' := 3) (w' := 3) c761 (by decide) (by decide) (by decide))

theorem c763 : goal 29 519762414 8 9 3 2 3 [524416, 8450, 8388656, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 519762414 8 8 3 2 3 [524416, 8450, 8388656, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56, 7] 1048704 (by decide +kernel) p571 (expand (k' := 3) (z' := 2) (w' := 3) p572 (by decide) (by decide) (by decide))

theorem c764 : goal 29 519762414 8 10 3 2 3 [8450, 8388656, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 519762414 8 9 3 2 3 [8450, 8388656, 4227072, 2101248, 1048640, 524296, 229376, 28672, 448, 56, 7] 524416 (by decide +kernel) p570 c763

theorem c765 : goal 29 520024558 9 10 3 2 3 [8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 520024558 8 10 3 2 3 [8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 18 rfl c764

theorem c766 : goal 29 536773103 8 9 2 1 3 [16777217, 8450, 8388656, 262272, 4227072, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @splitRule 29 536773103 8 8 2 1 3 [16777217, 8450, 8388656, 262272, 4227072, 1048640, 524296, 262145, 229376, 448, 56, 7] 1179648 (by decide +kernel) p573 p574

theorem c767 : goal 29 536777199 9 9 2 1 3 [16777217, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 536777199 8 9 2 1 3 [16777217, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 12 rfl c766

theorem c768 : goal 29 536801775 9 10 6 3 3 [16777217, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536801775 9 9 6 3 3 [16777217, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 24576 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c767 (by decide) (by decide) (by decide)) p575

theorem c769 : goal 29 536801775 9 11 6 3 3 [8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536801775 9 10 6 3 3 [8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 16777217 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c765 (by decide) (by decide) (by decide)) c768

theorem c770 : goal 29 531067319 6 9 5 3 3 [65552, 8450, 8388656, 262272, 2101248, 262145, 28672, 7] :=
  @splitRule 29 531067319 6 8 5 3 3 [65552, 8450, 8388656, 262272, 2101248, 262145, 28672, 7] 33 (by decide +kernel) p576 (expand (k' := 5) (z' := 3) (w' := 3) p577 (by decide) (by decide) (by decide))

theorem c771 : goal 29 531067327 7 9 5 3 3 [65552, 8450, 8388656, 262272, 2101248, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 531067327 6 9 5 3 3 [65552, 8450, 8388656, 262272, 2101248, 524296, 262145, 28672, 56, 7] 3 rfl c770

theorem c772 : goal 29 531067327 6 9 6 3 3 [65552, 8450, 8388656, 262272, 2101248, 262145, 28672, 56, 7] :=
  @splitRule 29 531067327 6 8 6 3 3 [65552, 8450, 8388656, 262272, 2101248, 262145, 28672, 56, 7] 65537 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p578 (by decide) (by decide) (by decide)) p579

theorem c773 : goal 29 531591615 7 9 6 3 3 [524288, 65552, 8450, 8388656, 262272, 2101248, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 531591615 6 9 6 3 3 [524288, 65552, 8450, 8388656, 262272, 2101248, 524296, 262145, 28672, 56, 7] 19 rfl c772

theorem c774 : goal 29 531591615 7 10 6 3 3 [65552, 8450, 8388656, 262272, 2101248, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 531591615 7 9 6 3 3 [65552, 8450, 8388656, 262272, 2101248, 524296, 262145, 28672, 56, 7] 524288 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c771 (by decide) (by decide) (by decide)) c773

theorem c775 : goal 29 531624383 8 10 6 3 3 [65552, 8450, 8388656, 262272, 4227072, 2101248, 524296, 262145, 229376, 28672, 56, 7] :=
  @pinRule 29 531624383 7 10 6 3 3 [65552, 8450, 8388656, 262272, 4227072, 2101248, 524296, 262145, 229376, 28672, 56, 7] 15 rfl c774

theorem c776 : goal 29 531624447 9 10 6 3 3 [65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 531624447 8 10 6 3 3 [65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 6 rfl c775

theorem c777 : goal 29 536867327 9 8 4 1 3 [2097156, 2162688, 5242880, 65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 7 4 1 3 [2097156, 2162688, 5242880, 65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 4098 (by decide +kernel) p582 (expand (k' := 4) (z' := 1) (w' := 3) p583 (by decide) (by decide) (by decide))

theorem c778 : goal 29 536867327 9 9 4 1 3 [2162688, 5242880, 65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 8 4 1 3 [2162688, 5242880, 65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 2097156 (by decide +kernel) p581 c777

theorem c779 : goal 29 536867327 9 10 5 2 3 [5242880, 65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 9 5 2 3 [5242880, 65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 2162688 (by decide +kernel) p580 (expand (k' := 5) (z' := 2) (w' := 3) c778 (by decide) (by decide) (by decide))

theorem c780 : goal 29 536867327 9 11 6 3 3 [65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 10 6 3 3 [65552, 8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 5242880 (by decide +kernel) c776 (expand (k' := 6) (z' := 3) (w' := 3) c779 (by decide) (by decide) (by decide))

theorem c781 : goal 29 536867327 9 12 6 3 3 [8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 11 6 3 3 [8450, 8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 65552 (by decide +kernel) c769 c780

theorem c782 : goal 29 536867327 9 13 7 4 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 12 7 4 3 [8388656, 262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 8450 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c762 (by decide) (by decide) (by decide)) c781

theorem c783 : goal 29 536867327 9 14 8 5 3 [262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 13 8 5 3 [262272, 4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 8388656 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c750 (by decide) (by decide) (by decide)) c782

theorem c784 : goal 29 536867327 9 15 8 5 3 [4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 14 8 5 3 [4227072, 2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 262272 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c731 (by decide) (by decide) (by decide)) c783

theorem c785 : goal 29 536867327 9 16 8 5 3 [2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 15 8 5 3 [2101248, 1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 4227072 (by decide +kernel) c691 c784

theorem c786 : goal 29 536867327 9 17 8 5 3 [1048640, 524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 16 8 5 3 [1048640, 524296, 262145, 229376, 28672, 448, 56, 7] 2101248 (by decide +kernel) c660 c785

theorem c787 : goal 29 536867327 9 18 8 5 3 [524296, 262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 17 8 5 3 [524296, 262145, 229376, 28672, 448, 56, 7] 1048640 (by decide +kernel) c609 c786

theorem c788 : goal 29 536867327 9 19 8 5 3 [262145, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 18 8 5 3 [262145, 229376, 28672, 448, 56, 7] 524296 (by decide +kernel) c534 c787

theorem c789 : goal 29 536867327 9 20 8 5 3 [229376, 28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 19 8 5 3 [229376, 28672, 448, 56, 7] 262145 (by decide +kernel) c434 c788

theorem c790 : goal 29 536867327 9 21 9 6 3 [28672, 448, 56, 7] :=
  @splitRule 29 536867327 9 20 9 6 3 [28672, 448, 56, 7] 229376 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) c293 (by decide) (by decide) (by decide)) c789

theorem c791 : goal 29 536867327 9 22 10 7 3 [448, 56, 7] :=
  @splitRule 29 536867327 9 21 10 7 3 [448, 56, 7] 28672 (by decide +kernel) (expand (k' := 9) (z' := 7) (w' := 3) c217 (by decide) (by decide) (by decide)) c790

theorem c792 : goal 29 532680700 7 15 2 2 3 [3584, 448, 56] :=
  @splitRule 29 532680700 7 14 2 2 3 [3584, 448, 56] 8 (by decide +kernel) p585 p586

theorem c793 : goal 29 532680702 8 16 2 2 3 [3584, 448, 56, 7] :=
  @pairRule 29 532680702 7 15 2 2 3 [3584, 448, 56, 7] 1 2 (by decide) rfl c792

theorem c794 : goal 29 522194941 7 11 1 1 3 [33554440, 16777220, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 522194941 7 10 1 1 3 [33554440, 16777220, 2097153, 3584, 448, 56, 7] 67108928 (by decide +kernel) p590 p591

theorem c795 : goal 29 522194941 7 12 1 1 3 [16777220, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 522194941 7 11 1 1 3 [16777220, 2097153, 3584, 448, 56, 7] 33554440 (by decide +kernel) p589 c794

theorem c796 : goal 29 522194941 7 13 1 1 3 [2097153, 3584, 448, 56, 7] :=
  @splitRule 29 522194941 7 12 1 1 3 [2097153, 3584, 448, 56, 7] 16777220 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p588 (by decide) (by decide) (by decide)) c795

theorem c797 : goal 29 530583549 8 14 1 1 3 [25165824, 2097153, 3584, 448, 56, 7] :=
  @pairRule 29 530583549 7 13 1 1 3 [25165824, 2097153, 3584, 448, 56, 7] 23 24 (by decide) rfl c796

theorem c798 : goal 29 530583549 8 15 1 1 3 [2097153, 3584, 448, 56, 7] :=
  @splitRule 29 530583549 8 14 1 1 3 [2097153, 3584, 448, 56, 7] 25165824 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p587 (by decide) (by decide) (by decide)) c797

theorem c799 : goal 29 520097767 5 11 2 2 3 [3584, 448, 7] :=
  @splitRule 29 520097767 5 10 2 2 3 [3584, 448, 7] 33 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p594 (by decide) (by decide) (by decide)) p595

theorem c800 : goal 29 524292071 6 11 2 2 3 [4194304, 4194306, 3584, 448, 7] :=
  @pinRule 29 524292071 5 11 2 2 3 [4194304, 4194306, 3584, 448, 7] 22 rfl c799

theorem c801 : goal 29 524292071 6 12 2 2 3 [4194306, 3584, 448, 7] :=
  @splitRule 29 524292071 6 11 2 2 3 [4194306, 3584, 448, 7] 4194304 (by decide +kernel) p593 c800

theorem c802 : goal 29 526389223 7 12 2 2 3 [2097152, 4194306, 2097153, 3584, 448, 7] :=
  @pinRule 29 526389223 6 12 2 2 3 [2097152, 4194306, 2097153, 3584, 448, 7] 21 rfl c801

theorem c803 : goal 29 526389223 7 13 2 2 3 [4194306, 2097153, 3584, 448, 7] :=
  @splitRule 29 526389223 7 12 2 2 3 [4194306, 2097153, 3584, 448, 7] 2097152 (by decide +kernel) p592 c802

theorem c804 : goal 29 526389239 8 14 2 2 3 [4194306, 2097153, 3584, 448, 56, 7] :=
  @pairRule 29 526389239 7 13 2 2 3 [4194306, 2097153, 3584, 448, 56, 7] 4 5 (by decide) rfl c803

theorem c805 : goal 29 515903295 6 10 1 1 3 [257, 8388616, 4194306, 3584, 56, 7] :=
  @splitRule 29 515903295 6 9 1 1 3 [257, 8388616, 4194306, 3584, 56, 7] 33554944 (by decide +kernel) p598 p599

theorem c806 : goal 29 515903295 6 11 1 1 3 [8388616, 4194306, 3584, 56, 7] :=
  @splitRule 29 515903295 6 10 1 1 3 [8388616, 4194306, 3584, 56, 7] 257 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p597 (by decide) (by decide) (by decide)) c805

theorem c807 : goal 29 518000447 7 11 1 1 3 [2097152, 8388616, 4194306, 2097153, 3584, 56, 7] :=
  @pinRule 29 518000447 6 11 1 1 3 [2097152, 8388616, 4194306, 2097153, 3584, 56, 7] 21 rfl c806

theorem c808 : goal 29 518000447 7 12 2 2 3 [8388616, 4194306, 2097153, 3584, 56, 7] :=
  @splitRule 29 518000447 7 11 2 2 3 [8388616, 4194306, 2097153, 3584, 56, 7] 2097152 (by decide +kernel) p596 (expand (k' := 2) (z' := 2) (w' := 3) c807 (by decide) (by decide) (by decide))

theorem c809 : goal 29 518000575 8 13 2 2 3 [8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @pairRule 29 518000575 7 12 2 2 3 [8388616, 4194306, 2097153, 3584, 448, 56, 7] 7 8 (by decide) rfl c808

theorem c810 : goal 29 534777711 8 9 1 1 3 [67108868, 67109376, 33554464, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777711 8 8 1 1 3 [67108868, 67109376, 33554464, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 136314880 (by decide +kernel) p603 p604

theorem c811 : goal 29 534777711 8 10 1 1 3 [67109376, 33554464, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777711 8 9 1 1 3 [67109376, 33554464, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 67108868 (by decide +kernel) p602 c810

theorem c812 : goal 29 534777711 8 11 1 1 3 [33554464, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777711 8 10 1 1 3 [33554464, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 67109376 (by decide +kernel) p601 c811

theorem c813 : goal 29 534777711 8 12 1 1 3 [16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777711 8 11 1 1 3 [16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 33554464 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p600 (by decide) (by decide) (by decide)) c812

theorem c814 : goal 29 501221887 7 9 1 1 3 [67110916, 144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] :=
  @splitRule 29 501221887 7 8 1 1 3 [67110916, 144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] 8388864 (by decide +kernel) p605 p606

theorem c815 : goal 29 501221887 7 10 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] :=
  @splitRule 29 501221887 7 9 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 448, 56, 7] 67110916 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) p171 (by decide) (by decide) (by decide)) c814

theorem c816 : goal 29 501222911 8 11 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @pairRule 29 501222911 7 10 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 10 11 (by decide) rfl c815

theorem c817 : goal 29 534777855 8 9 1 1 3 [1032, 8388640, 33554944, 144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 8 1 1 3 [1032, 8388640, 33554944, 144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 288 (by decide +kernel) p609 p610

theorem c818 : goal 29 534777855 8 10 1 1 3 [8388640, 33554944, 144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 9 1 1 3 [8388640, 33554944, 144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 1032 (by decide +kernel) p608 c817

theorem c819 : goal 29 534777855 8 11 1 1 3 [33554944, 144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 10 1 1 3 [33554944, 144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 8388640 (by decide +kernel) p607 c818

theorem c820 : goal 29 534777855 8 12 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 11 2 2 3 [144, 16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 33554944 (by decide +kernel) c816 (expand (k' := 2) (z' := 2) (w' := 3) c819 (by decide) (by decide) (by decide))

theorem c821 : goal 29 534777855 8 13 2 2 3 [16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 12 2 2 3 [16777280, 8388616, 4194306, 2097153, 3584, 448, 56, 7] 144 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c813 (by decide) (by decide) (by decide)) c820

theorem c822 : goal 29 534777855 8 14 2 2 3 [8388616, 4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 13 2 2 3 [8388616, 4194306, 2097153, 3584, 448, 56, 7] 16777280 (by decide +kernel) c809 c821

theorem c823 : goal 29 534777855 8 15 2 2 3 [4194306, 2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 14 2 2 3 [4194306, 2097153, 3584, 448, 56, 7] 8388616 (by decide +kernel) c804 c822

theorem c824 : goal 29 534777855 8 16 2 2 3 [2097153, 3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 15 2 2 3 [2097153, 3584, 448, 56, 7] 4194306 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c798 (by decide) (by decide) (by decide)) c823

theorem c825 : goal 29 534777855 8 17 2 2 3 [3584, 448, 56, 7] :=
  @splitRule 29 534777855 8 16 2 2 3 [3584, 448, 56, 7] 2097153 (by decide +kernel) c793 c824

theorem c826 : goal 29 535826431 9 18 2 2 3 [3145728, 3584, 448, 56, 7] :=
  @pairRule 29 535826431 8 17 2 2 3 [3145728, 3584, 448, 56, 7] 20 21 (by decide) rfl c825

theorem c827 : goal 29 535826431 9 19 2 2 3 [3584, 448, 56, 7] :=
  @splitRule 29 535826431 9 18 2 2 3 [3584, 448, 56, 7] 3145728 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p584 (by decide) (by decide) (by decide)) c826

theorem c828 : goal 29 528486392 5 11 2 2 3 [3584, 448, 56] :=
  @splitRule 29 528486392 5 10 2 2 3 [3584, 448, 56] 8388616 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p612 (by decide) (by decide) (by decide)) p613

theorem c829 : goal 29 532680696 6 12 2 2 3 [12582912, 3584, 448, 56] :=
  @pairRule 29 532680696 5 11 2 2 3 [12582912, 3584, 448, 56] 22 23 (by decide) rfl c828

theorem c830 : goal 29 532680696 6 13 2 2 3 [3584, 448, 56] :=
  @splitRule 29 532680696 6 12 2 2 3 [3584, 448, 56] 12582912 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p611 (by decide) (by decide) (by decide)) c829

theorem c831 : goal 29 534777848 5 10 4 2 3 [4194368, 2097160, 3584, 448, 56] :=
  @splitRule 29 534777848 5 9 4 2 3 [4194368, 2097160, 3584, 448, 56] 8388752 (by decide +kernel) p616 (expand (k' := 3) (z' := 1) (w' := 3) p617 (by decide) (by decide) (by decide))

theorem c832 : goal 29 534777848 5 11 4 2 3 [2097160, 3584, 448, 56] :=
  @splitRule 29 534777848 5 10 4 2 3 [2097160, 3584, 448, 56] 4194368 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p615 (by decide) (by decide) (by decide)) c831

theorem c833 : goal 29 534777848 5 12 4 2 3 [3584, 448, 56] :=
  @splitRule 29 534777848 5 11 4 2 3 [3584, 448, 56] 2097160 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p614 (by decide) (by decide) (by decide)) c832

theorem c834 : goal 29 534777852 6 13 4 2 3 [2097156, 3584, 448, 56] :=
  @pairRule 29 534777852 5 12 4 2 3 [2097156, 3584, 448, 56] 2 21 (by decide) rfl c833

theorem c835 : goal 29 534777852 6 14 4 2 3 [3584, 448, 56] :=
  @splitRule 29 534777852 6 13 4 2 3 [3584, 448, 56] 2097156 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c830 (by decide) (by decide) (by decide)) c834

theorem c836 : goal 29 534777854 7 15 4 2 3 [3584, 448, 56, 7] :=
  @pairRule 29 534777854 6 14 4 2 3 [3584, 448, 56, 7] 1 2 (by decide) rfl c835

theorem c837 : goal 29 470814717 6 11 0 0 3 [1048577, 3584, 448, 56, 7] :=
  @splitRule 29 470814717 6 10 0 0 3 [1048577, 3584, 448, 56, 7] 1048580 (by decide +kernel) p619 p620

theorem c838 : goal 29 504369149 7 12 0 0 3 [100663296, 1048577, 3584, 448, 56, 7] :=
  @pairRule 29 504369149 6 11 0 0 3 [100663296, 1048577, 3584, 448, 56, 7] 25 26 (by decide) rfl c837

theorem c839 : goal 29 504369149 7 13 0 0 3 [1048577, 3584, 448, 56, 7] :=
  @splitRule 29 504369149 7 12 0 0 3 [1048577, 3584, 448, 56, 7] 100663296 (by decide +kernel) p618 c838

theorem c840 : goal 29 520097788 5 11 2 2 3 [3584, 448, 56] :=
  @splitRule 29 520097788 5 10 2 2 3 [3584, 448, 56] 12 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p612 (by decide) (by decide) (by decide)) p621

theorem c841 : goal 29 520097790 6 12 2 2 3 [16777218, 3584, 448, 56] :=
  @pairRule 29 520097790 5 11 2 2 3 [16777218, 3584, 448, 56] 1 24 (by decide) rfl c840

theorem c842 : goal 29 520097791 7 12 2 2 3 [16777218, 1048577, 3584, 448, 56, 7] :=
  @pinRule 29 520097791 6 12 2 2 3 [16777218, 1048577, 3584, 448, 56, 7] 0 rfl c841

theorem c843 : goal 29 520097791 6 10 1 1 3 [67108928, 33554440, 16777218, 3584, 448, 56, 7] :=
  @splitRule 29 520097791 6 9 1 1 3 [67108928, 33554440, 16777218, 3584, 448, 56, 7] 513 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p624 (by decide) (by decide) (by decide)) p625

theorem c844 : goal 29 520097791 6 11 1 1 3 [33554440, 16777218, 3584, 448, 56, 7] :=
  @splitRule 29 520097791 6 10 1 1 3 [33554440, 16777218, 3584, 448, 56, 7] 67108928 (by decide +kernel) p623 c843

theorem c845 : goal 29 520097791 6 12 1 1 3 [16777218, 3584, 448, 56, 7] :=
  @splitRule 29 520097791 6 11 1 1 3 [16777218, 3584, 448, 56, 7] 33554440 (by decide +kernel) p622 c844

theorem c846 : goal 29 521146367 7 12 1 1 3 [1048576, 16777218, 1048577, 3584, 448, 56, 7] :=
  @pinRule 29 521146367 6 12 1 1 3 [1048576, 16777218, 1048577, 3584, 448, 56, 7] 20 rfl c845

theorem c847 : goal 29 521146367 7 13 2 2 3 [16777218, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 521146367 7 12 2 2 3 [16777218, 1048577, 3584, 448, 56, 7] 1048576 (by decide +kernel) c842 (expand (k' := 2) (z' := 2) (w' := 3) c846 (by decide) (by decide) (by decide))

theorem c848 : goal 29 521146367 7 14 2 2 3 [1048577, 3584, 448, 56, 7] :=
  @splitRule 29 521146367 7 13 2 2 3 [1048577, 3584, 448, 56, 7] 16777218 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c839 (by decide) (by decide) (by decide)) c847

theorem c849 : goal 29 519049191 6 10 2 2 3 [34, 96, 14680064, 1048577, 3584, 448, 7] :=
  @splitRule 29 519049191 6 9 2 2 3 [34, 96, 14680064, 1048577, 3584, 448, 7] 33554434 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p628 (by decide) (by decide) (by decide)) p629

theorem c850 : goal 29 519049191 6 11 2 2 3 [96, 14680064, 1048577, 3584, 448, 7] :=
  @splitRule 29 519049191 6 10 2 2 3 [96, 14680064, 1048577, 3584, 448, 7] 34 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p627 (by decide) (by decide) (by decide)) c849

theorem c851 : goal 29 519049191 6 12 2 2 3 [14680064, 1048577, 3584, 448, 7] :=
  @splitRule 29 519049191 6 11 2 2 3 [14680064, 1048577, 3584, 448, 7] 96 (by decide +kernel) p626 c850

theorem c852 : goal 29 519049207 7 13 2 2 3 [14680064, 1048577, 3584, 448, 56, 7] :=
  @pairRule 29 519049207 6 12 2 2 3 [14680064, 1048577, 3584, 448, 56, 7] 4 5 (by decide) rfl c851

theorem c853 : goal 29 502271981 7 11 2 2 3 [67108928, 16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 502271981 7 10 2 2 3 [67108928, 16777224, 14680064, 1048577, 3584, 448, 56, 7] 135266308 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) p631 (by decide) (by decide) (by decide)) p632

theorem c854 : goal 29 502271981 7 12 2 2 3 [16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 502271981 7 11 2 2 3 [16777224, 14680064, 1048577, 3584, 448, 56, 7] 67108928 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p630 (by decide) (by decide) (by decide)) c853

theorem c855 : goal 29 535826411 7 10 1 1 3 [96, 33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826411 7 9 1 1 3 [96, 33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] 1048704 (by decide +kernel) p634 (expand (k' := 1) (z' := 1) (w' := 3) p635 (by decide) (by decide) (by decide))

theorem c856 : goal 29 535826411 7 11 1 1 3 [33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826411 7 10 1 1 3 [33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] 96 (by decide +kernel) p633 c855

theorem c857 : goal 29 535826431 7 10 2 2 3 [66, 20, 33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 9 2 2 3 [66, 20, 33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] 1048578 (by decide +kernel) p637 (expand (k' := 2) (z' := 2) (w' := 3) p638 (by decide) (by decide) (by decide))

theorem c858 : goal 29 535826431 7 11 2 2 3 [20, 33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 10 2 2 3 [20, 33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] 66 (by decide +kernel) p636 c857

theorem c859 : goal 29 535826431 7 12 2 2 3 [33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 11 2 2 3 [33554450, 16777224, 14680064, 1048577, 3584, 448, 56, 7] 20 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c856 (by decide) (by decide) (by decide)) c858

theorem c860 : goal 29 535826431 7 13 3 3 3 [16777224, 14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 12 3 3 3 [16777224, 14680064, 1048577, 3584, 448, 56, 7] 33554450 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 3) c854 (by decide) (by decide) (by decide)) c859

theorem c861 : goal 29 535826431 7 14 3 3 3 [14680064, 1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 13 3 3 3 [14680064, 1048577, 3584, 448, 56, 7] 16777224 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) c852 (by decide) (by decide) (by decide)) c860

theorem c862 : goal 29 535826431 7 15 4 4 3 [1048577, 3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 14 4 4 3 [1048577, 3584, 448, 56, 7] 14680064 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 3) c848 (by decide) (by decide) (by decide)) c861

theorem c863 : goal 29 535826431 7 16 4 4 3 [3584, 448, 56, 7] :=
  @splitRule 29 535826431 7 15 4 4 3 [3584, 448, 56, 7] 1048577 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c836 (by decide) (by decide) (by decide)) c862

theorem c864 : goal 29 536350719 8 17 4 4 3 [1572864, 3584, 448, 56, 7] :=
  @pairRule 29 536350719 7 16 4 4 3 [1572864, 3584, 448, 56, 7] 19 20 (by decide) rfl c863

theorem c865 : goal 29 536350719 8 18 4 4 3 [3584, 448, 56, 7] :=
  @splitRule 29 536350719 8 17 4 4 3 [3584, 448, 56, 7] 1572864 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c825 (by decide) (by decide) (by decide)) c864

theorem c866 : goal 29 536612863 9 19 4 4 3 [786432, 3584, 448, 56, 7] :=
  @pairRule 29 536612863 8 18 4 4 3 [786432, 3584, 448, 56, 7] 18 19 (by decide) rfl c865

theorem c867 : goal 29 536612863 9 20 4 4 3 [3584, 448, 56, 7] :=
  @splitRule 29 536612863 9 19 4 4 3 [3584, 448, 56, 7] 786432 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c827 (by decide) (by decide) (by decide)) c866

theorem c868 : goal 29 536579584 5 12 3 2 3 [229376, 3584] :=
  @splitRule 29 536579584 5 11 3 2 3 [229376, 3584] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p640 (by decide) (by decide) (by decide)) p641

theorem c869 : goal 29 536579840 6 13 3 2 3 [524544, 229376, 3584] :=
  @pairRule 29 536579840 5 12 3 2 3 [524544, 229376, 3584] 8 19 (by decide) rfl c868

theorem c870 : goal 29 536579840 6 14 3 2 3 [229376, 3584] :=
  @splitRule 29 536579840 6 13 3 2 3 [229376, 3584] 524544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p639 (by decide) (by decide) (by decide)) c869

theorem c871 : goal 29 536579968 7 15 3 2 3 [229376, 3584, 448] :=
  @pairRule 29 536579968 6 14 3 2 3 [229376, 3584, 448] 7 8 (by decide) rfl c870

theorem c872 : goal 29 536054240 6 10 3 2 3 [65792, 1081344, 2176, 96, 229376, 448] :=
  @splitRule 29 536054240 6 9 3 2 3 [65792, 1081344, 2176, 96, 229376, 448] 6422528 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p644 (by decide) (by decide) (by decide)) p645

theorem c873 : goal 29 536054240 6 11 3 3 3 [1081344, 2176, 96, 229376, 448] :=
  @splitRule 29 536054240 6 10 3 3 3 [1081344, 2176, 96, 229376, 448] 65792 (by decide +kernel) p643 (expand (k' := 3) (z' := 3) (w' := 3) c872 (by decide) (by decide) (by decide))

theorem c874 : goal 29 536054240 6 12 3 3 3 [2176, 96, 229376, 448] :=
  @splitRule 29 536054240 6 11 3 3 3 [2176, 96, 229376, 448] 1081344 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p642 (by decide) (by decide) (by decide)) c873

theorem c875 : goal 29 536054240 6 13 3 3 3 [96, 229376, 448] :=
  @splitRule 29 536054240 6 12 3 3 3 [96, 229376, 448] 2176 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p209 (by decide) (by decide) (by decide)) c874

theorem c876 : goal 29 536055264 7 14 3 3 3 [96, 229376, 3584, 448] :=
  @pairRule 29 536055264 6 13 3 3 3 [96, 229376, 3584, 448] 10 11 (by decide) rfl c875

theorem c877 : goal 29 536578912 7 9 3 2 3 [4194560, 67584, 2129920, 1048608, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536578912 7 8 3 2 3 [4194560, 67584, 2129920, 1048608, 524800, 96, 229376, 3584, 448] 655360 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p650 (by decide) (by decide) (by decide)) p651

theorem c878 : goal 29 536578912 7 10 3 2 3 [67584, 2129920, 1048608, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536578912 7 9 3 2 3 [67584, 2129920, 1048608, 524800, 96, 229376, 3584, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p649 (by decide) (by decide) (by decide)) c877

theorem c879 : goal 29 536578912 7 11 3 3 3 [2129920, 1048608, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536578912 7 10 3 3 3 [2129920, 1048608, 524800, 96, 229376, 3584, 448] 67584 (by decide +kernel) p648 (expand (k' := 3) (z' := 3) (w' := 3) c878 (by decide) (by decide) (by decide))

theorem c880 : goal 29 536578912 7 12 3 3 3 [1048608, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536578912 7 11 3 3 3 [1048608, 524800, 96, 229376, 3584, 448] 2129920 (by decide +kernel) p647 c879

theorem c881 : goal 29 536578912 7 13 3 3 3 [524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536578912 7 12 3 3 3 [524800, 96, 229376, 3584, 448] 1048608 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p646 (by decide) (by decide) (by decide)) c880

theorem c882 : goal 29 535433184 6 9 4 3 3 [131328, 6422528, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 535433184 6 8 4 3 3 [131328, 6422528, 1152, 524800, 96, 3584, 448] 10487808 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p654 (by decide) (by decide) (by decide)) p655

theorem c883 : goal 29 535433184 6 10 4 3 3 [6422528, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 535433184 6 9 4 3 3 [6422528, 1152, 524800, 96, 3584, 448] 131328 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p653 (by decide) (by decide) (by decide)) c882

theorem c884 : goal 29 535433184 6 11 5 4 3 [1152, 524800, 96, 3584, 448] :=
  @splitRule 29 535433184 6 10 5 4 3 [1152, 524800, 96, 3584, 448] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p652 (by decide) (by decide) (by decide)) c883

theorem c885 : goal 29 535498720 7 12 5 4 3 [1152, 524800, 96, 229376, 3584, 448] :=
  @pairRule 29 535498720 6 11 5 4 3 [1152, 524800, 96, 229376, 3584, 448] 16 17 (by decide) rfl c884

theorem c886 : goal 29 533401568 6 9 4 3 3 [65792, 4390912, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 533401568 6 8 4 3 3 [65792, 4390912, 1152, 524800, 96, 3584, 448] 8521728 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p657 (by decide) (by decide) (by decide)) p658

theorem c887 : goal 29 533401568 6 10 4 3 3 [4390912, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 533401568 6 9 4 3 3 [4390912, 1152, 524800, 96, 3584, 448] 65792 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p656 (by decide) (by decide) (by decide)) c886

theorem c888 : goal 29 533401568 6 11 5 4 3 [1152, 524800, 96, 3584, 448] :=
  @splitRule 29 533401568 6 10 5 4 3 [1152, 524800, 96, 3584, 448] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p652 (by decide) (by decide) (by decide)) c887

theorem c889 : goal 29 533434336 7 11 5 4 3 [1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @pinRule 29 533434336 6 11 5 4 3 [1081344, 1152, 524800, 96, 229376, 3584, 448] 15 rfl c888

theorem c890 : goal 29 536579712 6 10 4 3 3 [3145728, 1081344, 1152, 524800, 229376, 3584] :=
  @splitRule 29 536579712 6 9 4 3 3 [3145728, 1081344, 1152, 524800, 229376, 3584] 12584960 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p659 (by decide) (by decide) (by decide)) p660

theorem c891 : goal 29 536579776 7 10 4 3 3 [3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @pinRule 29 536579776 6 10 4 3 3 [3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] 6 rfl c890

theorem c892 : goal 29 532318176 7 9 3 2 3 [288, 3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 532318176 7 8 3 2 3 [288, 3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p661 (by decide) (by decide) (by decide)) p662

theorem c893 : goal 29 536580064 7 9 4 3 3 [4261888, 288, 3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 8 4 3 3 [4261888, 288, 3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p663 (by decide) (by decide) (by decide)) p664

theorem c894 : goal 29 536580064 7 10 5 4 3 [288, 3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 9 5 4 3 [288, 3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] 4261888 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c892 (by decide) (by decide) (by decide)) c893

theorem c895 : goal 29 536580064 7 11 5 4 3 [3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 10 5 4 3 [3145728, 1081344, 1152, 524800, 96, 229376, 3584, 448] 288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c891 (by decide) (by decide) (by decide)) c894

theorem c896 : goal 29 536580064 7 12 5 4 3 [1081344, 1152, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 11 5 4 3 [1081344, 1152, 524800, 96, 229376, 3584, 448] 3145728 (by decide +kernel) c889 c895

theorem c897 : goal 29 536580064 7 13 5 4 3 [1152, 524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 12 5 4 3 [1152, 524800, 96, 229376, 3584, 448] 1081344 (by decide +kernel) c885 c896

theorem c898 : goal 29 536580064 7 14 5 4 3 [524800, 96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 13 5 4 3 [524800, 96, 229376, 3584, 448] 1152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c881 (by decide) (by decide) (by decide)) c897

theorem c899 : goal 29 536580064 7 15 5 4 3 [96, 229376, 3584, 448] :=
  @splitRule 29 536580064 7 14 5 4 3 [96, 229376, 3584, 448] 524800 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c876 (by decide) (by decide) (by decide)) c898

theorem c900 : goal 29 536580064 7 16 5 4 3 [229376, 3584, 448] :=
  @splitRule 29 536580064 7 15 5 4 3 [229376, 3584, 448] 96 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c871 (by decide) (by decide) (by decide)) c899

theorem c901 : goal 29 536580080 8 17 5 4 3 [229376, 3584, 448, 56] :=
  @pairRule 29 536580080 7 16 5 4 3 [229376, 3584, 448, 56] 4 5 (by decide) rfl c900

theorem c902 : goal 29 536053820 6 10 3 2 3 [65568, 1081344, 2064, 12, 229376, 56] :=
  @splitRule 29 536053820 6 9 3 2 3 [65568, 1081344, 2064, 12, 229376, 56] 6422528 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p667 (by decide) (by decide) (by decide)) p668

theorem c903 : goal 29 536053820 6 11 3 3 3 [1081344, 2064, 12, 229376, 56] :=
  @splitRule 29 536053820 6 10 3 3 3 [1081344, 2064, 12, 229376, 56] 65568 (by decide +kernel) p666 (expand (k' := 3) (z' := 3) (w' := 3) c902 (by decide) (by decide) (by decide))

theorem c904 : goal 29 536053820 6 12 3 3 3 [2064, 12, 229376, 56] :=
  @splitRule 29 536053820 6 11 3 3 3 [2064, 12, 229376, 56] 1081344 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p665 (by decide) (by decide) (by decide)) c903

theorem c905 : goal 29 536053820 6 13 3 3 3 [12, 229376, 56] :=
  @splitRule 29 536053820 6 12 3 3 3 [12, 229376, 56] 2064 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p233 (by decide) (by decide) (by decide)) c904

theorem c906 : goal 29 536054844 7 14 3 3 3 [12, 229376, 3584, 56] :=
  @pairRule 29 536054844 6 13 3 3 3 [12, 229376, 3584, 56] 10 11 (by decide) rfl c905

theorem c907 : goal 29 536054572 7 9 3 2 3 [4194308, 65792, 2129920, 1048608, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536054572 7 8 3 2 3 [4194308, 65792, 2129920, 1048608, 768, 12, 229376, 3584, 56] 133120 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p673 (by decide) (by decide) (by decide)) p674

theorem c908 : goal 29 536054572 7 10 3 2 3 [65792, 2129920, 1048608, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536054572 7 9 3 2 3 [65792, 2129920, 1048608, 768, 12, 229376, 3584, 56] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p672 (by decide) (by decide) (by decide)) c907

theorem c909 : goal 29 536054572 7 11 3 3 3 [2129920, 1048608, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536054572 7 10 3 3 3 [2129920, 1048608, 768, 12, 229376, 3584, 56] 65792 (by decide +kernel) p671 (expand (k' := 3) (z' := 3) (w' := 3) c908 (by decide) (by decide) (by decide))

theorem c910 : goal 29 536054572 7 12 3 3 3 [1048608, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536054572 7 11 3 3 3 [1048608, 768, 12, 229376, 3584, 56] 2129920 (by decide +kernel) p670 c909

theorem c911 : goal 29 536054572 7 13 3 3 3 [768, 12, 229376, 3584, 56] :=
  @splitRule 29 536054572 7 12 3 3 3 [768, 12, 229376, 3584, 56] 1048608 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p669 (by decide) (by decide) (by decide)) c910

theorem c912 : goal 29 534908732 6 9 4 3 3 [131104, 6422528, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 534908732 6 8 4 3 3 [131104, 6422528, 1040, 768, 12, 3584, 56] 10487808 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p677 (by decide) (by decide) (by decide)) p678

theorem c913 : goal 29 534908732 6 10 4 3 3 [6422528, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 534908732 6 9 4 3 3 [6422528, 1040, 768, 12, 3584, 56] 131104 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p676 (by decide) (by decide) (by decide)) c912

theorem c914 : goal 29 534908732 6 11 5 4 3 [1040, 768, 12, 3584, 56] :=
  @splitRule 29 534908732 6 10 5 4 3 [1040, 768, 12, 3584, 56] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p675 (by decide) (by decide) (by decide)) c913

theorem c915 : goal 29 534974268 7 12 5 4 3 [1040, 768, 12, 229376, 3584, 56] :=
  @pairRule 29 534974268 6 11 5 4 3 [1040, 768, 12, 229376, 3584, 56] 16 17 (by decide) rfl c914

theorem c916 : goal 29 532877116 6 9 4 3 3 [65568, 4390912, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 532877116 6 8 4 3 3 [65568, 4390912, 1040, 768, 12, 3584, 56] 8521728 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p680 (by decide) (by decide) (by decide)) p681

theorem c917 : goal 29 532877116 6 10 4 3 3 [4390912, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 532877116 6 9 4 3 3 [4390912, 1040, 768, 12, 3584, 56] 65568 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p679 (by decide) (by decide) (by decide)) c916

theorem c918 : goal 29 532877116 6 11 5 4 3 [1040, 768, 12, 3584, 56] :=
  @splitRule 29 532877116 6 10 5 4 3 [1040, 768, 12, 3584, 56] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p675 (by decide) (by decide) (by decide)) c917

theorem c919 : goal 29 532909884 7 11 5 4 3 [1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @pinRule 29 532909884 6 11 5 4 3 [1081344, 1040, 768, 12, 229376, 3584, 56] 15 rfl c918

theorem c920 : goal 29 536052796 6 10 4 3 3 [3145728, 1081344, 1040, 12, 229376, 56] :=
  @splitRule 29 536052796 6 9 4 3 3 [3145728, 1081344, 1040, 12, 229376, 56] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p682 (by decide) (by decide) (by decide)) p683

theorem c921 : goal 29 536053308 7 10 4 3 3 [3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @pinRule 29 536053308 6 10 4 3 3 [3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] 9 rfl c920

theorem c922 : goal 29 531795740 7 9 3 2 3 [2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 531795740 7 8 3 2 3 [2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p684 (by decide) (by decide) (by decide)) p685

theorem c923 : goal 29 536055612 7 8 3 2 3 [25165828, 4259872, 2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 7 3 2 3 [25165828, 4259872, 2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] 131080 (by decide +kernel) p687 (expand (k' := 3) (z' := 2) (w' := 3) p688 (by decide) (by decide) (by decide))

theorem c924 : goal 29 536055612 7 9 4 3 3 [4259872, 2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 8 4 3 3 [4259872, 2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] 25165828 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p686 (by decide) (by decide) (by decide)) c923

theorem c925 : goal 29 536055612 7 10 5 4 3 [2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 9 5 4 3 [2304, 3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] 4259872 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c922 (by decide) (by decide) (by decide)) c924

theorem c926 : goal 29 536055612 7 11 5 4 3 [3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 10 5 4 3 [3145728, 1081344, 1040, 768, 12, 229376, 3584, 56] 2304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c921 (by decide) (by decide) (by decide)) c925

theorem c927 : goal 29 536055612 7 12 5 4 3 [1081344, 1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 11 5 4 3 [1081344, 1040, 768, 12, 229376, 3584, 56] 3145728 (by decide +kernel) c919 c926

theorem c928 : goal 29 536055612 7 13 5 4 3 [1040, 768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 12 5 4 3 [1040, 768, 12, 229376, 3584, 56] 1081344 (by decide +kernel) c915 c927

theorem c929 : goal 29 536055612 7 14 5 4 3 [768, 12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 13 5 4 3 [768, 12, 229376, 3584, 56] 1040 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c911 (by decide) (by decide) (by decide)) c928

theorem c930 : goal 29 536055612 7 15 5 4 3 [12, 229376, 3584, 56] :=
  @splitRule 29 536055612 7 14 5 4 3 [12, 229376, 3584, 56] 768 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c906 (by decide) (by decide) (by decide)) c929

theorem c931 : goal 29 536055740 8 16 5 4 3 [12, 229376, 3584, 448, 56] :=
  @pairRule 29 536055740 7 15 5 4 3 [12, 229376, 3584, 448, 56] 7 8 (by decide) rfl c930

theorem c932 : goal 29 535529836 7 9 3 2 3 [4196352, 65792, 2129920, 2080, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529836 7 8 3 2 3 [4196352, 65792, 2129920, 2080, 524352, 12, 229376, 448, 56] 655360 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p692 (by decide) (by decide) (by decide)) p693

theorem c933 : goal 29 535529836 7 10 3 2 3 [65792, 2129920, 2080, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529836 7 9 3 2 3 [65792, 2129920, 2080, 524352, 12, 229376, 448, 56] 4196352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p691 (by decide) (by decide) (by decide)) c932

theorem c934 : goal 29 535529836 7 11 3 3 3 [2129920, 2080, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529836 7 10 3 3 3 [2129920, 2080, 524352, 12, 229376, 448, 56] 65792 (by decide +kernel) p690 (expand (k' := 3) (z' := 3) (w' := 3) c933 (by decide) (by decide) (by decide))

theorem c935 : goal 29 535529836 7 12 3 3 3 [2080, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529836 7 11 3 3 3 [2080, 524352, 12, 229376, 448, 56] 2129920 (by decide +kernel) p689 c934

theorem c936 : goal 29 535529836 7 13 3 3 3 [524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529836 7 12 3 3 3 [524352, 12, 229376, 448, 56] 2080 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p258 (by decide) (by decide) (by decide)) c935

theorem c937 : goal 29 533430780 7 11 5 4 3 [34816, 144, 524352, 12, 229376, 448, 56] :=
  @pinRule 29 533430780 6 11 5 4 3 [34816, 144, 524352, 12, 229376, 448, 56] 15 rfl c369

theorem c938 : goal 29 535529936 6 10 4 3 3 [2099200, 34816, 144, 524352, 229376, 448] :=
  @splitRule 29 535529936 6 9 4 3 3 [2099200, 34816, 144, 524352, 229376, 448] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p694 (by decide) (by decide) (by decide)) p695

theorem c939 : goal 29 535529944 7 10 4 3 3 [2099200, 34816, 144, 524352, 12, 229376, 448, 56] :=
  @pinRule 29 535529944 6 10 4 3 3 [2099200, 34816, 144, 524352, 12, 229376, 448, 56] 3 rfl c938

theorem c940 : goal 29 531269884 7 9 3 2 3 [36, 2099200, 34816, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 531269884 7 8 3 2 3 [36, 2099200, 34816, 144, 524352, 12, 229376, 448, 56] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p696 (by decide) (by decide) (by decide)) p697

theorem c941 : goal 29 535529980 7 9 4 3 3 [4260096, 36, 2099200, 34816, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529980 7 8 4 3 3 [4260096, 36, 2099200, 34816, 144, 524352, 12, 229376, 448, 56] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p698 (by decide) (by decide) (by decide)) p699

theorem c942 : goal 29 535529980 7 10 5 4 3 [36, 2099200, 34816, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529980 7 9 5 4 3 [36, 2099200, 34816, 144, 524352, 12, 229376, 448, 56] 4260096 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c940 (by decide) (by decide) (by decide)) c941

theorem c943 : goal 29 535529980 7 11 5 4 3 [2099200, 34816, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529980 7 10 5 4 3 [2099200, 34816, 144, 524352, 12, 229376, 448, 56] 36 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c939 (by decide) (by decide) (by decide)) c942

theorem c944 : goal 29 535529980 7 12 5 4 3 [34816, 144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529980 7 11 5 4 3 [34816, 144, 524352, 12, 229376, 448, 56] 2099200 (by decide +kernel) c937 c943

theorem c945 : goal 29 535529980 7 13 5 4 3 [144, 524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529980 7 12 5 4 3 [144, 524352, 12, 229376, 448, 56] 34816 (by decide +kernel) c366 c944

theorem c946 : goal 29 535529980 7 14 5 4 3 [524352, 12, 229376, 448, 56] :=
  @splitRule 29 535529980 7 13 5 4 3 [524352, 12, 229376, 448, 56] 144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c936 (by decide) (by decide) (by decide)) c945

theorem c947 : goal 29 535531004 8 15 5 4 3 [524352, 12, 229376, 3584, 448, 56] :=
  @pairRule 29 535531004 7 14 5 4 3 [524352, 12, 229376, 3584, 448, 56] 10 11 (by decide) rfl c946

theorem c948 : goal 29 534253552 6 9 4 3 3 [272, 4194352, 1152, 1049088, 524352, 3584, 448] :=
  @splitRule 29 534253552 6 8 4 3 3 [272, 4194352, 1152, 1049088, 524352, 3584, 448] 8390688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p703 (by decide) (by decide) (by decide)) p704

theorem c949 : goal 29 534253552 6 10 4 3 3 [4194352, 1152, 1049088, 524352, 3584, 448] :=
  @splitRule 29 534253552 6 9 4 3 3 [4194352, 1152, 1049088, 524352, 3584, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p702 (by decide) (by decide) (by decide)) c948

theorem c950 : goal 29 534253552 6 11 5 4 3 [1152, 1049088, 524352, 3584, 448] :=
  @splitRule 29 534253552 6 10 5 4 3 [1152, 1049088, 524352, 3584, 448] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p701 (by decide) (by decide) (by decide)) c949

theorem c951 : goal 29 534253552 6 12 5 4 3 [1049088, 524352, 3584, 448] :=
  @splitRule 29 534253552 6 11 5 4 3 [1049088, 524352, 3584, 448] 1152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p700 (by decide) (by decide) (by decide)) c950

theorem c952 : goal 29 534253560 7 12 5 4 3 [1049088, 524352, 12, 3584, 448, 56] :=
  @pinRule 29 534253560 6 12 5 4 3 [1049088, 524352, 12, 3584, 448, 56] 3 rfl c951

theorem c953 : goal 29 534384492 7 9 3 2 3 [4194336, 1280, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384492 7 8 3 2 3 [4194336, 1280, 131076, 1049088, 524352, 12, 3584, 448, 56] 526336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p707 (by decide) (by decide) (by decide)) p708

theorem c954 : goal 29 534384492 7 10 3 2 3 [1280, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384492 7 9 3 2 3 [1280, 131076, 1049088, 524352, 12, 3584, 448, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p706 (by decide) (by decide) (by decide)) c953

theorem c955 : goal 29 534384492 7 11 3 3 3 [131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384492 7 10 3 3 3 [131076, 1049088, 524352, 12, 3584, 448, 56] 1280 (by decide +kernel) p705 (expand (k' := 3) (z' := 3) (w' := 3) c954 (by decide) (by decide) (by decide))

theorem c956 : goal 29 534252536 6 9 3 2 3 [12583168, 144, 1049088, 524352, 3584, 448, 56] :=
  @splitRule 29 534252536 6 8 3 2 3 [12583168, 144, 1049088, 524352, 3584, 448, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p710 (by decide) (by decide) (by decide)) p711

theorem c957 : goal 29 534252536 6 10 4 3 3 [144, 1049088, 524352, 3584, 448, 56] :=
  @splitRule 29 534252536 6 9 4 3 3 [144, 1049088, 524352, 3584, 448, 56] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p709 (by decide) (by decide) (by decide)) c956

theorem c958 : goal 29 534252540 7 10 4 3 3 [144, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @pinRule 29 534252540 6 10 4 3 3 [144, 131076, 1049088, 524352, 12, 3584, 448, 56] 2 rfl c957

theorem c959 : goal 29 533335292 6 9 3 2 3 [132096, 144, 131076, 524352, 12, 448, 56] :=
  @splitRule 29 533335292 6 8 3 2 3 [132096, 144, 131076, 524352, 12, 448, 56] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p712 (by decide) (by decide) (by decide)) p713

theorem c960 : goal 29 533335804 7 9 3 2 3 [132096, 144, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @pinRule 29 533335804 6 9 3 2 3 [132096, 144, 131076, 1049088, 524352, 12, 3584, 448, 56] 9 rfl c959

theorem c961 : goal 29 534384636 7 9 3 2 3 [1048832, 132096, 144, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384636 7 8 3 2 3 [1048832, 132096, 144, 131076, 1049088, 524352, 12, 3584, 448, 56] 524320 (by decide +kernel) p714 p715

theorem c962 : goal 29 534384636 7 10 3 2 3 [132096, 144, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384636 7 9 3 2 3 [132096, 144, 131076, 1049088, 524352, 12, 3584, 448, 56] 1048832 (by decide +kernel) c960 c961

theorem c963 : goal 29 534384636 7 11 4 3 3 [144, 131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384636 7 10 4 3 3 [144, 131076, 1049088, 524352, 12, 3584, 448, 56] 132096 (by decide +kernel) c958 (expand (k' := 4) (z' := 3) (w' := 3) c962 (by decide) (by decide) (by decide))

theorem c964 : goal 29 534384636 7 12 4 3 3 [131076, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384636 7 11 4 3 3 [131076, 1049088, 524352, 12, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c955 (by decide) (by decide) (by decide)) c963

theorem c965 : goal 29 534384636 7 13 5 4 3 [1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534384636 7 12 5 4 3 [1049088, 524352, 12, 3584, 448, 56] 131076 (by decide +kernel) c952 (expand (k' := 5) (z' := 4) (w' := 3) c964 (by decide) (by decide) (by decide))

theorem c966 : goal 29 534450172 8 14 5 4 3 [1049088, 524352, 12, 229376, 3584, 448, 56] :=
  @pairRule 29 534450172 7 13 5 4 3 [1049088, 524352, 12, 229376, 3584, 448, 56] 16 17 (by decide) rfl c965

theorem c967 : goal 29 536055680 6 9 4 3 3 [2176, 4194688, 66560, 2129920, 1049088, 229376, 3584] :=
  @splitRule 29 536055680 6 8 4 3 3 [2176, 4194688, 66560, 2129920, 1049088, 229376, 3584] 8519936 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p719 (by decide) (by decide) (by decide)) p720

theorem c968 : goal 29 536055680 6 10 4 3 3 [4194688, 66560, 2129920, 1049088, 229376, 3584] :=
  @splitRule 29 536055680 6 9 4 3 3 [4194688, 66560, 2129920, 1049088, 229376, 3584] 2176 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p718 (by decide) (by decide) (by decide)) c967

theorem c969 : goal 29 536055680 6 11 5 4 3 [66560, 2129920, 1049088, 229376, 3584] :=
  @splitRule 29 536055680 6 10 5 4 3 [66560, 2129920, 1049088, 229376, 3584] 4194688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p717 (by decide) (by decide) (by decide)) c968

theorem c970 : goal 29 536055680 6 12 5 4 3 [2129920, 1049088, 229376, 3584] :=
  @splitRule 29 536055680 6 11 5 4 3 [2129920, 1049088, 229376, 3584] 66560 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p716 (by decide) (by decide) (by decide)) c969

theorem c971 : goal 29 536055744 7 12 5 4 3 [2129920, 1049088, 524352, 229376, 3584, 448] :=
  @pinRule 29 536055744 6 12 5 4 3 [2129920, 1049088, 524352, 229376, 3584, 448] 6 rfl c970

theorem c972 : goal 29 536578884 7 9 3 2 3 [4194560, 67584, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536578884 7 8 3 2 3 [4194560, 67584, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 1179648 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p723 (by decide) (by decide) (by decide)) p724

theorem c973 : goal 29 536578884 7 10 3 2 3 [67584, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536578884 7 9 3 2 3 [67584, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p722 (by decide) (by decide) (by decide)) c972

theorem c974 : goal 29 536578884 7 11 3 3 3 [524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536578884 7 10 3 3 3 [524292, 2129920, 1049088, 524352, 229376, 3584, 448] 67584 (by decide +kernel) p721 (expand (k' := 3) (z' := 3) (w' := 3) c973 (by decide) (by decide) (by decide))

theorem c975 : goal 29 535990208 6 9 3 2 3 [12584960, 1152, 2129920, 1049088, 229376, 3584, 448] :=
  @splitRule 29 535990208 6 8 3 2 3 [12584960, 1152, 2129920, 1049088, 229376, 3584, 448] 4194368 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p726 (by decide) (by decide) (by decide)) p727

theorem c976 : goal 29 535990208 6 10 4 3 3 [1152, 2129920, 1049088, 229376, 3584, 448] :=
  @splitRule 29 535990208 6 9 4 3 3 [1152, 2129920, 1049088, 229376, 3584, 448] 12584960 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p725 (by decide) (by decide) (by decide)) c975

theorem c977 : goal 29 536514496 7 10 4 3 3 [1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @pinRule 29 536514496 6 10 4 3 3 [1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 19 rfl c976

theorem c978 : goal 29 534448068 6 9 3 2 3 [65540, 1152, 524292, 1049088, 524352, 3584, 448] :=
  @splitRule 29 534448068 6 8 3 2 3 [65540, 1152, 524292, 1049088, 524352, 3584, 448] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p728 (by decide) (by decide) (by decide)) p729

theorem c979 : goal 29 534480836 7 9 3 2 3 [65540, 1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @pinRule 29 534480836 6 9 3 2 3 [65540, 1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 15 rfl c978

theorem c980 : goal 29 536580036 7 9 3 2 3 [2099200, 65540, 1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580036 7 8 3 2 3 [2099200, 65540, 1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 1048832 (by decide +kernel) p730 p731

theorem c981 : goal 29 536580036 7 10 3 2 3 [65540, 1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580036 7 9 3 2 3 [65540, 1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 2099200 (by decide +kernel) c979 c980

theorem c982 : goal 29 536580036 7 11 4 3 3 [1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580036 7 10 4 3 3 [1152, 524292, 2129920, 1049088, 524352, 229376, 3584, 448] 65540 (by decide +kernel) c977 (expand (k' := 4) (z' := 3) (w' := 3) c981 (by decide) (by decide) (by decide))

theorem c983 : goal 29 536580036 7 12 4 3 3 [524292, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580036 7 11 4 3 3 [524292, 2129920, 1049088, 524352, 229376, 3584, 448] 1152 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c974 (by decide) (by decide) (by decide)) c982

theorem c984 : goal 29 536580036 7 13 5 4 3 [2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580036 7 12 5 4 3 [2129920, 1049088, 524352, 229376, 3584, 448] 524292 (by decide +kernel) c971 (expand (k' := 5) (z' := 4) (w' := 3) c983 (by decide) (by decide) (by decide))

theorem c985 : goal 29 536580044 8 13 5 4 3 [2129920, 1049088, 524352, 12, 229376, 3584, 448, 56] :=
  @pinRule 29 536580044 7 13 5 4 3 [2129920, 1049088, 524352, 12, 229376, 3584, 448, 56] 3 rfl c984

theorem c986 : goal 29 536578884 6 9 6 4 3 [4259844, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536578884 6 8 6 4 3 [4259844, 2129920, 1049088, 524352, 229376, 3584, 448] 655616 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p733 (by decide) (by decide) (by decide)) p734

theorem c987 : goal 29 536578884 6 10 7 5 3 [2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536578884 6 9 7 5 3 [2129920, 1049088, 524352, 229376, 3584, 448] 4259844 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p732 (by decide) (by decide) (by decide)) c986

theorem c988 : goal 29 536055456 5 9 6 4 3 [1184, 2129920, 1049088, 229376, 3584] :=
  @splitRule 29 536055456 5 8 6 4 3 [1184, 2129920, 1049088, 229376, 3584] 4261888 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p735 (by decide) (by decide) (by decide)) p736

theorem c989 : goal 29 536055520 6 9 6 4 3 [1184, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @pinRule 29 536055520 5 9 6 4 3 [1184, 2129920, 1049088, 524352, 229376, 3584, 448] 6 rfl c988

theorem c990 : goal 29 536580068 6 8 5 2 3 [2099232, 524548, 1184, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580068 6 7 5 2 3 [2099232, 524548, 1184, 2129920, 1049088, 524352, 229376, 3584, 448] 66564 (by decide +kernel) p738 p739

theorem c991 : goal 29 536580068 6 9 6 3 3 [524548, 1184, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580068 6 8 6 3 3 [524548, 1184, 2129920, 1049088, 524352, 229376, 3584, 448] 2099232 (by decide +kernel) p737 c990

theorem c992 : goal 29 536580068 6 10 7 4 3 [1184, 2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580068 6 9 7 4 3 [1184, 2129920, 1049088, 524352, 229376, 3584, 448] 524548 (by decide +kernel) c989 c991

theorem c993 : goal 29 536580068 6 11 8 5 3 [2129920, 1049088, 524352, 229376, 3584, 448] :=
  @splitRule 29 536580068 6 10 8 5 3 [2129920, 1049088, 524352, 229376, 3584, 448] 1184 (by decide +kernel) c987 c992

theorem c994 : goal 29 536580076 7 12 8 5 3 [2129920, 1049088, 524352, 12, 229376, 3584, 448] :=
  @pairRule 29 536580076 6 11 8 5 3 [2129920, 1049088, 524352, 12, 229376, 3584, 448] 3 2 (by decide) rfl c993

theorem c995 : goal 29 536580092 8 13 8 5 3 [48, 2129920, 1049088, 524352, 12, 229376, 3584, 448, 56] :=
  @pairRule 29 536580092 7 12 8 5 3 [48, 2129920, 1049088, 524352, 12, 229376, 3584, 448, 56] 4 5 (by decide) rfl c994

theorem c996 : goal 29 536580092 8 14 8 5 3 [2129920, 1049088, 524352, 12, 229376, 3584, 448, 56] :=
  @splitRule 29 536580092 8 13 8 5 3 [2129920, 1049088, 524352, 12, 229376, 3584, 448, 56] 48 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c985 (by decide) (by decide) (by decide)) c995

theorem c997 : goal 29 536580092 8 15 8 5 3 [1049088, 524352, 12, 229376, 3584, 448, 56] :=
  @splitRule 29 536580092 8 14 8 5 3 [1049088, 524352, 12, 229376, 3584, 448, 56] 2129920 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c966 (by decide) (by decide) (by decide)) c996

theorem c998 : goal 29 536580092 8 16 8 5 3 [524352, 12, 229376, 3584, 448, 56] :=
  @splitRule 29 536580092 8 15 8 5 3 [524352, 12, 229376, 3584, 448, 56] 1049088 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c947 (by decide) (by decide) (by decide)) c997

theorem c999 : goal 29 536580092 8 17 8 5 3 [12, 229376, 3584, 448, 56] :=
  @splitRule 29 536580092 8 16 8 5 3 [12, 229376, 3584, 448, 56] 524352 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c931 (by decide) (by decide) (by decide)) c998

theorem c1000 : goal 29 536580092 8 18 8 5 3 [229376, 3584, 448, 56] :=
  @splitRule 29 536580092 8 17 8 5 3 [229376, 3584, 448, 56] 12 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c901 (by decide) (by decide) (by decide)) c999

theorem c1001 : goal 29 536580094 9 19 8 5 3 [229376, 3584, 448, 56, 7] :=
  @pairRule 29 536580094 8 18 8 5 3 [229376, 3584, 448, 56, 7] 1 2 (by decide) rfl c1000

theorem c1002 : goal 29 536315911 6 10 3 2 3 [65540, 1081344, 2050, 262145, 229376, 7] :=
  @splitRule 29 536315911 6 9 3 2 3 [65540, 1081344, 2050, 262145, 229376, 7] 6422528 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p742 (by decide) (by decide) (by decide)) p743

theorem c1003 : goal 29 536315911 6 11 3 3 3 [1081344, 2050, 262145, 229376, 7] :=
  @splitRule 29 536315911 6 10 3 3 3 [1081344, 2050, 262145, 229376, 7] 65540 (by decide +kernel) p741 (expand (k' := 3) (z' := 3) (w' := 3) c1002 (by decide) (by decide) (by decide))

theorem c1004 : goal 29 536315911 6 12 3 3 3 [2050, 262145, 229376, 7] :=
  @splitRule 29 536315911 6 11 3 3 3 [2050, 262145, 229376, 7] 1081344 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p740 (by decide) (by decide) (by decide)) c1003

theorem c1005 : goal 29 536315911 6 13 3 3 3 [262145, 229376, 7] :=
  @splitRule 29 536315911 6 12 3 3 3 [262145, 229376, 7] 2050 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p317 (by decide) (by decide) (by decide)) c1004

theorem c1006 : goal 29 536316935 7 14 3 3 3 [262145, 229376, 3584, 7] :=
  @pairRule 29 536316935 6 13 3 3 3 [262145, 229376, 3584, 7] 10 11 (by decide) rfl c1005

theorem c1007 : goal 29 536316677 7 9 3 2 3 [4456448, 65792, 2129920, 1048580, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536316677 7 8 3 2 3 [4456448, 65792, 2129920, 1048580, 768, 262145, 229376, 3584, 7] 133120 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p748 (by decide) (by decide) (by decide)) p749

theorem c1008 : goal 29 536316677 7 10 3 2 3 [65792, 2129920, 1048580, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536316677 7 9 3 2 3 [65792, 2129920, 1048580, 768, 262145, 229376, 3584, 7] 4456448 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p747 (by decide) (by decide) (by decide)) c1007

theorem c1009 : goal 29 536316677 7 11 3 3 3 [2129920, 1048580, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536316677 7 10 3 3 3 [2129920, 1048580, 768, 262145, 229376, 3584, 7] 65792 (by decide +kernel) p746 (expand (k' := 3) (z' := 3) (w' := 3) c1008 (by decide) (by decide) (by decide))

theorem c1010 : goal 29 536316677 7 12 3 3 3 [1048580, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536316677 7 11 3 3 3 [1048580, 768, 262145, 229376, 3584, 7] 2129920 (by decide +kernel) p745 c1009

theorem c1011 : goal 29 536316677 7 13 3 3 3 [768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536316677 7 12 3 3 3 [768, 262145, 229376, 3584, 7] 1048580 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p744 (by decide) (by decide) (by decide)) c1010

theorem c1012 : goal 29 535170823 6 9 4 3 3 [131076, 6422528, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 535170823 6 8 4 3 3 [131076, 6422528, 1026, 768, 262145, 3584, 7] 10487808 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p752 (by decide) (by decide) (by decide)) p753

theorem c1013 : goal 29 535170823 6 10 4 3 3 [6422528, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 535170823 6 9 4 3 3 [6422528, 1026, 768, 262145, 3584, 7] 131076 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p751 (by decide) (by decide) (by decide)) c1012

theorem c1014 : goal 29 535170823 6 11 5 4 3 [1026, 768, 262145, 3584, 7] :=
  @splitRule 29 535170823 6 10 5 4 3 [1026, 768, 262145, 3584, 7] 6422528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p750 (by decide) (by decide) (by decide)) c1013

theorem c1015 : goal 29 535236359 7 12 5 4 3 [1026, 768, 262145, 229376, 3584, 7] :=
  @pairRule 29 535236359 6 11 5 4 3 [1026, 768, 262145, 229376, 3584, 7] 16 17 (by decide) rfl c1014

theorem c1016 : goal 29 533139207 6 9 4 3 3 [65540, 4390912, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 533139207 6 8 4 3 3 [65540, 4390912, 1026, 768, 262145, 3584, 7] 8521728 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p755 (by decide) (by decide) (by decide)) p756

theorem c1017 : goal 29 533139207 6 10 4 3 3 [4390912, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 533139207 6 9 4 3 3 [4390912, 1026, 768, 262145, 3584, 7] 65540 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p754 (by decide) (by decide) (by decide)) c1016

theorem c1018 : goal 29 533139207 6 11 5 4 3 [1026, 768, 262145, 3584, 7] :=
  @splitRule 29 533139207 6 10 5 4 3 [1026, 768, 262145, 3584, 7] 4390912 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p750 (by decide) (by decide) (by decide)) c1017

theorem c1019 : goal 29 533171975 7 11 5 4 3 [1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @pinRule 29 533171975 6 11 5 4 3 [1081344, 1026, 768, 262145, 229376, 3584, 7] 15 rfl c1018

theorem c1020 : goal 29 536314887 6 10 4 3 3 [3145728, 1081344, 1026, 262145, 229376, 7] :=
  @splitRule 29 536314887 6 9 4 3 3 [3145728, 1081344, 1026, 262145, 229376, 7] 12582916 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p757 (by decide) (by decide) (by decide)) p758

theorem c1021 : goal 29 536315399 7 10 4 3 3 [3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @pinRule 29 536315399 6 10 4 3 3 [3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] 9 rfl c1020

theorem c1022 : goal 29 532057859 7 9 3 2 3 [2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 532057859 7 8 3 2 3 [2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p759 (by decide) (by decide) (by decide)) p760

theorem c1023 : goal 29 536317703 7 8 3 2 3 [25427968, 4259844, 2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 7 3 2 3 [25427968, 4259844, 2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] 131073 (by decide +kernel) p762 (expand (k' := 3) (z' := 2) (w' := 3) p763 (by decide) (by decide) (by decide))

theorem c1024 : goal 29 536317703 7 9 4 3 3 [4259844, 2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 8 4 3 3 [4259844, 2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] 25427968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p761 (by decide) (by decide) (by decide)) c1023

theorem c1025 : goal 29 536317703 7 10 5 4 3 [2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 9 5 4 3 [2304, 3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] 4259844 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1022 (by decide) (by decide) (by decide)) c1024

theorem c1026 : goal 29 536317703 7 11 5 4 3 [3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 10 5 4 3 [3145728, 1081344, 1026, 768, 262145, 229376, 3584, 7] 2304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1021 (by decide) (by decide) (by decide)) c1025

theorem c1027 : goal 29 536317703 7 12 5 4 3 [1081344, 1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 11 5 4 3 [1081344, 1026, 768, 262145, 229376, 3584, 7] 3145728 (by decide +kernel) c1019 c1026

theorem c1028 : goal 29 536317703 7 13 5 4 3 [1026, 768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 12 5 4 3 [1026, 768, 262145, 229376, 3584, 7] 1081344 (by decide +kernel) c1015 c1027

theorem c1029 : goal 29 536317703 7 14 5 4 3 [768, 262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 13 5 4 3 [768, 262145, 229376, 3584, 7] 1026 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1011 (by decide) (by decide) (by decide)) c1028

theorem c1030 : goal 29 536317703 7 15 5 4 3 [262145, 229376, 3584, 7] :=
  @splitRule 29 536317703 7 14 5 4 3 [262145, 229376, 3584, 7] 768 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1006 (by decide) (by decide) (by decide)) c1029

theorem c1031 : goal 29 536317831 8 16 5 4 3 [262145, 229376, 3584, 448, 7] :=
  @pairRule 29 536317831 7 15 5 4 3 [262145, 229376, 3584, 448, 7] 7 8 (by decide) rfl c1030

theorem c1032 : goal 29 535267685 7 9 3 2 3 [4196352, 65792, 2129920, 2052, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267685 7 8 3 2 3 [4196352, 65792, 2129920, 2052, 96, 262145, 229376, 448, 7] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p767 (by decide) (by decide) (by decide)) p768

theorem c1033 : goal 29 535267685 7 10 3 2 3 [65792, 2129920, 2052, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267685 7 9 3 2 3 [65792, 2129920, 2052, 96, 262145, 229376, 448, 7] 4196352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p766 (by decide) (by decide) (by decide)) c1032

theorem c1034 : goal 29 535267685 7 11 3 3 3 [2129920, 2052, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267685 7 10 3 3 3 [2129920, 2052, 96, 262145, 229376, 448, 7] 65792 (by decide +kernel) p765 (expand (k' := 3) (z' := 3) (w' := 3) c1033 (by decide) (by decide) (by decide))

theorem c1035 : goal 29 535267685 7 12 3 3 3 [2052, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267685 7 11 3 3 3 [2052, 96, 262145, 229376, 448, 7] 2129920 (by decide +kernel) p764 c1034

theorem c1036 : goal 29 535267685 7 13 3 3 3 [96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267685 7 12 3 3 3 [96, 262145, 229376, 448, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p342 (by decide) (by decide) (by decide)) c1035

theorem c1037 : goal 29 533168615 7 11 5 4 3 [34816, 130, 96, 262145, 229376, 448, 7] :=
  @pinRule 29 533168615 6 11 5 4 3 [34816, 130, 96, 262145, 229376, 448, 7] 15 rfl c476

theorem c1038 : goal 29 535005666 6 10 4 3 3 [2099200, 34816, 130, 96, 229376, 448] :=
  @splitRule 29 535005666 6 9 4 3 3 [2099200, 34816, 130, 96, 229376, 448] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p769 (by decide) (by decide) (by decide)) p770

theorem c1039 : goal 29 535005667 7 10 4 3 3 [2099200, 34816, 130, 96, 262145, 229376, 448, 7] :=
  @pinRule 29 535005667 6 10 4 3 3 [2099200, 34816, 130, 96, 262145, 229376, 448, 7] 0 rfl c1038

theorem c1040 : goal 29 531007719 7 9 3 2 3 [262148, 2099200, 34816, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 531007719 7 8 3 2 3 [262148, 2099200, 34816, 130, 96, 262145, 229376, 448, 7] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p771 (by decide) (by decide) (by decide)) p772

theorem c1041 : goal 29 535267815 7 9 4 3 3 [4260096, 262148, 2099200, 34816, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267815 7 8 4 3 3 [4260096, 262148, 2099200, 34816, 130, 96, 262145, 229376, 448, 7] 25165856 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p773 (by decide) (by decide) (by decide)) p774

theorem c1042 : goal 29 535267815 7 10 5 4 3 [262148, 2099200, 34816, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267815 7 9 5 4 3 [262148, 2099200, 34816, 130, 96, 262145, 229376, 448, 7] 4260096 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1040 (by decide) (by decide) (by decide)) c1041

theorem c1043 : goal 29 535267815 7 11 5 4 3 [2099200, 34816, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267815 7 10 5 4 3 [2099200, 34816, 130, 96, 262145, 229376, 448, 7] 262148 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1039 (by decide) (by decide) (by decide)) c1042

theorem c1044 : goal 29 535267815 7 12 5 4 3 [34816, 130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267815 7 11 5 4 3 [34816, 130, 96, 262145, 229376, 448, 7] 2099200 (by decide +kernel) c1037 c1043

theorem c1045 : goal 29 535267815 7 13 5 4 3 [130, 96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267815 7 12 5 4 3 [130, 96, 262145, 229376, 448, 7] 34816 (by decide +kernel) c473 c1044

theorem c1046 : goal 29 535267815 7 14 5 4 3 [96, 262145, 229376, 448, 7] :=
  @splitRule 29 535267815 7 13 5 4 3 [96, 262145, 229376, 448, 7] 130 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1036 (by decide) (by decide) (by decide)) c1045

theorem c1047 : goal 29 535268839 8 15 5 4 3 [96, 262145, 229376, 3584, 448, 7] :=
  @pairRule 29 535268839 7 14 5 4 3 [96, 262145, 229376, 3584, 448, 7] 10 11 (by decide) rfl c1046

theorem c1048 : goal 29 533729254 6 9 4 3 3 [258, 4194310, 1152, 1049088, 96, 3584, 448] :=
  @splitRule 29 533729254 6 8 4 3 3 [258, 4194310, 1152, 1049088, 96, 3584, 448] 8390660 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p778 (by decide) (by decide) (by decide)) p779

theorem c1049 : goal 29 533729254 6 10 4 3 3 [4194310, 1152, 1049088, 96, 3584, 448] :=
  @splitRule 29 533729254 6 9 4 3 3 [4194310, 1152, 1049088, 96, 3584, 448] 258 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p777 (by decide) (by decide) (by decide)) c1048

theorem c1050 : goal 29 533729254 6 11 5 4 3 [1152, 1049088, 96, 3584, 448] :=
  @splitRule 29 533729254 6 10 5 4 3 [1152, 1049088, 96, 3584, 448] 4194310 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p776 (by decide) (by decide) (by decide)) c1049

theorem c1051 : goal 29 533729254 6 12 5 4 3 [1049088, 96, 3584, 448] :=
  @splitRule 29 533729254 6 11 5 4 3 [1049088, 96, 3584, 448] 1152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p775 (by decide) (by decide) (by decide)) c1050

theorem c1052 : goal 29 533729255 7 12 5 4 3 [1049088, 96, 262145, 3584, 448, 7] :=
  @pinRule 29 533729255 6 12 5 4 3 [1049088, 96, 262145, 3584, 448, 7] 0 rfl c1051

theorem c1053 : goal 29 534122341 7 9 3 2 3 [4194308, 1280, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122341 7 8 3 2 3 [4194308, 1280, 393216, 1049088, 96, 262145, 3584, 448, 7] 2080 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p782 (by decide) (by decide) (by decide)) p783

theorem c1054 : goal 29 534122341 7 10 3 2 3 [1280, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122341 7 9 3 2 3 [1280, 393216, 1049088, 96, 262145, 3584, 448, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p781 (by decide) (by decide) (by decide)) c1053

theorem c1055 : goal 29 534122341 7 11 3 3 3 [393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122341 7 10 3 3 3 [393216, 1049088, 96, 262145, 3584, 448, 7] 1280 (by decide +kernel) p780 (expand (k' := 3) (z' := 3) (w' := 3) c1054 (by decide) (by decide) (by decide))

theorem c1056 : goal 29 533728231 6 9 3 2 3 [12583168, 130, 1049088, 96, 3584, 448, 7] :=
  @splitRule 29 533728231 6 8 3 2 3 [12583168, 130, 1049088, 96, 3584, 448, 7] 4194305 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p785 (by decide) (by decide) (by decide)) p786

theorem c1057 : goal 29 533728231 6 10 4 3 3 [130, 1049088, 96, 3584, 448, 7] :=
  @splitRule 29 533728231 6 9 4 3 3 [130, 1049088, 96, 3584, 448, 7] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p784 (by decide) (by decide) (by decide)) c1056

theorem c1058 : goal 29 533990375 7 10 4 3 3 [130, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @pinRule 29 533990375 6 10 4 3 3 [130, 393216, 1049088, 96, 262145, 3584, 448, 7] 18 rfl c1057

theorem c1059 : goal 29 533073127 6 9 3 2 3 [132096, 130, 393216, 96, 262145, 448, 7] :=
  @splitRule 29 533073127 6 8 3 2 3 [132096, 130, 393216, 96, 262145, 448, 7] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p787 (by decide) (by decide) (by decide)) p788

theorem c1060 : goal 29 533073639 7 9 3 2 3 [132096, 130, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @pinRule 29 533073639 6 9 3 2 3 [132096, 130, 393216, 1049088, 96, 262145, 3584, 448, 7] 9 rfl c1059

theorem c1061 : goal 29 534122471 7 9 3 2 3 [1048832, 132096, 130, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122471 7 8 3 2 3 [1048832, 132096, 130, 393216, 1049088, 96, 262145, 3584, 448, 7] 36 (by decide +kernel) p789 p790

theorem c1062 : goal 29 534122471 7 10 3 2 3 [132096, 130, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122471 7 9 3 2 3 [132096, 130, 393216, 1049088, 96, 262145, 3584, 448, 7] 1048832 (by decide +kernel) c1060 c1061

theorem c1063 : goal 29 534122471 7 11 4 3 3 [130, 393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122471 7 10 4 3 3 [130, 393216, 1049088, 96, 262145, 3584, 448, 7] 132096 (by decide +kernel) c1058 (expand (k' := 4) (z' := 3) (w' := 3) c1062 (by decide) (by decide) (by decide))

theorem c1064 : goal 29 534122471 7 12 4 3 3 [393216, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122471 7 11 4 3 3 [393216, 1049088, 96, 262145, 3584, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1055 (by decide) (by decide) (by decide)) c1063

theorem c1065 : goal 29 534122471 7 13 5 4 3 [1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534122471 7 12 5 4 3 [1049088, 96, 262145, 3584, 448, 7] 393216 (by decide +kernel) c1052 (expand (k' := 5) (z' := 4) (w' := 3) c1064 (by decide) (by decide) (by decide))

theorem c1066 : goal 29 534188007 8 14 5 4 3 [1049088, 96, 262145, 229376, 3584, 448, 7] :=
  @pairRule 29 534188007 7 13 5 4 3 [1049088, 96, 262145, 229376, 3584, 448, 7] 16 17 (by decide) rfl c1065

theorem c1067 : goal 29 536055744 7 12 5 4 3 [2129920, 1049088, 96, 229376, 3584, 448] :=
  @pinRule 29 536055744 6 12 5 4 3 [2129920, 1049088, 96, 229376, 3584, 448] 6 rfl c970

theorem c1068 : goal 29 536316768 7 9 3 2 3 [4194560, 67584, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536316768 7 8 3 2 3 [4194560, 67584, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 1179648 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p793 (by decide) (by decide) (by decide)) p794

theorem c1069 : goal 29 536316768 7 10 3 2 3 [67584, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536316768 7 9 3 2 3 [67584, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p792 (by decide) (by decide) (by decide)) c1068

theorem c1070 : goal 29 536316768 7 11 3 3 3 [262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536316768 7 10 3 3 3 [262176, 2129920, 1049088, 96, 229376, 3584, 448] 67584 (by decide +kernel) p791 (expand (k' := 3) (z' := 3) (w' := 3) c1069 (by decide) (by decide) (by decide))

theorem c1071 : goal 29 535990240 7 10 4 3 3 [1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @pinRule 29 535990240 6 10 4 3 3 [1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 5 rfl c976

theorem c1072 : goal 29 534185952 6 9 3 2 3 [327680, 1152, 262176, 1049088, 96, 3584, 448] :=
  @splitRule 29 534185952 6 8 3 2 3 [327680, 1152, 262176, 1049088, 96, 3584, 448] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p795 (by decide) (by decide) (by decide)) p796

theorem c1073 : goal 29 534218720 7 9 3 2 3 [327680, 1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @pinRule 29 534218720 6 9 3 2 3 [327680, 1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 15 rfl c1072

theorem c1074 : goal 29 536317920 7 9 3 2 3 [2099200, 327680, 1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317920 7 8 3 2 3 [2099200, 327680, 1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 1048832 (by decide +kernel) p797 p798

theorem c1075 : goal 29 536317920 7 10 3 2 3 [327680, 1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317920 7 9 3 2 3 [327680, 1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 2099200 (by decide +kernel) c1073 c1074

theorem c1076 : goal 29 536317920 7 11 4 3 3 [1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317920 7 10 4 3 3 [1152, 262176, 2129920, 1049088, 96, 229376, 3584, 448] 327680 (by decide +kernel) c1071 (expand (k' := 4) (z' := 3) (w' := 3) c1075 (by decide) (by decide) (by decide))

theorem c1077 : goal 29 536317920 7 12 4 3 3 [262176, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317920 7 11 4 3 3 [262176, 2129920, 1049088, 96, 229376, 3584, 448] 1152 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1070 (by decide) (by decide) (by decide)) c1076

theorem c1078 : goal 29 536317920 7 13 5 4 3 [2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317920 7 12 5 4 3 [2129920, 1049088, 96, 229376, 3584, 448] 262176 (by decide +kernel) c1067 (expand (k' := 5) (z' := 4) (w' := 3) c1077 (by decide) (by decide) (by decide))

theorem c1079 : goal 29 536317921 8 13 5 4 3 [2129920, 1049088, 96, 262145, 229376, 3584, 448, 7] :=
  @pinRule 29 536317921 7 13 5 4 3 [2129920, 1049088, 96, 262145, 229376, 3584, 448, 7] 0 rfl c1078

theorem c1080 : goal 29 536316768 6 9 6 4 3 [4521984, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536316768 6 8 6 4 3 [4521984, 2129920, 1049088, 96, 229376, 3584, 448] 131360 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p800 (by decide) (by decide) (by decide)) p801

theorem c1081 : goal 29 536316768 6 10 7 5 3 [2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536316768 6 9 7 5 3 [2129920, 1049088, 96, 229376, 3584, 448] 4521984 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p799 (by decide) (by decide) (by decide)) c1080

theorem c1082 : goal 29 536055428 5 9 6 4 3 [1156, 2129920, 1049088, 229376, 3584] :=
  @splitRule 29 536055428 5 8 6 4 3 [1156, 2129920, 1049088, 229376, 3584] 4261888 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p802 (by decide) (by decide) (by decide)) p803

theorem c1083 : goal 29 536055492 6 9 6 4 3 [1156, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @pinRule 29 536055492 5 9 6 4 3 [1156, 2129920, 1049088, 96, 229376, 3584, 448] 6 rfl c1082

theorem c1084 : goal 29 536317924 6 8 5 2 3 [2099204, 262432, 1156, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317924 6 7 5 2 3 [2099204, 262432, 1156, 2129920, 1049088, 96, 229376, 3584, 448] 328704 (by decide +kernel) p805 p806

theorem c1085 : goal 29 536317924 6 9 6 3 3 [262432, 1156, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317924 6 8 6 3 3 [262432, 1156, 2129920, 1049088, 96, 229376, 3584, 448] 2099204 (by decide +kernel) p804 c1084

theorem c1086 : goal 29 536317924 6 10 7 4 3 [1156, 2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317924 6 9 7 4 3 [1156, 2129920, 1049088, 96, 229376, 3584, 448] 262432 (by decide +kernel) c1083 c1085

theorem c1087 : goal 29 536317924 6 11 8 5 3 [2129920, 1049088, 96, 229376, 3584, 448] :=
  @splitRule 29 536317924 6 10 8 5 3 [2129920, 1049088, 96, 229376, 3584, 448] 1156 (by decide +kernel) c1081 c1086

theorem c1088 : goal 29 536317925 7 12 8 5 3 [2129920, 1049088, 96, 262145, 229376, 3584, 448] :=
  @pairRule 29 536317925 6 11 8 5 3 [2129920, 1049088, 96, 262145, 229376, 3584, 448] 0 18 (by decide) rfl c1087

theorem c1089 : goal 29 536317927 8 13 8 5 3 [6, 2129920, 1049088, 96, 262145, 229376, 3584, 448, 7] :=
  @pairRule 29 536317927 7 12 8 5 3 [6, 2129920, 1049088, 96, 262145, 229376, 3584, 448, 7] 1 2 (by decide) rfl c1088

theorem c1090 : goal 29 536317927 8 14 8 5 3 [2129920, 1049088, 96, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 536317927 8 13 8 5 3 [2129920, 1049088, 96, 262145, 229376, 3584, 448, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1079 (by decide) (by decide) (by decide)) c1089

theorem c1091 : goal 29 536317927 8 15 8 5 3 [1049088, 96, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 536317927 8 14 8 5 3 [1049088, 96, 262145, 229376, 3584, 448, 7] 2129920 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1066 (by decide) (by decide) (by decide)) c1090

theorem c1092 : goal 29 536317927 8 16 8 5 3 [96, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 536317927 8 15 8 5 3 [96, 262145, 229376, 3584, 448, 7] 1049088 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1047 (by decide) (by decide) (by decide)) c1091

theorem c1093 : goal 29 536317927 8 17 8 5 3 [262145, 229376, 3584, 448, 7] :=
  @splitRule 29 536317927 8 16 8 5 3 [262145, 229376, 3584, 448, 7] 96 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1031 (by decide) (by decide) (by decide)) c1092

theorem c1094 : goal 29 536317943 9 18 8 5 3 [262145, 229376, 3584, 448, 56, 7] :=
  @pairRule 29 536317943 8 17 8 5 3 [262145, 229376, 3584, 448, 56, 7] 4 5 (by decide) rfl c1093

theorem c1095 : goal 29 535791661 7 9 3 2 3 [4196352, 65568, 2129920, 2052, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791661 7 8 3 2 3 [4196352, 65568, 2129920, 2052, 524296, 262145, 229376, 56, 7] 655360 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p810 (by decide) (by decide) (by decide)) p811

theorem c1096 : goal 29 535791661 7 10 3 2 3 [65568, 2129920, 2052, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791661 7 9 3 2 3 [65568, 2129920, 2052, 524296, 262145, 229376, 56, 7] 4196352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p809 (by decide) (by decide) (by decide)) c1095

theorem c1097 : goal 29 535791661 7 11 3 3 3 [2129920, 2052, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791661 7 10 3 3 3 [2129920, 2052, 524296, 262145, 229376, 56, 7] 65568 (by decide +kernel) p808 (expand (k' := 3) (z' := 3) (w' := 3) c1096 (by decide) (by decide) (by decide))

theorem c1098 : goal 29 535791661 7 12 3 3 3 [2052, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791661 7 11 3 3 3 [2052, 524296, 262145, 229376, 56, 7] 2129920 (by decide +kernel) p807 c1097

theorem c1099 : goal 29 535791661 7 13 3 3 3 [524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791661 7 12 3 3 3 [524296, 262145, 229376, 56, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p393 (by decide) (by decide) (by decide)) c1098

theorem c1100 : goal 29 533692479 7 11 5 4 3 [34816, 18, 524296, 262145, 229376, 56, 7] :=
  @pinRule 29 533692479 6 11 5 4 3 [34816, 18, 524296, 262145, 229376, 56, 7] 15 rfl c546

theorem c1101 : goal 29 535529530 6 10 4 3 3 [2099200, 34816, 18, 524296, 229376, 56] :=
  @splitRule 29 535529530 6 9 4 3 3 [2099200, 34816, 18, 524296, 229376, 56] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p812 (by decide) (by decide) (by decide)) p813

theorem c1102 : goal 29 535529531 7 10 4 3 3 [2099200, 34816, 18, 524296, 262145, 229376, 56, 7] :=
  @pinRule 29 535529531 6 10 4 3 3 [2099200, 34816, 18, 524296, 262145, 229376, 56, 7] 0 rfl c1101

theorem c1103 : goal 29 531531807 7 9 3 2 3 [262148, 2099200, 34816, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 531531807 7 8 3 2 3 [262148, 2099200, 34816, 18, 524296, 262145, 229376, 56, 7] 8519680 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p814 (by decide) (by decide) (by decide)) p815

theorem c1104 : goal 29 535791679 7 9 4 3 3 [4259872, 262148, 2099200, 34816, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791679 7 8 4 3 3 [4259872, 262148, 2099200, 34816, 18, 524296, 262145, 229376, 56, 7] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p816 (by decide) (by decide) (by decide)) p817

theorem c1105 : goal 29 535791679 7 10 5 4 3 [262148, 2099200, 34816, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791679 7 9 5 4 3 [262148, 2099200, 34816, 18, 524296, 262145, 229376, 56, 7] 4259872 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1103 (by decide) (by decide) (by decide)) c1104

theorem c1106 : goal 29 535791679 7 11 5 4 3 [2099200, 34816, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791679 7 10 5 4 3 [2099200, 34816, 18, 524296, 262145, 229376, 56, 7] 262148 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1102 (by decide) (by decide) (by decide)) c1105

theorem c1107 : goal 29 535791679 7 12 5 4 3 [34816, 18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791679 7 11 5 4 3 [34816, 18, 524296, 262145, 229376, 56, 7] 2099200 (by decide +kernel) c1100 c1106

theorem c1108 : goal 29 535791679 7 13 5 4 3 [18, 524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791679 7 12 5 4 3 [18, 524296, 262145, 229376, 56, 7] 34816 (by decide +kernel) c543 c1107

theorem c1109 : goal 29 535791679 7 14 5 4 3 [524296, 262145, 229376, 56, 7] :=
  @splitRule 29 535791679 7 13 5 4 3 [524296, 262145, 229376, 56, 7] 18 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1099 (by decide) (by decide) (by decide)) c1108

theorem c1110 : goal 29 535792703 8 15 5 4 3 [524296, 262145, 229376, 3584, 56, 7] :=
  @pairRule 29 535792703 7 14 5 4 3 [524296, 262145, 229376, 3584, 56, 7] 10 11 (by decide) rfl c1109

theorem c1111 : goal 29 533204798 6 9 4 3 3 [34, 4194310, 1040, 768, 524296, 3584, 56] :=
  @splitRule 29 533204798 6 8 4 3 3 [34, 4194310, 1040, 768, 524296, 3584, 56] 8390660 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p821 (by decide) (by decide) (by decide)) p822

theorem c1112 : goal 29 533204798 6 10 4 3 3 [4194310, 1040, 768, 524296, 3584, 56] :=
  @splitRule 29 533204798 6 9 4 3 3 [4194310, 1040, 768, 524296, 3584, 56] 34 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p820 (by decide) (by decide) (by decide)) c1111

theorem c1113 : goal 29 533204798 6 11 5 4 3 [1040, 768, 524296, 3584, 56] :=
  @splitRule 29 533204798 6 10 5 4 3 [1040, 768, 524296, 3584, 56] 4194310 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p819 (by decide) (by decide) (by decide)) c1112

theorem c1114 : goal 29 533204798 6 12 5 4 3 [768, 524296, 3584, 56] :=
  @splitRule 29 533204798 6 11 5 4 3 [768, 524296, 3584, 56] 1040 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p818 (by decide) (by decide) (by decide)) c1113

theorem c1115 : goal 29 533204799 7 12 5 4 3 [768, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 533204799 6 12 5 4 3 [768, 524296, 262145, 3584, 56, 7] 0 rfl c1114

theorem c1116 : goal 29 533597997 7 9 3 2 3 [4194308, 1056, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533597997 7 8 3 2 3 [4194308, 1056, 393216, 768, 524296, 262145, 3584, 56, 7] 526336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p825 (by decide) (by decide) (by decide)) p826

theorem c1117 : goal 29 533597997 7 10 3 2 3 [1056, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533597997 7 9 3 2 3 [1056, 393216, 768, 524296, 262145, 3584, 56, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p824 (by decide) (by decide) (by decide)) c1116

theorem c1118 : goal 29 533597997 7 11 3 3 3 [393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533597997 7 10 3 3 3 [393216, 768, 524296, 262145, 3584, 56, 7] 1056 (by decide +kernel) p823 (expand (k' := 3) (z' := 3) (w' := 3) c1117 (by decide) (by decide) (by decide))

theorem c1119 : goal 29 533203775 6 9 3 2 3 [12582944, 18, 768, 524296, 3584, 56, 7] :=
  @splitRule 29 533203775 6 8 3 2 3 [12582944, 18, 768, 524296, 3584, 56, 7] 4194305 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p828 (by decide) (by decide) (by decide)) p829

theorem c1120 : goal 29 533203775 6 10 4 3 3 [18, 768, 524296, 3584, 56, 7] :=
  @splitRule 29 533203775 6 9 4 3 3 [18, 768, 524296, 3584, 56, 7] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p827 (by decide) (by decide) (by decide)) c1119

theorem c1121 : goal 29 533465919 7 10 4 3 3 [18, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 533465919 6 10 4 3 3 [18, 393216, 768, 524296, 262145, 3584, 56, 7] 18 rfl c1120

theorem c1122 : goal 29 533597215 6 9 3 2 3 [132096, 18, 393216, 524296, 262145, 56, 7] :=
  @splitRule 29 533597215 6 8 3 2 3 [132096, 18, 393216, 524296, 262145, 56, 7] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p830 (by decide) (by decide) (by decide)) p831

theorem c1123 : goal 29 533597727 7 9 3 2 3 [132096, 18, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 533597727 6 9 3 2 3 [132096, 18, 393216, 768, 524296, 262145, 3584, 56, 7] 9 rfl c1122

theorem c1124 : goal 29 533598015 7 9 3 2 3 [288, 132096, 18, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533598015 7 8 3 2 3 [288, 132096, 18, 393216, 768, 524296, 262145, 3584, 56, 7] 524292 (by decide +kernel) p832 p833

theorem c1125 : goal 29 533598015 7 10 3 2 3 [132096, 18, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533598015 7 9 3 2 3 [132096, 18, 393216, 768, 524296, 262145, 3584, 56, 7] 288 (by decide +kernel) c1123 c1124

theorem c1126 : goal 29 533598015 7 11 4 3 3 [18, 393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533598015 7 10 4 3 3 [18, 393216, 768, 524296, 262145, 3584, 56, 7] 132096 (by decide +kernel) c1121 (expand (k' := 4) (z' := 3) (w' := 3) c1125 (by decide) (by decide) (by decide))

theorem c1127 : goal 29 533598015 7 12 4 3 3 [393216, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533598015 7 11 4 3 3 [393216, 768, 524296, 262145, 3584, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1118 (by decide) (by decide) (by decide)) c1126

theorem c1128 : goal 29 533598015 7 13 5 4 3 [768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533598015 7 12 5 4 3 [768, 524296, 262145, 3584, 56, 7] 393216 (by decide +kernel) c1115 (expand (k' := 5) (z' := 4) (w' := 3) c1127 (by decide) (by decide) (by decide))

theorem c1129 : goal 29 533663551 8 14 5 4 3 [768, 524296, 262145, 229376, 3584, 56, 7] :=
  @pairRule 29 533663551 7 13 5 4 3 [768, 524296, 262145, 229376, 3584, 56, 7] 16 17 (by decide) rfl c1128

theorem c1130 : goal 29 535007024 6 9 4 3 3 [2064, 4194352, 66560, 2129920, 768, 229376, 3584] :=
  @splitRule 29 535007024 6 8 4 3 3 [2064, 4194352, 66560, 2129920, 768, 229376, 3584] 8519712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p837 (by decide) (by decide) (by decide)) p838

theorem c1131 : goal 29 535007024 6 10 4 3 3 [4194352, 66560, 2129920, 768, 229376, 3584] :=
  @splitRule 29 535007024 6 9 4 3 3 [4194352, 66560, 2129920, 768, 229376, 3584] 2064 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p836 (by decide) (by decide) (by decide)) c1130

theorem c1132 : goal 29 535007024 6 11 5 4 3 [66560, 2129920, 768, 229376, 3584] :=
  @splitRule 29 535007024 6 10 5 4 3 [66560, 2129920, 768, 229376, 3584] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p835 (by decide) (by decide) (by decide)) c1131

theorem c1133 : goal 29 535007024 6 12 5 4 3 [2129920, 768, 229376, 3584] :=
  @splitRule 29 535007024 6 11 5 4 3 [2129920, 768, 229376, 3584] 66560 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p834 (by decide) (by decide) (by decide)) c1132

theorem c1134 : goal 29 535007032 7 12 5 4 3 [2129920, 768, 524296, 229376, 3584, 56] :=
  @pinRule 29 535007032 6 12 5 4 3 [2129920, 768, 524296, 229376, 3584, 56] 3 rfl c1133

theorem c1135 : goal 29 535792424 7 9 3 2 3 [4194336, 67584, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535792424 7 8 3 2 3 [4194336, 67584, 786432, 2129920, 768, 524296, 229376, 3584, 56] 131328 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p841 (by decide) (by decide) (by decide)) p842

theorem c1136 : goal 29 535792424 7 10 3 2 3 [67584, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535792424 7 9 3 2 3 [67584, 786432, 2129920, 768, 524296, 229376, 3584, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p840 (by decide) (by decide) (by decide)) c1135

theorem c1137 : goal 29 535792424 7 11 3 3 3 [786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535792424 7 10 3 3 3 [786432, 2129920, 768, 524296, 229376, 3584, 56] 67584 (by decide +kernel) p839 (expand (k' := 3) (z' := 3) (w' := 3) c1136 (by decide) (by decide) (by decide))

theorem c1138 : goal 29 534941496 6 9 3 2 3 [12584960, 1040, 2129920, 768, 229376, 3584, 56] :=
  @splitRule 29 534941496 6 8 3 2 3 [12584960, 1040, 2129920, 768, 229376, 3584, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p844 (by decide) (by decide) (by decide)) p845

theorem c1139 : goal 29 534941496 6 10 4 3 3 [1040, 2129920, 768, 229376, 3584, 56] :=
  @splitRule 29 534941496 6 9 4 3 3 [1040, 2129920, 768, 229376, 3584, 56] 12584960 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p843 (by decide) (by decide) (by decide)) c1138

theorem c1140 : goal 29 535465784 7 10 4 3 3 [1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @pinRule 29 535465784 6 10 4 3 3 [1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] 19 rfl c1139

theorem c1141 : goal 29 533661496 6 9 3 2 3 [327680, 1040, 786432, 768, 524296, 3584, 56] :=
  @splitRule 29 533661496 6 8 3 2 3 [327680, 1040, 786432, 768, 524296, 3584, 56] 196608 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p846 (by decide) (by decide) (by decide)) p847

theorem c1142 : goal 29 533694264 7 9 3 2 3 [327680, 1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @pinRule 29 533694264 6 9 3 2 3 [327680, 1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] 15 rfl c1141

theorem c1143 : goal 29 535793464 7 9 3 2 3 [2099200, 327680, 1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793464 7 8 3 2 3 [2099200, 327680, 1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] 288 (by decide +kernel) p848 p849

theorem c1144 : goal 29 535793464 7 10 3 2 3 [327680, 1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793464 7 9 3 2 3 [327680, 1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] 2099200 (by decide +kernel) c1142 c1143

theorem c1145 : goal 29 535793464 7 11 4 3 3 [1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793464 7 10 4 3 3 [1040, 786432, 2129920, 768, 524296, 229376, 3584, 56] 327680 (by decide +kernel) c1140 (expand (k' := 4) (z' := 3) (w' := 3) c1144 (by decide) (by decide) (by decide))

theorem c1146 : goal 29 535793464 7 12 4 3 3 [786432, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793464 7 11 4 3 3 [786432, 2129920, 768, 524296, 229376, 3584, 56] 1040 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1137 (by decide) (by decide) (by decide)) c1145

theorem c1147 : goal 29 535793464 7 13 5 4 3 [2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793464 7 12 5 4 3 [2129920, 768, 524296, 229376, 3584, 56] 786432 (by decide +kernel) c1134 (expand (k' := 5) (z' := 4) (w' := 3) c1146 (by decide) (by decide) (by decide))

theorem c1148 : goal 29 535793465 8 13 5 4 3 [2129920, 768, 524296, 262145, 229376, 3584, 56, 7] :=
  @pinRule 29 535793465 7 13 5 4 3 [2129920, 768, 524296, 262145, 229376, 3584, 56, 7] 0 rfl c1147

theorem c1149 : goal 29 535792424 6 9 6 4 3 [4521984, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535792424 6 8 6 4 3 [4521984, 2129920, 768, 524296, 229376, 3584, 56] 655392 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p851 (by decide) (by decide) (by decide)) p852

theorem c1150 : goal 29 535792424 6 10 7 5 3 [2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535792424 6 9 7 5 3 [2129920, 768, 524296, 229376, 3584, 56] 4521984 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p850 (by decide) (by decide) (by decide)) c1149

theorem c1151 : goal 29 535006996 5 9 6 4 3 [1044, 2129920, 768, 229376, 3584] :=
  @splitRule 29 535006996 5 8 6 4 3 [1044, 2129920, 768, 229376, 3584] 4261888 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p853 (by decide) (by decide) (by decide)) p854

theorem c1152 : goal 29 535007004 6 9 6 4 3 [1044, 2129920, 768, 524296, 229376, 3584, 56] :=
  @pinRule 29 535007004 5 9 6 4 3 [1044, 2129920, 768, 524296, 229376, 3584, 56] 3 rfl c1151

theorem c1153 : goal 29 535793468 6 8 5 2 3 [2099204, 786464, 1044, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793468 6 7 5 2 3 [2099204, 786464, 1044, 2129920, 768, 524296, 229376, 3584, 56] 328704 (by decide +kernel) p856 p857

theorem c1154 : goal 29 535793468 6 9 6 3 3 [786464, 1044, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793468 6 8 6 3 3 [786464, 1044, 2129920, 768, 524296, 229376, 3584, 56] 2099204 (by decide +kernel) p855 c1153

theorem c1155 : goal 29 535793468 6 10 7 4 3 [1044, 2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793468 6 9 7 4 3 [1044, 2129920, 768, 524296, 229376, 3584, 56] 786464 (by decide +kernel) c1152 c1154

theorem c1156 : goal 29 535793468 6 11 8 5 3 [2129920, 768, 524296, 229376, 3584, 56] :=
  @splitRule 29 535793468 6 10 8 5 3 [2129920, 768, 524296, 229376, 3584, 56] 1044 (by decide +kernel) c1150 c1155

theorem c1157 : goal 29 535793469 7 12 8 5 3 [2129920, 768, 524296, 262145, 229376, 3584, 56] :=
  @pairRule 29 535793469 6 11 8 5 3 [2129920, 768, 524296, 262145, 229376, 3584, 56] 0 18 (by decide) rfl c1156

theorem c1158 : goal 29 535793471 8 13 8 5 3 [6, 2129920, 768, 524296, 262145, 229376, 3584, 56, 7] :=
  @pairRule 29 535793471 7 12 8 5 3 [6, 2129920, 768, 524296, 262145, 229376, 3584, 56, 7] 1 2 (by decide) rfl c1157

theorem c1159 : goal 29 535793471 8 14 8 5 3 [2129920, 768, 524296, 262145, 229376, 3584, 56, 7] :=
  @splitRule 29 535793471 8 13 8 5 3 [2129920, 768, 524296, 262145, 229376, 3584, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1148 (by decide) (by decide) (by decide)) c1158

theorem c1160 : goal 29 535793471 8 15 8 5 3 [768, 524296, 262145, 229376, 3584, 56, 7] :=
  @splitRule 29 535793471 8 14 8 5 3 [768, 524296, 262145, 229376, 3584, 56, 7] 2129920 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1129 (by decide) (by decide) (by decide)) c1159

theorem c1161 : goal 29 535793471 8 16 8 5 3 [524296, 262145, 229376, 3584, 56, 7] :=
  @splitRule 29 535793471 8 15 8 5 3 [524296, 262145, 229376, 3584, 56, 7] 768 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1110 (by decide) (by decide) (by decide)) c1160

theorem c1162 : goal 29 535793599 9 17 8 5 3 [524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pairRule 29 535793599 8 16 8 5 3 [524296, 262145, 229376, 3584, 448, 56, 7] 7 8 (by decide) rfl c1161

theorem c1163 : goal 29 533957104 6 9 4 3 3 [272, 4194352, 65664, 34816, 1048640, 229376, 448] :=
  @splitRule 29 533957104 6 8 4 3 3 [272, 4194352, 65664, 34816, 1048640, 229376, 448] 8519712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p861 (by decide) (by decide) (by decide)) p862

theorem c1164 : goal 29 533957104 6 10 4 3 3 [4194352, 65664, 34816, 1048640, 229376, 448] :=
  @splitRule 29 533957104 6 9 4 3 3 [4194352, 65664, 34816, 1048640, 229376, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p860 (by decide) (by decide) (by decide)) c1163

theorem c1165 : goal 29 533957104 6 11 5 4 3 [65664, 34816, 1048640, 229376, 448] :=
  @splitRule 29 533957104 6 10 5 4 3 [65664, 34816, 1048640, 229376, 448] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p859 (by decide) (by decide) (by decide)) c1164

theorem c1166 : goal 29 533957104 6 12 5 4 3 [34816, 1048640, 229376, 448] :=
  @splitRule 29 533957104 6 11 5 4 3 [34816, 1048640, 229376, 448] 65664 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p858 (by decide) (by decide) (by decide)) c1165

theorem c1167 : goal 29 533957112 7 12 5 4 3 [34816, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 533957112 6 12 5 4 3 [34816, 1048640, 524296, 229376, 448, 56] 3 rfl c1166

theorem c1168 : goal 29 534743400 7 9 3 2 3 [4194336, 65792, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743400 7 8 3 2 3 [4194336, 65792, 786432, 34816, 1048640, 524296, 229376, 448, 56] 1179648 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p865 (by decide) (by decide) (by decide)) p866

theorem c1169 : goal 29 534743400 7 10 3 2 3 [65792, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743400 7 9 3 2 3 [65792, 786432, 34816, 1048640, 524296, 229376, 448, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p864 (by decide) (by decide) (by decide)) c1168

theorem c1170 : goal 29 534743400 7 11 3 3 3 [786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743400 7 10 3 3 3 [786432, 34816, 1048640, 524296, 229376, 448, 56] 65792 (by decide +kernel) p863 (expand (k' := 3) (z' := 3) (w' := 3) c1169 (by decide) (by decide) (by decide))

theorem c1171 : goal 29 533891576 6 9 3 2 3 [12583168, 144, 34816, 1048640, 229376, 448, 56] :=
  @splitRule 29 533891576 6 8 3 2 3 [12583168, 144, 34816, 1048640, 229376, 448, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p868 (by decide) (by decide) (by decide)) p869

theorem c1172 : goal 29 533891576 6 10 4 3 3 [144, 34816, 1048640, 229376, 448, 56] :=
  @splitRule 29 533891576 6 9 4 3 3 [144, 34816, 1048640, 229376, 448, 56] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p867 (by decide) (by decide) (by decide)) c1171

theorem c1173 : goal 29 534415864 7 10 4 3 3 [144, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 534415864 6 10 4 3 3 [144, 786432, 34816, 1048640, 524296, 229376, 448, 56] 19 rfl c1172

theorem c1174 : goal 29 534741240 7 9 3 2 3 [327680, 144, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 534741240 6 9 3 2 3 [327680, 144, 786432, 34816, 1048640, 524296, 229376, 448, 56] 15 rfl c640

theorem c1175 : goal 29 534743544 7 9 3 2 3 [2304, 327680, 144, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743544 7 8 3 2 3 [2304, 327680, 144, 786432, 34816, 1048640, 524296, 229376, 448, 56] 1048608 (by decide +kernel) p870 p871

theorem c1176 : goal 29 534743544 7 10 3 2 3 [327680, 144, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743544 7 9 3 2 3 [327680, 144, 786432, 34816, 1048640, 524296, 229376, 448, 56] 2304 (by decide +kernel) c1174 c1175

theorem c1177 : goal 29 534743544 7 11 4 3 3 [144, 786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743544 7 10 4 3 3 [144, 786432, 34816, 1048640, 524296, 229376, 448, 56] 327680 (by decide +kernel) c1173 (expand (k' := 4) (z' := 3) (w' := 3) c1176 (by decide) (by decide) (by decide))

theorem c1178 : goal 29 534743544 7 12 4 3 3 [786432, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743544 7 11 4 3 3 [786432, 34816, 1048640, 524296, 229376, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1170 (by decide) (by decide) (by decide)) c1177

theorem c1179 : goal 29 534743544 7 13 5 4 3 [34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743544 7 12 5 4 3 [34816, 1048640, 524296, 229376, 448, 56] 786432 (by decide +kernel) c1167 (expand (k' := 5) (z' := 4) (w' := 3) c1178 (by decide) (by decide) (by decide))

theorem c1180 : goal 29 534743545 8 13 5 4 3 [34816, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @pinRule 29 534743545 7 13 5 4 3 [34816, 1048640, 524296, 262145, 229376, 448, 56, 7] 0 rfl c1179

theorem c1181 : goal 29 534743400 6 9 6 4 3 [4521984, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743400 6 8 6 4 3 [4521984, 34816, 1048640, 524296, 229376, 448, 56] 655392 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p873 (by decide) (by decide) (by decide)) p874

theorem c1182 : goal 29 534743400 6 10 7 5 3 [34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743400 6 9 7 5 3 [34816, 1048640, 524296, 229376, 448, 56] 4521984 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p872 (by decide) (by decide) (by decide)) c1181

theorem c1183 : goal 29 533957076 5 9 6 4 3 [148, 34816, 1048640, 229376, 448] :=
  @splitRule 29 533957076 5 8 6 4 3 [148, 34816, 1048640, 229376, 448] 4260096 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p875 (by decide) (by decide) (by decide)) p876

theorem c1184 : goal 29 533957084 6 9 6 4 3 [148, 34816, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 533957084 5 9 6 4 3 [148, 34816, 1048640, 524296, 229376, 448, 56] 3 rfl c1183

theorem c1185 : goal 29 534743548 6 8 5 2 3 [2308, 786464, 148, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743548 6 7 5 2 3 [2308, 786464, 148, 34816, 1048640, 524296, 229376, 448, 56] 327808 (by decide +kernel) p878 p879

theorem c1186 : goal 29 534743548 6 9 6 3 3 [786464, 148, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743548 6 8 6 3 3 [786464, 148, 34816, 1048640, 524296, 229376, 448, 56] 2308 (by decide +kernel) p877 c1185

theorem c1187 : goal 29 534743548 6 10 7 4 3 [148, 34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743548 6 9 7 4 3 [148, 34816, 1048640, 524296, 229376, 448, 56] 786464 (by decide +kernel) c1184 c1186

theorem c1188 : goal 29 534743548 6 11 8 5 3 [34816, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534743548 6 10 8 5 3 [34816, 1048640, 524296, 229376, 448, 56] 148 (by decide +kernel) c1182 c1187

theorem c1189 : goal 29 534743549 7 12 8 5 3 [34816, 1048640, 524296, 262145, 229376, 448, 56] :=
  @pairRule 29 534743549 6 11 8 5 3 [34816, 1048640, 524296, 262145, 229376, 448, 56] 0 18 (by decide) rfl c1188

theorem c1190 : goal 29 534743551 8 13 8 5 3 [6, 34816, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @pairRule 29 534743551 7 12 8 5 3 [6, 34816, 1048640, 524296, 262145, 229376, 448, 56, 7] 1 2 (by decide) rfl c1189

theorem c1191 : goal 29 534743551 8 14 8 5 3 [34816, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @splitRule 29 534743551 8 13 8 5 3 [34816, 1048640, 524296, 262145, 229376, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1180 (by decide) (by decide) (by decide)) c1190

theorem c1192 : goal 29 534743551 8 15 8 5 3 [1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @splitRule 29 534743551 8 14 8 5 3 [1048640, 524296, 262145, 229376, 448, 56, 7] 34816 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c628 (by decide) (by decide) (by decide)) c1191

theorem c1193 : goal 29 534744575 9 16 8 5 3 [1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pairRule 29 534744575 8 15 8 5 3 [1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 10 11 (by decide) rfl c1192

theorem c1194 : goal 29 531763184 6 9 4 3 3 [272, 131120, 1152, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531763184 6 8 4 3 3 [272, 131120, 1152, 2097664, 1048640, 3584, 448] 8390688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p883 (by decide) (by decide) (by decide)) p884

theorem c1195 : goal 29 531763184 6 10 4 3 3 [131120, 1152, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531763184 6 9 4 3 3 [131120, 1152, 2097664, 1048640, 3584, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p882 (by decide) (by decide) (by decide)) c1194

theorem c1196 : goal 29 531763184 6 11 5 4 3 [1152, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531763184 6 10 5 4 3 [1152, 2097664, 1048640, 3584, 448] 131120 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p881 (by decide) (by decide) (by decide)) c1195

theorem c1197 : goal 29 531763184 6 12 5 4 3 [2097664, 1048640, 3584, 448] :=
  @splitRule 29 531763184 6 11 5 4 3 [2097664, 1048640, 3584, 448] 1152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p880 (by decide) (by decide) (by decide)) c1196

theorem c1198 : goal 29 531763192 7 12 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 531763192 6 12 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] 3 rfl c1197

theorem c1199 : goal 29 532549480 7 9 3 2 3 [131104, 1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549480 7 8 3 2 3 [131104, 1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 1050624 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p887 (by decide) (by decide) (by decide)) p888

theorem c1200 : goal 29 532549480 7 10 3 2 3 [1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549480 7 9 3 2 3 [1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p886 (by decide) (by decide) (by decide)) c1199

theorem c1201 : goal 29 532549480 7 11 3 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549480 7 10 3 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] 1280 (by decide +kernel) p885 (expand (k' := 3) (z' := 3) (w' := 3) c1200 (by decide) (by decide) (by decide))

theorem c1202 : goal 29 531762168 6 9 3 2 3 [8519936, 144, 2097664, 1048640, 3584, 448, 56] :=
  @splitRule 29 531762168 6 8 3 2 3 [8519936, 144, 2097664, 1048640, 3584, 448, 56] 131080 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p890 (by decide) (by decide) (by decide)) p891

theorem c1203 : goal 29 531762168 6 10 4 3 3 [144, 2097664, 1048640, 3584, 448, 56] :=
  @splitRule 29 531762168 6 9 4 3 3 [144, 2097664, 1048640, 3584, 448, 56] 8519936 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p889 (by decide) (by decide) (by decide)) c1202

theorem c1204 : goal 29 532286456 7 10 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 532286456 6 10 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 19 rfl c1203

theorem c1205 : goal 29 530451704 6 9 3 2 3 [263168, 144, 786432, 1048640, 524296, 448, 56] :=
  @splitRule 29 530451704 6 8 3 2 3 [263168, 144, 786432, 1048640, 524296, 448, 56] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p892 (by decide) (by decide) (by decide)) p893

theorem c1206 : goal 29 530452216 7 9 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 530452216 6 9 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 9 rfl c1205

theorem c1207 : goal 29 532549624 7 9 3 2 3 [2097408, 263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549624 7 8 3 2 3 [2097408, 263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 1048608 (by decide +kernel) p894 p895

theorem c1208 : goal 29 532549624 7 10 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549624 7 9 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 2097408 (by decide +kernel) c1206 c1207

theorem c1209 : goal 29 532549624 7 11 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549624 7 10 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 263168 (by decide +kernel) c1204 (expand (k' := 4) (z' := 3) (w' := 3) c1208 (by decide) (by decide) (by decide))

theorem c1210 : goal 29 532549624 7 12 4 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549624 7 11 4 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1201 (by decide) (by decide) (by decide)) c1209

theorem c1211 : goal 29 532549624 7 13 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549624 7 12 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] 786432 (by decide +kernel) c1198 (expand (k' := 5) (z' := 4) (w' := 3) c1210 (by decide) (by decide) (by decide))

theorem c1212 : goal 29 532549625 8 13 5 4 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] :=
  @pinRule 29 532549625 7 13 5 4 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] 0 rfl c1211

theorem c1213 : goal 29 532549480 6 9 6 4 3 [394240, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549480 6 8 6 4 3 [394240, 2097664, 1048640, 524296, 3584, 448, 56] 526368 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p897 (by decide) (by decide) (by decide)) p898

theorem c1214 : goal 29 532549480 6 10 7 5 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549480 6 9 7 5 3 [2097664, 1048640, 524296, 3584, 448, 56] 394240 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p896 (by decide) (by decide) (by decide)) c1213

theorem c1215 : goal 29 531763156 5 9 6 4 3 [148, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531763156 5 8 6 4 3 [148, 2097664, 1048640, 3584, 448] 132352 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p899 (by decide) (by decide) (by decide)) p900

theorem c1216 : goal 29 531763164 6 9 6 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 531763164 5 9 6 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] 3 rfl c1215

theorem c1217 : goal 29 532549628 6 8 5 2 3 [2097412, 786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549628 6 7 5 2 3 [2097412, 786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] 263296 (by decide +kernel) p902 p903

theorem c1218 : goal 29 532549628 6 9 6 3 3 [786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549628 6 8 6 3 3 [786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] 2097412 (by decide +kernel) p901 c1217

theorem c1219 : goal 29 532549628 6 10 7 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549628 6 9 7 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] 786464 (by decide +kernel) c1216 c1218

theorem c1220 : goal 29 532549628 6 11 8 5 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532549628 6 10 8 5 3 [2097664, 1048640, 524296, 3584, 448, 56] 148 (by decide +kernel) c1214 c1219

theorem c1221 : goal 29 532549629 7 12 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56] :=
  @pairRule 29 532549629 6 11 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56] 0 18 (by decide) rfl c1220

theorem c1222 : goal 29 532549631 8 13 8 5 3 [6, 2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] :=
  @pairRule 29 532549631 7 12 8 5 3 [6, 2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] 1 2 (by decide) rfl c1221

theorem c1223 : goal 29 532549631 8 14 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] :=
  @splitRule 29 532549631 8 13 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1212 (by decide) (by decide) (by decide)) c1222

theorem c1224 : goal 29 532615167 9 15 8 5 3 [2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pairRule 29 532615167 8 14 8 5 3 [2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 16 17 (by decide) rfl c1223

theorem c1225 : goal 29 536579588 6 8 2 1 3 [4325376, 2052, 1572868, 66560, 4227072, 2097664, 229376, 3584] :=
  @splitRule 29 536579588 6 7 2 1 3 [4325376, 2052, 1572868, 66560, 4227072, 2097664, 229376, 3584] 10485760 (by decide +kernel) p908 p909

theorem c1226 : goal 29 536579588 6 9 3 2 3 [2052, 1572868, 66560, 4227072, 2097664, 229376, 3584] :=
  @splitRule 29 536579588 6 8 3 2 3 [2052, 1572868, 66560, 4227072, 2097664, 229376, 3584] 4325376 (by decide +kernel) p907 (expand (k' := 3) (z' := 2) (w' := 3) c1225 (by decide) (by decide) (by decide))

theorem c1227 : goal 29 536579588 6 10 4 3 3 [1572868, 66560, 4227072, 2097664, 229376, 3584] :=
  @splitRule 29 536579588 6 9 4 3 3 [1572868, 66560, 4227072, 2097664, 229376, 3584] 2052 (by decide +kernel) p906 (expand (k' := 4) (z' := 3) (w' := 3) c1226 (by decide) (by decide) (by decide))

theorem c1228 : goal 29 536579588 6 11 5 4 3 [66560, 4227072, 2097664, 229376, 3584] :=
  @splitRule 29 536579588 6 10 5 4 3 [66560, 4227072, 2097664, 229376, 3584] 1572868 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p905 (by decide) (by decide) (by decide)) c1227

theorem c1229 : goal 29 536579588 6 12 5 4 3 [4227072, 2097664, 229376, 3584] :=
  @splitRule 29 536579588 6 11 5 4 3 [4227072, 2097664, 229376, 3584] 66560 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p904 (by decide) (by decide) (by decide)) c1228

theorem c1230 : goal 29 536579596 7 12 5 4 3 [4227072, 2097664, 524296, 229376, 3584, 56] :=
  @pinRule 29 536579596 6 12 5 4 3 [4227072, 2097664, 524296, 229376, 3584, 56] 3 rfl c1229

theorem c1231 : goal 29 536576558 7 11 3 3 3 [34, 4227072, 2097664, 524296, 229376, 3584, 56] :=
  @pinRule 29 536576558 6 11 3 3 3 [34, 4227072, 2097664, 524296, 229376, 3584, 56] 9 rfl c699

theorem c1232 : goal 29 536578094 5 9 5 4 3 [34, 4227072, 524296, 229376, 56] :=
  @splitRule 29 536578094 5 8 5 4 3 [34, 4227072, 524296, 229376, 56] 4196356 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p525 (by decide) (by decide) (by decide)) p910

theorem c1233 : goal 29 536578606 6 10 5 4 3 [34, 4227072, 2097664, 524296, 229376, 56] :=
  @pairRule 29 536578606 5 9 5 4 3 [34, 4227072, 2097664, 524296, 229376, 56] 9 21 (by decide) rfl c1232

theorem c1234 : goal 29 536579630 7 11 5 4 3 [3072, 34, 4227072, 2097664, 524296, 229376, 3584, 56] :=
  @pairRule 29 536579630 6 10 5 4 3 [3072, 34, 4227072, 2097664, 524296, 229376, 3584, 56] 10 11 (by decide) rfl c1233

theorem c1235 : goal 29 536579630 7 12 5 4 3 [34, 4227072, 2097664, 524296, 229376, 3584, 56] :=
  @splitRule 29 536579630 7 11 5 4 3 [34, 4227072, 2097664, 524296, 229376, 3584, 56] 3072 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1231 (by decide) (by decide) (by decide)) c1234

theorem c1236 : goal 29 536579630 7 13 5 4 3 [4227072, 2097664, 524296, 229376, 3584, 56] :=
  @splitRule 29 536579630 7 12 5 4 3 [4227072, 2097664, 524296, 229376, 3584, 56] 34 (by decide +kernel) c1230 c1235

theorem c1237 : goal 29 536579694 8 13 5 4 3 [4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @pinRule 29 536579694 7 13 5 4 3 [4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 6 rfl c1236

theorem c1238 : goal 29 530255196 6 9 3 3 3 [1028, 524292, 272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530255196 6 8 3 3 3 [1028, 524292, 272, 1048640, 524296, 448, 56] 3072 (by decide +kernel) p913 (expand (k' := 3) (z' := 3) (w' := 3) p914 (by decide) (by decide) (by decide))

theorem c1239 : goal 29 530255196 6 10 3 3 3 [524292, 272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530255196 6 9 3 3 3 [524292, 272, 1048640, 524296, 448, 56] 1028 (by decide +kernel) p912 c1238

theorem c1240 : goal 29 530255196 6 11 3 3 3 [272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530255196 6 10 3 3 3 [272, 1048640, 524296, 448, 56] 524292 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p911 (by decide) (by decide) (by decide)) c1239

theorem c1241 : goal 29 530287964 7 11 3 3 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 530287964 6 11 3 3 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] 15 rfl c1240

theorem c1242 : goal 29 533957970 6 10 3 3 3 [4194306, 272, 4227072, 1048640, 229376, 448] :=
  @splitRule 29 533957970 6 9 3 3 3 [4194306, 272, 4227072, 1048640, 229376, 448] 1026 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p915 (by decide) (by decide) (by decide)) p916

theorem c1243 : goal 29 533957978 7 10 3 3 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @pinRule 29 533957978 6 10 3 3 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 3 rfl c1242

theorem c1244 : goal 29 534482270 7 9 4 3 3 [3074, 524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534482270 7 8 4 3 3 [3074, 524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 4194304 (by decide +kernel) p917 (expand (k' := 4) (z' := 3) (w' := 3) p918 (by decide) (by decide) (by decide))

theorem c1245 : goal 29 534482270 7 10 5 4 3 [524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534482270 7 9 5 4 3 [524292, 4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 3074 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p533 (by decide) (by decide) (by decide)) c1244

theorem c1246 : goal 29 534482270 7 11 5 4 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534482270 7 10 5 4 3 [4194306, 272, 4227072, 1048640, 524296, 229376, 448, 56] 524292 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1243 (by decide) (by decide) (by decide)) c1245

theorem c1247 : goal 29 534482270 7 12 5 4 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] :=
  @splitRule 29 534482270 7 11 5 4 3 [272, 4227072, 1048640, 524296, 229376, 448, 56] 4194306 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1241 (by decide) (by decide) (by decide)) c1246

theorem c1248 : goal 29 534482782 8 12 5 4 3 [272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @pinRule 29 534482782 7 12 5 4 3 [272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 9 rfl c1247

theorem c1249 : goal 29 536055668 7 9 3 2 3 [1028, 20, 2097184, 272, 4227072, 2097664, 1048640, 229376, 3584, 448] :=
  @splitRule 29 536055668 7 8 3 2 3 [1028, 20, 2097184, 272, 4227072, 2097664, 1048640, 229376, 3584, 448] 66048 (by decide +kernel) p921 (expand (k' := 3) (z' := 2) (w' := 3) p922 (by decide) (by decide) (by decide))

theorem c1250 : goal 29 536055668 7 10 3 2 3 [20, 2097184, 272, 4227072, 2097664, 1048640, 229376, 3584, 448] :=
  @splitRule 29 536055668 7 9 3 2 3 [20, 2097184, 272, 4227072, 2097664, 1048640, 229376, 3584, 448] 1028 (by decide +kernel) p920 c1249

theorem c1251 : goal 29 536055668 7 11 3 3 3 [2097184, 272, 4227072, 2097664, 1048640, 229376, 3584, 448] :=
  @splitRule 29 536055668 7 10 3 3 3 [2097184, 272, 4227072, 2097664, 1048640, 229376, 3584, 448] 20 (by decide +kernel) p919 (expand (k' := 3) (z' := 3) (w' := 3) c1250 (by decide) (by decide) (by decide))

theorem c1252 : goal 29 536055676 8 11 3 3 3 [2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @pinRule 29 536055676 7 11 3 3 3 [2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 3 rfl c1251

theorem c1253 : goal 29 531828598 6 10 5 3 3 [2097184, 272, 2097664, 1048640, 3584, 448, 56] :=
  @splitRule 29 531828598 6 9 5 3 3 [2097184, 272, 2097664, 1048640, 3584, 448, 56] 256 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p923 (by decide) (by decide) (by decide)) p924

theorem c1254 : goal 29 532352886 7 10 5 3 3 [524290, 2097184, 272, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 532352886 6 10 5 3 3 [524290, 2097184, 272, 2097664, 1048640, 524296, 3584, 448, 56] 19 rfl c1253

theorem c1255 : goal 29 532385654 8 10 5 3 3 [524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @pinRule 29 532385654 7 10 5 3 3 [524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 15 rfl c1254

theorem c1256 : goal 29 536579966 8 9 4 2 3 [1026, 4194312, 524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536579966 8 8 4 2 3 [1026, 4194312, 524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 589824 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p926 (by decide) (by decide) (by decide)) p927

theorem c1257 : goal 29 536579966 8 10 4 2 3 [4194312, 524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536579966 8 9 4 2 3 [4194312, 524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 1026 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p925 (by decide) (by decide) (by decide)) c1256

theorem c1258 : goal 29 536579966 8 11 5 3 3 [524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536579966 8 10 5 3 3 [524290, 2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 4194312 (by decide +kernel) c1255 (expand (k' := 5) (z' := 3) (w' := 3) c1257 (by decide) (by decide) (by decide))

theorem c1259 : goal 29 536579966 8 12 5 3 3 [2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536579966 8 11 5 3 3 [2097184, 272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 524290 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1252 (by decide) (by decide) (by decide)) c1258

theorem c1260 : goal 29 536579966 8 13 5 4 3 [272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536579966 8 12 5 4 3 [272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 2097184 (by decide +kernel) c1248 (expand (k' := 5) (z' := 4) (w' := 3) c1259 (by decide) (by decide) (by decide))

theorem c1261 : goal 29 536579966 8 14 5 4 3 [4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536579966 8 13 5 4 3 [4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 272 (by decide +kernel) c1237 c1260

theorem c1262 : goal 29 536579967 9 14 5 4 3 [4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 536579967 8 14 5 4 3 [4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 0 rfl c1261

theorem c1263 : goal 29 528450245 8 11 2 2 3 [262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @pinRule 29 528450245 7 11 2 2 3 [262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 9 rfl c734

theorem c1264 : goal 29 528452549 8 11 4 3 3 [2304, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528452549 8 10 4 3 3 [2304, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 128 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p928 (by decide) (by decide) (by decide)) p929

theorem c1265 : goal 29 528452549 8 12 4 3 3 [262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528452549 8 11 4 3 3 [262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 2304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1263 (by decide) (by decide) (by decide)) c1264

theorem c1266 : goal 29 526353863 7 11 4 3 3 [1026, 262272, 4227072, 1048640, 262145, 229376, 448, 7] :=
  @splitRule 29 526353863 7 10 4 3 3 [1026, 262272, 4227072, 1048640, 262145, 229376, 448, 7] 196608 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p930 (by decide) (by decide) (by decide)) p931

theorem c1267 : goal 29 526354375 8 11 4 3 3 [1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @pinRule 29 526354375 7 11 4 3 3 [1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 9 rfl c1266

theorem c1268 : goal 29 526355655 7 9 3 2 3 [1114112, 1026, 262272, 4227072, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 526355655 7 8 3 2 3 [1114112, 1026, 262272, 4227072, 1048640, 262145, 229376, 3584, 448, 7] 131074 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p933 (by decide) (by decide) (by decide)) (expand (k' := 3) (z' := 2) (w' := 3) p934 (by decide) (by decide) (by decide))

theorem c1269 : goal 29 526355655 7 10 3 3 3 [1026, 262272, 4227072, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 526355655 7 9 3 3 3 [1026, 262272, 4227072, 1048640, 262145, 229376, 3584, 448, 7] 1114112 (by decide +kernel) p932 (expand (k' := 3) (z' := 3) (w' := 3) c1268 (by decide) (by decide) (by decide))

theorem c1270 : goal 29 528452807 8 10 3 3 3 [2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @pinRule 29 528452807 7 10 3 3 3 [2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 21 rfl c1269

theorem c1271 : goal 29 528125894 7 9 5 3 3 [768, 2099200, 1026, 4227072, 2097664, 1048640, 229376, 3584, 448, 7] :=
  @splitRule 29 528125894 7 8 5 3 3 [768, 2099200, 1026, 4227072, 2097664, 1048640, 229376, 3584, 448, 7] 2048 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p935 (by decide) (by decide) (by decide)) p936

theorem c1272 : goal 29 528388038 8 9 5 3 3 [768, 2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @pinRule 29 528388038 7 9 5 3 3 [768, 2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 18 rfl c1271

theorem c1273 : goal 29 528453575 8 9 4 2 3 [65537, 768, 2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528453575 8 8 4 2 3 [65537, 768, 2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 133120 (by decide +kernel) p937 p938

theorem c1274 : goal 29 528453575 8 10 5 3 3 [768, 2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528453575 8 9 5 3 3 [768, 2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 65537 (by decide +kernel) c1272 (expand (k' := 5) (z' := 3) (w' := 3) c1273 (by decide) (by decide) (by decide))

theorem c1275 : goal 29 528453575 8 11 5 3 3 [2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528453575 8 10 5 3 3 [2099200, 1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 768 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1270 (by decide) (by decide) (by decide)) c1274

theorem c1276 : goal 29 528453575 8 12 5 3 3 [1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528453575 8 11 5 3 3 [1026, 262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 2099200 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1267 (by decide) (by decide) (by decide)) c1275

theorem c1277 : goal 29 528453575 8 13 5 3 3 [262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] :=
  @splitRule 29 528453575 8 12 5 3 3 [262272, 4227072, 2097664, 1048640, 262145, 229376, 3584, 448, 7] 1026 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1265 (by decide) (by decide) (by decide)) c1276

theorem c1278 : goal 29 528453583 9 13 5 3 3 [262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 528453583 8 13 5 3 3 [262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 3 rfl c1277

theorem c1279 : goal 29 536775416 8 9 3 2 3 [9437184, 17039360, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536775416 8 8 3 2 3 [9437184, 17039360, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 526336 (by decide +kernel) p941 (expand (k' := 3) (z' := 2) (w' := 3) p942 (by decide) (by decide) (by decide))

theorem c1280 : goal 29 536775416 8 10 4 3 3 [17039360, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536775416 8 9 4 3 3 [17039360, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 9437184 (by decide +kernel) p940 (expand (k' := 4) (z' := 3) (w' := 3) c1279 (by decide) (by decide) (by decide))

theorem c1281 : goal 29 536775416 8 11 4 3 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] :=
  @splitRule 29 536775416 8 10 4 3 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56] 17039360 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p939 (by decide) (by decide) (by decide)) c1280

theorem c1282 : goal 29 536775417 9 11 4 3 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 536775417 8 11 4 3 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 0 rfl c1281

theorem c1283 : goal 29 519801405 7 9 2 2 3 [8388609, 65540, 8388656, 4227072, 2097664, 524296, 229376, 3584, 56, 7] :=
  @splitRule 29 519801405 7 8 2 2 3 [8388609, 65540, 8388656, 4227072, 2097664, 524296, 229376, 3584, 56, 7] 4196352 (by decide +kernel) p944 (expand (k' := 2) (z' := 2) (w' := 3) p945 (by decide) (by decide) (by decide))

theorem c1284 : goal 29 519801405 7 10 3 2 3 [65540, 8388656, 4227072, 2097664, 524296, 229376, 3584, 56, 7] :=
  @splitRule 29 519801405 7 9 3 2 3 [65540, 8388656, 4227072, 2097664, 524296, 229376, 3584, 56, 7] 8388609 (by decide +kernel) p943 (expand (k' := 3) (z' := 2) (w' := 3) c1283 (by decide) (by decide) (by decide))

theorem c1285 : goal 29 520063549 8 10 3 2 3 [65540, 8388656, 262272, 4227072, 2097664, 524296, 262145, 229376, 3584, 56, 7] :=
  @pinRule 29 520063549 7 10 3 2 3 [65540, 8388656, 262272, 4227072, 2097664, 524296, 262145, 229376, 3584, 56, 7] 18 rfl c1284

theorem c1286 : goal 29 520063613 9 10 3 2 3 [65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 520063613 8 10 3 2 3 [65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 6 rfl c1285

theorem c1287 : goal 29 536840957 9 9 4 2 3 [2064, 16777344, 65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536840957 9 8 4 2 3 [2064, 16777344, 65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 1179648 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p947 (by decide) (by decide) (by decide)) p948

theorem c1288 : goal 29 536840957 9 10 4 2 3 [16777344, 65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536840957 9 9 4 2 3 [16777344, 65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 2064 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p946 (by decide) (by decide) (by decide)) c1287

theorem c1289 : goal 29 536840957 9 11 4 2 3 [65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536840957 9 10 4 2 3 [65540, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 16777344 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c1286 (by decide) (by decide) (by decide)) c1288

theorem c1290 : goal 29 536840957 9 12 4 3 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536840957 9 11 4 3 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 65540 (by decide +kernel) c1282 (expand (k' := 4) (z' := 3) (w' := 3) c1289 (by decide) (by decide) (by decide))

theorem c1291 : goal 29 519737326 8 9 3 2 3 [524416, 1282, 8388656, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 519737326 8 8 3 2 3 [524416, 1282, 8388656, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56, 7] 1048704 (by decide +kernel) p950 (expand (k' := 3) (z' := 2) (w' := 3) p951 (by decide) (by decide) (by decide))

theorem c1292 : goal 29 519737326 8 10 3 2 3 [1282, 8388656, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 519737326 8 9 3 2 3 [1282, 8388656, 4227072, 2097664, 1048640, 524296, 229376, 3584, 448, 56, 7] 524416 (by decide +kernel) p949 c1291

theorem c1293 : goal 29 519999470 9 10 3 2 3 [1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 519999470 8 10 3 2 3 [1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 18 rfl c1292

theorem c1294 : goal 29 536773103 8 9 2 1 3 [16777217, 1282, 8388656, 262272, 4227072, 1048640, 524296, 262145, 229376, 448, 56, 7] :=
  @splitRule 29 536773103 8 8 2 1 3 [16777217, 1282, 8388656, 262272, 4227072, 1048640, 524296, 262145, 229376, 448, 56, 7] 1179648 (by decide +kernel) p952 p953

theorem c1295 : goal 29 536773615 9 9 2 1 3 [16777217, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 536773615 8 9 2 1 3 [16777217, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 9 rfl c1294

theorem c1296 : goal 29 536776687 9 10 6 3 3 [16777217, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536776687 9 9 6 3 3 [16777217, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 3072 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c1295 (by decide) (by decide) (by decide)) p954

theorem c1297 : goal 29 536776687 9 11 6 3 3 [1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536776687 9 10 6 3 3 [1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 16777217 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c1293 (by decide) (by decide) (by decide)) c1296

theorem c1298 : goal 29 531042231 6 9 5 3 3 [65552, 1282, 8388656, 262272, 2097664, 262145, 3584, 7] :=
  @splitRule 29 531042231 6 8 5 3 3 [65552, 1282, 8388656, 262272, 2097664, 262145, 3584, 7] 33 (by decide +kernel) p955 (expand (k' := 5) (z' := 3) (w' := 3) p956 (by decide) (by decide) (by decide))

theorem c1299 : goal 29 531042239 7 9 5 3 3 [65552, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 531042239 6 9 5 3 3 [65552, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] 3 rfl c1298

theorem c1300 : goal 29 531042239 6 9 6 3 3 [65552, 1282, 8388656, 262272, 2097664, 262145, 3584, 56, 7] :=
  @splitRule 29 531042239 6 8 6 3 3 [65552, 1282, 8388656, 262272, 2097664, 262145, 3584, 56, 7] 65537 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p957 (by decide) (by decide) (by decide)) p958

theorem c1301 : goal 29 531566527 7 9 6 3 3 [524288, 65552, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 531566527 6 9 6 3 3 [524288, 65552, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] 19 rfl c1300

theorem c1302 : goal 29 531566527 7 10 6 3 3 [65552, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 531566527 7 9 6 3 3 [65552, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] 524288 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c1299 (by decide) (by decide) (by decide)) c1301

theorem c1303 : goal 29 531599295 8 10 6 3 3 [65552, 1282, 8388656, 262272, 4227072, 2097664, 524296, 262145, 229376, 3584, 56, 7] :=
  @pinRule 29 531599295 7 10 6 3 3 [65552, 1282, 8388656, 262272, 4227072, 2097664, 524296, 262145, 229376, 3584, 56, 7] 15 rfl c1302

theorem c1304 : goal 29 531599359 9 10 6 3 3 [65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @pinRule 29 531599359 8 10 6 3 3 [65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 6 rfl c1303

theorem c1305 : goal 29 536842239 9 8 4 1 3 [2097156, 2162688, 5242880, 65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 7 4 1 3 [2097156, 2162688, 5242880, 65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 514 (by decide +kernel) p961 (expand (k' := 4) (z' := 1) (w' := 3) p962 (by decide) (by decide) (by decide))

theorem c1306 : goal 29 536842239 9 9 4 1 3 [2162688, 5242880, 65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 8 4 1 3 [2162688, 5242880, 65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 2097156 (by decide +kernel) p960 c1305

theorem c1307 : goal 29 536842239 9 10 5 2 3 [5242880, 65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 9 5 2 3 [5242880, 65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 2162688 (by decide +kernel) p959 (expand (k' := 5) (z' := 2) (w' := 3) c1306 (by decide) (by decide) (by decide))

theorem c1308 : goal 29 536842239 9 11 6 3 3 [65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 10 6 3 3 [65552, 1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 5242880 (by decide +kernel) c1304 (expand (k' := 6) (z' := 3) (w' := 3) c1307 (by decide) (by decide) (by decide))

theorem c1309 : goal 29 536842239 9 12 6 3 3 [1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 11 6 3 3 [1282, 8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 65552 (by decide +kernel) c1297 c1308

theorem c1310 : goal 29 536842239 9 13 7 4 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 12 7 4 3 [8388656, 262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 1282 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c1290 (by decide) (by decide) (by decide)) c1309

theorem c1311 : goal 29 536842239 9 14 8 5 3 [262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 13 8 5 3 [262272, 4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 8388656 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c1278 (by decide) (by decide) (by decide)) c1310

theorem c1312 : goal 29 536842239 9 15 8 5 3 [4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 14 8 5 3 [4227072, 2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 262272 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1262 (by decide) (by decide) (by decide)) c1311

theorem c1313 : goal 29 536842239 9 16 8 5 3 [2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 15 8 5 3 [2097664, 1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 4227072 (by decide +kernel) c1224 c1312

theorem c1314 : goal 29 536842239 9 17 8 5 3 [1048640, 524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 16 8 5 3 [1048640, 524296, 262145, 229376, 3584, 448, 56, 7] 2097664 (by decide +kernel) c1193 c1313

theorem c1315 : goal 29 536842239 9 18 8 5 3 [524296, 262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 17 8 5 3 [524296, 262145, 229376, 3584, 448, 56, 7] 1048640 (by decide +kernel) c1162 c1314

theorem c1316 : goal 29 536842239 9 19 8 5 3 [262145, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 18 8 5 3 [262145, 229376, 3584, 448, 56, 7] 524296 (by decide +kernel) c1094 c1315

theorem c1317 : goal 29 536842239 9 20 8 5 3 [229376, 3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 19 8 5 3 [229376, 3584, 448, 56, 7] 262145 (by decide +kernel) c1001 c1316

theorem c1318 : goal 29 536842239 9 21 9 6 3 [3584, 448, 56, 7] :=
  @splitRule 29 536842239 9 20 9 6 3 [3584, 448, 56, 7] 229376 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) c867 (by decide) (by decide) (by decide)) c1317

theorem c1319 : goal 29 536378880 5 12 3 2 3 [28672, 3584] :=
  @splitRule 29 536378880 5 11 3 2 3 [28672, 3584] 1572864 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p964 (by decide) (by decide) (by decide)) p965

theorem c1320 : goal 29 536379136 6 13 3 2 3 [524544, 28672, 3584] :=
  @pairRule 29 536379136 5 12 3 2 3 [524544, 28672, 3584] 8 19 (by decide) rfl c1319

theorem c1321 : goal 29 536379136 6 14 3 2 3 [28672, 3584] :=
  @splitRule 29 536379136 6 13 3 2 3 [28672, 3584] 524544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p963 (by decide) (by decide) (by decide)) c1320

theorem c1322 : goal 29 536379264 7 15 3 2 3 [28672, 3584, 448] :=
  @pairRule 29 536379264 6 14 3 2 3 [28672, 3584, 448] 7 8 (by decide) rfl c1321

theorem c1323 : goal 29 535853536 6 10 3 2 3 [8448, 1052672, 2176, 96, 28672, 448] :=
  @splitRule 29 535853536 6 9 3 2 3 [8448, 1052672, 2176, 96, 28672, 448] 6307840 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p969 (by decide) (by decide) (by decide)) p970

theorem c1324 : goal 29 535853536 6 11 3 3 3 [1052672, 2176, 96, 28672, 448] :=
  @splitRule 29 535853536 6 10 3 3 3 [1052672, 2176, 96, 28672, 448] 8448 (by decide +kernel) p968 (expand (k' := 3) (z' := 3) (w' := 3) c1323 (by decide) (by decide) (by decide))

theorem c1325 : goal 29 535853536 6 12 3 3 3 [2176, 96, 28672, 448] :=
  @splitRule 29 535853536 6 11 3 3 3 [2176, 96, 28672, 448] 1052672 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p967 (by decide) (by decide) (by decide)) c1324

theorem c1326 : goal 29 535853536 6 13 3 3 3 [96, 28672, 448] :=
  @splitRule 29 535853536 6 12 3 3 3 [96, 28672, 448] 2176 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p966 (by decide) (by decide) (by decide)) c1325

theorem c1327 : goal 29 535854560 7 14 3 3 3 [96, 28672, 3584, 448] :=
  @pairRule 29 535854560 6 13 3 3 3 [96, 28672, 3584, 448] 10 11 (by decide) rfl c1326

theorem c1328 : goal 29 536378208 7 9 3 2 3 [4194560, 10240, 2101248, 1048608, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536378208 7 8 3 2 3 [4194560, 10240, 2101248, 1048608, 524800, 96, 28672, 3584, 448] 540672 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p975 (by decide) (by decide) (by decide)) p976

theorem c1329 : goal 29 536378208 7 10 3 2 3 [10240, 2101248, 1048608, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536378208 7 9 3 2 3 [10240, 2101248, 1048608, 524800, 96, 28672, 3584, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p974 (by decide) (by decide) (by decide)) c1328

theorem c1330 : goal 29 536378208 7 11 3 3 3 [2101248, 1048608, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536378208 7 10 3 3 3 [2101248, 1048608, 524800, 96, 28672, 3584, 448] 10240 (by decide +kernel) p973 (expand (k' := 3) (z' := 3) (w' := 3) c1329 (by decide) (by decide) (by decide))

theorem c1331 : goal 29 536378208 7 12 3 3 3 [1048608, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536378208 7 11 3 3 3 [1048608, 524800, 96, 28672, 3584, 448] 2101248 (by decide +kernel) p972 c1330

theorem c1332 : goal 29 536378208 7 13 3 3 3 [524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536378208 7 12 3 3 3 [524800, 96, 28672, 3584, 448] 1048608 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p971 (by decide) (by decide) (by decide)) c1331

theorem c1333 : goal 29 535318496 6 9 4 3 3 [16640, 6307840, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 535318496 6 8 4 3 3 [16640, 6307840, 1152, 524800, 96, 3584, 448] 10487808 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p978 (by decide) (by decide) (by decide)) p979

theorem c1334 : goal 29 535318496 6 10 4 3 3 [6307840, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 535318496 6 9 4 3 3 [6307840, 1152, 524800, 96, 3584, 448] 16640 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p977 (by decide) (by decide) (by decide)) c1333

theorem c1335 : goal 29 535318496 6 11 5 4 3 [1152, 524800, 96, 3584, 448] :=
  @splitRule 29 535318496 6 10 5 4 3 [1152, 524800, 96, 3584, 448] 6307840 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p652 (by decide) (by decide) (by decide)) c1334

theorem c1336 : goal 29 535326688 7 12 5 4 3 [1152, 524800, 96, 28672, 3584, 448] :=
  @pairRule 29 535326688 6 11 5 4 3 [1152, 524800, 96, 28672, 3584, 448] 13 14 (by decide) rfl c1335

theorem c1337 : goal 29 533229536 6 9 4 3 3 [8448, 4218880, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 533229536 6 8 4 3 3 [8448, 4218880, 1152, 524800, 96, 3584, 448] 8407040 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p981 (by decide) (by decide) (by decide)) p982

theorem c1338 : goal 29 533229536 6 10 4 3 3 [4218880, 1152, 524800, 96, 3584, 448] :=
  @splitRule 29 533229536 6 9 4 3 3 [4218880, 1152, 524800, 96, 3584, 448] 8448 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p980 (by decide) (by decide) (by decide)) c1337

theorem c1339 : goal 29 533229536 6 11 5 4 3 [1152, 524800, 96, 3584, 448] :=
  @splitRule 29 533229536 6 10 5 4 3 [1152, 524800, 96, 3584, 448] 4218880 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p652 (by decide) (by decide) (by decide)) c1338

theorem c1340 : goal 29 533233632 7 11 5 4 3 [1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @pinRule 29 533233632 6 11 5 4 3 [1052672, 1152, 524800, 96, 28672, 3584, 448] 12 rfl c1339

theorem c1341 : goal 29 536379008 6 10 4 3 3 [3145728, 1052672, 1152, 524800, 28672, 3584] :=
  @splitRule 29 536379008 6 9 4 3 3 [3145728, 1052672, 1152, 524800, 28672, 3584] 12584960 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p983 (by decide) (by decide) (by decide)) p984

theorem c1342 : goal 29 536379072 7 10 4 3 3 [3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @pinRule 29 536379072 6 10 4 3 3 [3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] 6 rfl c1341

theorem c1343 : goal 29 532174816 7 9 3 2 3 [288, 3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 532174816 7 8 3 2 3 [288, 3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] 8404992 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p985 (by decide) (by decide) (by decide)) p986

theorem c1344 : goal 29 536379360 7 9 4 3 3 [4204544, 288, 3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 8 4 3 3 [4204544, 288, 3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p987 (by decide) (by decide) (by decide)) p988

theorem c1345 : goal 29 536379360 7 10 5 4 3 [288, 3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 9 5 4 3 [288, 3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] 4204544 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1343 (by decide) (by decide) (by decide)) c1344

theorem c1346 : goal 29 536379360 7 11 5 4 3 [3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 10 5 4 3 [3145728, 1052672, 1152, 524800, 96, 28672, 3584, 448] 288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1342 (by decide) (by decide) (by decide)) c1345

theorem c1347 : goal 29 536379360 7 12 5 4 3 [1052672, 1152, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 11 5 4 3 [1052672, 1152, 524800, 96, 28672, 3584, 448] 3145728 (by decide +kernel) c1340 c1346

theorem c1348 : goal 29 536379360 7 13 5 4 3 [1152, 524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 12 5 4 3 [1152, 524800, 96, 28672, 3584, 448] 1052672 (by decide +kernel) c1336 c1347

theorem c1349 : goal 29 536379360 7 14 5 4 3 [524800, 96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 13 5 4 3 [524800, 96, 28672, 3584, 448] 1152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1332 (by decide) (by decide) (by decide)) c1348

theorem c1350 : goal 29 536379360 7 15 5 4 3 [96, 28672, 3584, 448] :=
  @splitRule 29 536379360 7 14 5 4 3 [96, 28672, 3584, 448] 524800 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1327 (by decide) (by decide) (by decide)) c1349

theorem c1351 : goal 29 536379360 7 16 5 4 3 [28672, 3584, 448] :=
  @splitRule 29 536379360 7 15 5 4 3 [28672, 3584, 448] 96 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1322 (by decide) (by decide) (by decide)) c1350

theorem c1352 : goal 29 536379376 8 17 5 4 3 [28672, 3584, 448, 56] :=
  @pairRule 29 536379376 7 16 5 4 3 [28672, 3584, 448, 56] 4 5 (by decide) rfl c1351

theorem c1353 : goal 29 535853116 6 10 3 2 3 [8224, 1052672, 2064, 12, 28672, 56] :=
  @splitRule 29 535853116 6 9 3 2 3 [8224, 1052672, 2064, 12, 28672, 56] 6307840 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p992 (by decide) (by decide) (by decide)) p993

theorem c1354 : goal 29 535853116 6 11 3 3 3 [1052672, 2064, 12, 28672, 56] :=
  @splitRule 29 535853116 6 10 3 3 3 [1052672, 2064, 12, 28672, 56] 8224 (by decide +kernel) p991 (expand (k' := 3) (z' := 3) (w' := 3) c1353 (by decide) (by decide) (by decide))

theorem c1355 : goal 29 535853116 6 12 3 3 3 [2064, 12, 28672, 56] :=
  @splitRule 29 535853116 6 11 3 3 3 [2064, 12, 28672, 56] 1052672 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p990 (by decide) (by decide) (by decide)) c1354

theorem c1356 : goal 29 535853116 6 13 3 3 3 [12, 28672, 56] :=
  @splitRule 29 535853116 6 12 3 3 3 [12, 28672, 56] 2064 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p989 (by decide) (by decide) (by decide)) c1355

theorem c1357 : goal 29 535854140 7 14 3 3 3 [12, 28672, 3584, 56] :=
  @pairRule 29 535854140 6 13 3 3 3 [12, 28672, 3584, 56] 10 11 (by decide) rfl c1356

theorem c1358 : goal 29 535853868 7 9 3 2 3 [4194308, 8448, 2101248, 1048608, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535853868 7 8 3 2 3 [4194308, 8448, 2101248, 1048608, 768, 12, 28672, 3584, 56] 18432 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p998 (by decide) (by decide) (by decide)) p999

theorem c1359 : goal 29 535853868 7 10 3 2 3 [8448, 2101248, 1048608, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535853868 7 9 3 2 3 [8448, 2101248, 1048608, 768, 12, 28672, 3584, 56] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p997 (by decide) (by decide) (by decide)) c1358

theorem c1360 : goal 29 535853868 7 11 3 3 3 [2101248, 1048608, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535853868 7 10 3 3 3 [2101248, 1048608, 768, 12, 28672, 3584, 56] 8448 (by decide +kernel) p996 (expand (k' := 3) (z' := 3) (w' := 3) c1359 (by decide) (by decide) (by decide))

theorem c1361 : goal 29 535853868 7 12 3 3 3 [1048608, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535853868 7 11 3 3 3 [1048608, 768, 12, 28672, 3584, 56] 2101248 (by decide +kernel) p995 c1360

theorem c1362 : goal 29 535853868 7 13 3 3 3 [768, 12, 28672, 3584, 56] :=
  @splitRule 29 535853868 7 12 3 3 3 [768, 12, 28672, 3584, 56] 1048608 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p994 (by decide) (by decide) (by decide)) c1361

theorem c1363 : goal 29 534794044 6 9 4 3 3 [16416, 6307840, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 534794044 6 8 4 3 3 [16416, 6307840, 1040, 768, 12, 3584, 56] 10487808 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1001 (by decide) (by decide) (by decide)) p1002

theorem c1364 : goal 29 534794044 6 10 4 3 3 [6307840, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 534794044 6 9 4 3 3 [6307840, 1040, 768, 12, 3584, 56] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1000 (by decide) (by decide) (by decide)) c1363

theorem c1365 : goal 29 534794044 6 11 5 4 3 [1040, 768, 12, 3584, 56] :=
  @splitRule 29 534794044 6 10 5 4 3 [1040, 768, 12, 3584, 56] 6307840 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p675 (by decide) (by decide) (by decide)) c1364

theorem c1366 : goal 29 534802236 7 12 5 4 3 [1040, 768, 12, 28672, 3584, 56] :=
  @pairRule 29 534802236 6 11 5 4 3 [1040, 768, 12, 28672, 3584, 56] 13 14 (by decide) rfl c1365

theorem c1367 : goal 29 532705084 6 9 4 3 3 [8224, 4218880, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 532705084 6 8 4 3 3 [8224, 4218880, 1040, 768, 12, 3584, 56] 8407040 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1004 (by decide) (by decide) (by decide)) p1005

theorem c1368 : goal 29 532705084 6 10 4 3 3 [4218880, 1040, 768, 12, 3584, 56] :=
  @splitRule 29 532705084 6 9 4 3 3 [4218880, 1040, 768, 12, 3584, 56] 8224 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1003 (by decide) (by decide) (by decide)) c1367

theorem c1369 : goal 29 532705084 6 11 5 4 3 [1040, 768, 12, 3584, 56] :=
  @splitRule 29 532705084 6 10 5 4 3 [1040, 768, 12, 3584, 56] 4218880 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p675 (by decide) (by decide) (by decide)) c1368

theorem c1370 : goal 29 532709180 7 11 5 4 3 [1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @pinRule 29 532709180 6 11 5 4 3 [1052672, 1040, 768, 12, 28672, 3584, 56] 12 rfl c1369

theorem c1371 : goal 29 535852092 6 10 4 3 3 [3145728, 1052672, 1040, 12, 28672, 56] :=
  @splitRule 29 535852092 6 9 4 3 3 [3145728, 1052672, 1040, 12, 28672, 56] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1006 (by decide) (by decide) (by decide)) p1007

theorem c1372 : goal 29 535852604 7 10 4 3 3 [3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @pinRule 29 535852604 6 10 4 3 3 [3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] 9 rfl c1371

theorem c1373 : goal 29 531652380 7 9 3 2 3 [2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 531652380 7 8 3 2 3 [2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] 8404992 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1008 (by decide) (by decide) (by decide)) p1009

theorem c1374 : goal 29 535854908 7 8 3 2 3 [25165828, 4202528, 2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 7 3 2 3 [25165828, 4202528, 2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] 16392 (by decide +kernel) p1011 (expand (k' := 3) (z' := 2) (w' := 3) p1012 (by decide) (by decide) (by decide))

theorem c1375 : goal 29 535854908 7 9 4 3 3 [4202528, 2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 8 4 3 3 [4202528, 2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] 25165828 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1010 (by decide) (by decide) (by decide)) c1374

theorem c1376 : goal 29 535854908 7 10 5 4 3 [2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 9 5 4 3 [2304, 3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] 4202528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1373 (by decide) (by decide) (by decide)) c1375

theorem c1377 : goal 29 535854908 7 11 5 4 3 [3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 10 5 4 3 [3145728, 1052672, 1040, 768, 12, 28672, 3584, 56] 2304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1372 (by decide) (by decide) (by decide)) c1376

theorem c1378 : goal 29 535854908 7 12 5 4 3 [1052672, 1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 11 5 4 3 [1052672, 1040, 768, 12, 28672, 3584, 56] 3145728 (by decide +kernel) c1370 c1377

theorem c1379 : goal 29 535854908 7 13 5 4 3 [1040, 768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 12 5 4 3 [1040, 768, 12, 28672, 3584, 56] 1052672 (by decide +kernel) c1366 c1378

theorem c1380 : goal 29 535854908 7 14 5 4 3 [768, 12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 13 5 4 3 [768, 12, 28672, 3584, 56] 1040 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1362 (by decide) (by decide) (by decide)) c1379

theorem c1381 : goal 29 535854908 7 15 5 4 3 [12, 28672, 3584, 56] :=
  @splitRule 29 535854908 7 14 5 4 3 [12, 28672, 3584, 56] 768 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1357 (by decide) (by decide) (by decide)) c1380

theorem c1382 : goal 29 535855036 8 16 5 4 3 [12, 28672, 3584, 448, 56] :=
  @pairRule 29 535855036 7 15 5 4 3 [12, 28672, 3584, 448, 56] 7 8 (by decide) rfl c1381

theorem c1383 : goal 29 535329132 7 9 3 2 3 [4196352, 8448, 2101248, 2080, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329132 7 8 3 2 3 [4196352, 8448, 2101248, 2080, 524352, 12, 28672, 448, 56] 540672 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1017 (by decide) (by decide) (by decide)) p1018

theorem c1384 : goal 29 535329132 7 10 3 2 3 [8448, 2101248, 2080, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329132 7 9 3 2 3 [8448, 2101248, 2080, 524352, 12, 28672, 448, 56] 4196352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1016 (by decide) (by decide) (by decide)) c1383

theorem c1385 : goal 29 535329132 7 11 3 3 3 [2101248, 2080, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329132 7 10 3 3 3 [2101248, 2080, 524352, 12, 28672, 448, 56] 8448 (by decide +kernel) p1015 (expand (k' := 3) (z' := 3) (w' := 3) c1384 (by decide) (by decide) (by decide))

theorem c1386 : goal 29 535329132 7 12 3 3 3 [2080, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329132 7 11 3 3 3 [2080, 524352, 12, 28672, 448, 56] 2101248 (by decide +kernel) p1014 c1385

theorem c1387 : goal 29 535329132 7 13 3 3 3 [524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329132 7 12 3 3 3 [524352, 12, 28672, 448, 56] 2080 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1013 (by decide) (by decide) (by decide)) c1386

theorem c1388 : goal 29 535314940 6 9 4 3 3 [16416, 6307840, 144, 524352, 12, 448, 56] :=
  @splitRule 29 535314940 6 8 4 3 3 [16416, 6307840, 144, 524352, 12, 448, 56] 10486016 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1020 (by decide) (by decide) (by decide)) p1021

theorem c1389 : goal 29 535314940 6 10 4 3 3 [6307840, 144, 524352, 12, 448, 56] :=
  @splitRule 29 535314940 6 9 4 3 3 [6307840, 144, 524352, 12, 448, 56] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1019 (by decide) (by decide) (by decide)) c1388

theorem c1390 : goal 29 535314940 6 11 5 4 3 [144, 524352, 12, 448, 56] :=
  @splitRule 29 535314940 6 10 5 4 3 [144, 524352, 12, 448, 56] 6307840 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p264 (by decide) (by decide) (by decide)) c1389

theorem c1391 : goal 29 535323132 7 12 5 4 3 [144, 524352, 12, 28672, 448, 56] :=
  @pairRule 29 535323132 6 11 5 4 3 [144, 524352, 12, 28672, 448, 56] 13 14 (by decide) rfl c1390

theorem c1392 : goal 29 533225980 6 9 4 3 3 [8224, 4218880, 144, 524352, 12, 448, 56] :=
  @splitRule 29 533225980 6 8 4 3 3 [8224, 4218880, 144, 524352, 12, 448, 56] 8405248 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1023 (by decide) (by decide) (by decide)) p1024

theorem c1393 : goal 29 533225980 6 10 4 3 3 [4218880, 144, 524352, 12, 448, 56] :=
  @splitRule 29 533225980 6 9 4 3 3 [4218880, 144, 524352, 12, 448, 56] 8224 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1022 (by decide) (by decide) (by decide)) c1392

theorem c1394 : goal 29 533225980 6 11 5 4 3 [144, 524352, 12, 448, 56] :=
  @splitRule 29 533225980 6 10 5 4 3 [144, 524352, 12, 448, 56] 4218880 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p264 (by decide) (by decide) (by decide)) c1393

theorem c1395 : goal 29 533230076 7 11 5 4 3 [6144, 144, 524352, 12, 28672, 448, 56] :=
  @pinRule 29 533230076 6 11 5 4 3 [6144, 144, 524352, 12, 28672, 448, 56] 12 rfl c1394

theorem c1396 : goal 29 535329232 6 10 4 3 3 [2099200, 6144, 144, 524352, 28672, 448] :=
  @splitRule 29 535329232 6 9 4 3 3 [2099200, 6144, 144, 524352, 28672, 448] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1025 (by decide) (by decide) (by decide)) p1026

theorem c1397 : goal 29 535329240 7 10 4 3 3 [2099200, 6144, 144, 524352, 12, 28672, 448, 56] :=
  @pinRule 29 535329240 6 10 4 3 3 [2099200, 6144, 144, 524352, 12, 28672, 448, 56] 3 rfl c1396

theorem c1398 : goal 29 531126524 7 9 3 2 3 [36, 2099200, 6144, 144, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 531126524 7 8 3 2 3 [36, 2099200, 6144, 144, 524352, 12, 28672, 448, 56] 8404992 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1027 (by decide) (by decide) (by decide)) p1028

theorem c1399 : goal 29 535329276 7 9 4 3 3 [4202752, 36, 2099200, 6144, 144, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329276 7 8 4 3 3 [4202752, 36, 2099200, 6144, 144, 524352, 12, 28672, 448, 56] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1029 (by decide) (by decide) (by decide)) p1030

theorem c1400 : goal 29 535329276 7 10 5 4 3 [36, 2099200, 6144, 144, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329276 7 9 5 4 3 [36, 2099200, 6144, 144, 524352, 12, 28672, 448, 56] 4202752 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1398 (by decide) (by decide) (by decide)) c1399

theorem c1401 : goal 29 535329276 7 11 5 4 3 [2099200, 6144, 144, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329276 7 10 5 4 3 [2099200, 6144, 144, 524352, 12, 28672, 448, 56] 36 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1397 (by decide) (by decide) (by decide)) c1400

theorem c1402 : goal 29 535329276 7 12 5 4 3 [6144, 144, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329276 7 11 5 4 3 [6144, 144, 524352, 12, 28672, 448, 56] 2099200 (by decide +kernel) c1395 c1401

theorem c1403 : goal 29 535329276 7 13 5 4 3 [144, 524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329276 7 12 5 4 3 [144, 524352, 12, 28672, 448, 56] 6144 (by decide +kernel) c1391 c1402

theorem c1404 : goal 29 535329276 7 14 5 4 3 [524352, 12, 28672, 448, 56] :=
  @splitRule 29 535329276 7 13 5 4 3 [524352, 12, 28672, 448, 56] 144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1387 (by decide) (by decide) (by decide)) c1403

theorem c1405 : goal 29 535330300 8 15 5 4 3 [524352, 12, 28672, 3584, 448, 56] :=
  @pairRule 29 535330300 7 14 5 4 3 [524352, 12, 28672, 3584, 448, 56] 10 11 (by decide) rfl c1404

theorem c1406 : goal 29 534269804 7 9 3 2 3 [4194336, 1280, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269804 7 8 3 2 3 [4194336, 1280, 16388, 1049088, 524352, 12, 3584, 448, 56] 526336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1033 (by decide) (by decide) (by decide)) p1034

theorem c1407 : goal 29 534269804 7 10 3 2 3 [1280, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269804 7 9 3 2 3 [1280, 16388, 1049088, 524352, 12, 3584, 448, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1032 (by decide) (by decide) (by decide)) c1406

theorem c1408 : goal 29 534269804 7 11 3 3 3 [16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269804 7 10 3 3 3 [16388, 1049088, 524352, 12, 3584, 448, 56] 1280 (by decide +kernel) p1031 (expand (k' := 3) (z' := 3) (w' := 3) c1407 (by decide) (by decide) (by decide))

theorem c1409 : goal 29 534252540 7 10 4 3 3 [144, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @pinRule 29 534252540 6 10 4 3 3 [144, 16388, 1049088, 524352, 12, 3584, 448, 56] 2 rfl c957

theorem c1410 : goal 29 533220604 6 9 3 2 3 [17408, 144, 16388, 524352, 12, 448, 56] :=
  @splitRule 29 533220604 6 8 3 2 3 [17408, 144, 16388, 524352, 12, 448, 56] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1035 (by decide) (by decide) (by decide)) p1036

theorem c1411 : goal 29 533221116 7 9 3 2 3 [17408, 144, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @pinRule 29 533221116 6 9 3 2 3 [17408, 144, 16388, 1049088, 524352, 12, 3584, 448, 56] 9 rfl c1410

theorem c1412 : goal 29 534269948 7 9 3 2 3 [1048832, 17408, 144, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269948 7 8 3 2 3 [1048832, 17408, 144, 16388, 1049088, 524352, 12, 3584, 448, 56] 524320 (by decide +kernel) p1037 p1038

theorem c1413 : goal 29 534269948 7 10 3 2 3 [17408, 144, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269948 7 9 3 2 3 [17408, 144, 16388, 1049088, 524352, 12, 3584, 448, 56] 1048832 (by decide +kernel) c1411 c1412

theorem c1414 : goal 29 534269948 7 11 4 3 3 [144, 16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269948 7 10 4 3 3 [144, 16388, 1049088, 524352, 12, 3584, 448, 56] 17408 (by decide +kernel) c1409 (expand (k' := 4) (z' := 3) (w' := 3) c1413 (by decide) (by decide) (by decide))

theorem c1415 : goal 29 534269948 7 12 4 3 3 [16388, 1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269948 7 11 4 3 3 [16388, 1049088, 524352, 12, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1408 (by decide) (by decide) (by decide)) c1414

theorem c1416 : goal 29 534269948 7 13 5 4 3 [1049088, 524352, 12, 3584, 448, 56] :=
  @splitRule 29 534269948 7 12 5 4 3 [1049088, 524352, 12, 3584, 448, 56] 16388 (by decide +kernel) c952 (expand (k' := 5) (z' := 4) (w' := 3) c1415 (by decide) (by decide) (by decide))

theorem c1417 : goal 29 534278140 8 14 5 4 3 [1049088, 524352, 12, 28672, 3584, 448, 56] :=
  @pairRule 29 534278140 7 13 5 4 3 [1049088, 524352, 12, 28672, 3584, 448, 56] 13 14 (by decide) rfl c1416

theorem c1418 : goal 29 535854976 6 9 4 3 3 [2176, 4194688, 9216, 2101248, 1049088, 28672, 3584] :=
  @splitRule 29 535854976 6 8 4 3 3 [2176, 4194688, 9216, 2101248, 1049088, 28672, 3584] 8405248 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1042 (by decide) (by decide) (by decide)) p1043

theorem c1419 : goal 29 535854976 6 10 4 3 3 [4194688, 9216, 2101248, 1049088, 28672, 3584] :=
  @splitRule 29 535854976 6 9 4 3 3 [4194688, 9216, 2101248, 1049088, 28672, 3584] 2176 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1041 (by decide) (by decide) (by decide)) c1418

theorem c1420 : goal 29 535854976 6 11 5 4 3 [9216, 2101248, 1049088, 28672, 3584] :=
  @splitRule 29 535854976 6 10 5 4 3 [9216, 2101248, 1049088, 28672, 3584] 4194688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1040 (by decide) (by decide) (by decide)) c1419

theorem c1421 : goal 29 535854976 6 12 5 4 3 [2101248, 1049088, 28672, 3584] :=
  @splitRule 29 535854976 6 11 5 4 3 [2101248, 1049088, 28672, 3584] 9216 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1039 (by decide) (by decide) (by decide)) c1420

theorem c1422 : goal 29 535855040 7 12 5 4 3 [2101248, 1049088, 524352, 28672, 3584, 448] :=
  @pinRule 29 535855040 6 12 5 4 3 [2101248, 1049088, 524352, 28672, 3584, 448] 6 rfl c1421

theorem c1423 : goal 29 536378180 7 9 3 2 3 [4194560, 10240, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536378180 7 8 3 2 3 [4194560, 10240, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 1064960 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1046 (by decide) (by decide) (by decide)) p1047

theorem c1424 : goal 29 536378180 7 10 3 2 3 [10240, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536378180 7 9 3 2 3 [10240, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1045 (by decide) (by decide) (by decide)) c1423

theorem c1425 : goal 29 536378180 7 11 3 3 3 [524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536378180 7 10 3 3 3 [524292, 2101248, 1049088, 524352, 28672, 3584, 448] 10240 (by decide +kernel) p1044 (expand (k' := 3) (z' := 3) (w' := 3) c1424 (by decide) (by decide) (by decide))

theorem c1426 : goal 29 535846848 6 9 3 2 3 [12584960, 1152, 2101248, 1049088, 28672, 3584, 448] :=
  @splitRule 29 535846848 6 8 3 2 3 [12584960, 1152, 2101248, 1049088, 28672, 3584, 448] 4194368 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1049 (by decide) (by decide) (by decide)) p1050

theorem c1427 : goal 29 535846848 6 10 4 3 3 [1152, 2101248, 1049088, 28672, 3584, 448] :=
  @splitRule 29 535846848 6 9 4 3 3 [1152, 2101248, 1049088, 28672, 3584, 448] 12584960 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1048 (by decide) (by decide) (by decide)) c1426

theorem c1428 : goal 29 536371136 7 10 4 3 3 [1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @pinRule 29 536371136 6 10 4 3 3 [1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 19 rfl c1427

theorem c1429 : goal 29 534276036 6 9 3 2 3 [8196, 1152, 524292, 1049088, 524352, 3584, 448] :=
  @splitRule 29 534276036 6 8 3 2 3 [8196, 1152, 524292, 1049088, 524352, 3584, 448] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1051 (by decide) (by decide) (by decide)) p1052

theorem c1430 : goal 29 534280132 7 9 3 2 3 [8196, 1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @pinRule 29 534280132 6 9 3 2 3 [8196, 1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 12 rfl c1429

theorem c1431 : goal 29 536379332 7 9 3 2 3 [2099200, 8196, 1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379332 7 8 3 2 3 [2099200, 8196, 1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 1048832 (by decide +kernel) p1053 p1054

theorem c1432 : goal 29 536379332 7 10 3 2 3 [8196, 1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379332 7 9 3 2 3 [8196, 1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 2099200 (by decide +kernel) c1430 c1431

theorem c1433 : goal 29 536379332 7 11 4 3 3 [1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379332 7 10 4 3 3 [1152, 524292, 2101248, 1049088, 524352, 28672, 3584, 448] 8196 (by decide +kernel) c1428 (expand (k' := 4) (z' := 3) (w' := 3) c1432 (by decide) (by decide) (by decide))

theorem c1434 : goal 29 536379332 7 12 4 3 3 [524292, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379332 7 11 4 3 3 [524292, 2101248, 1049088, 524352, 28672, 3584, 448] 1152 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1425 (by decide) (by decide) (by decide)) c1433

theorem c1435 : goal 29 536379332 7 13 5 4 3 [2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379332 7 12 5 4 3 [2101248, 1049088, 524352, 28672, 3584, 448] 524292 (by decide +kernel) c1422 (expand (k' := 5) (z' := 4) (w' := 3) c1434 (by decide) (by decide) (by decide))

theorem c1436 : goal 29 536379340 8 13 5 4 3 [2101248, 1049088, 524352, 12, 28672, 3584, 448, 56] :=
  @pinRule 29 536379340 7 13 5 4 3 [2101248, 1049088, 524352, 12, 28672, 3584, 448, 56] 3 rfl c1435

theorem c1437 : goal 29 536378180 6 9 6 4 3 [4202500, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536378180 6 8 6 4 3 [4202500, 2101248, 1049088, 524352, 28672, 3584, 448] 540928 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1056 (by decide) (by decide) (by decide)) p1057

theorem c1438 : goal 29 536378180 6 10 7 5 3 [2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536378180 6 9 7 5 3 [2101248, 1049088, 524352, 28672, 3584, 448] 4202500 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p1055 (by decide) (by decide) (by decide)) c1437

theorem c1439 : goal 29 535854752 5 9 6 4 3 [1184, 2101248, 1049088, 28672, 3584] :=
  @splitRule 29 535854752 5 8 6 4 3 [1184, 2101248, 1049088, 28672, 3584] 4204544 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1058 (by decide) (by decide) (by decide)) p1059

theorem c1440 : goal 29 535854816 6 9 6 4 3 [1184, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @pinRule 29 535854816 5 9 6 4 3 [1184, 2101248, 1049088, 524352, 28672, 3584, 448] 6 rfl c1439

theorem c1441 : goal 29 536379364 6 8 5 2 3 [2099232, 524548, 1184, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379364 6 7 5 2 3 [2099232, 524548, 1184, 2101248, 1049088, 524352, 28672, 3584, 448] 9220 (by decide +kernel) p1061 p1062

theorem c1442 : goal 29 536379364 6 9 6 3 3 [524548, 1184, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379364 6 8 6 3 3 [524548, 1184, 2101248, 1049088, 524352, 28672, 3584, 448] 2099232 (by decide +kernel) p1060 c1441

theorem c1443 : goal 29 536379364 6 10 7 4 3 [1184, 2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379364 6 9 7 4 3 [1184, 2101248, 1049088, 524352, 28672, 3584, 448] 524548 (by decide +kernel) c1440 c1442

theorem c1444 : goal 29 536379364 6 11 8 5 3 [2101248, 1049088, 524352, 28672, 3584, 448] :=
  @splitRule 29 536379364 6 10 8 5 3 [2101248, 1049088, 524352, 28672, 3584, 448] 1184 (by decide +kernel) c1438 c1443

theorem c1445 : goal 29 536379372 7 12 8 5 3 [2101248, 1049088, 524352, 12, 28672, 3584, 448] :=
  @pairRule 29 536379372 6 11 8 5 3 [2101248, 1049088, 524352, 12, 28672, 3584, 448] 3 2 (by decide) rfl c1444

theorem c1446 : goal 29 536379388 8 13 8 5 3 [48, 2101248, 1049088, 524352, 12, 28672, 3584, 448, 56] :=
  @pairRule 29 536379388 7 12 8 5 3 [48, 2101248, 1049088, 524352, 12, 28672, 3584, 448, 56] 4 5 (by decide) rfl c1445

theorem c1447 : goal 29 536379388 8 14 8 5 3 [2101248, 1049088, 524352, 12, 28672, 3584, 448, 56] :=
  @splitRule 29 536379388 8 13 8 5 3 [2101248, 1049088, 524352, 12, 28672, 3584, 448, 56] 48 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1436 (by decide) (by decide) (by decide)) c1446

theorem c1448 : goal 29 536379388 8 15 8 5 3 [1049088, 524352, 12, 28672, 3584, 448, 56] :=
  @splitRule 29 536379388 8 14 8 5 3 [1049088, 524352, 12, 28672, 3584, 448, 56] 2101248 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1417 (by decide) (by decide) (by decide)) c1447

theorem c1449 : goal 29 536379388 8 16 8 5 3 [524352, 12, 28672, 3584, 448, 56] :=
  @splitRule 29 536379388 8 15 8 5 3 [524352, 12, 28672, 3584, 448, 56] 1049088 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1405 (by decide) (by decide) (by decide)) c1448

theorem c1450 : goal 29 536379388 8 17 8 5 3 [12, 28672, 3584, 448, 56] :=
  @splitRule 29 536379388 8 16 8 5 3 [12, 28672, 3584, 448, 56] 524352 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1382 (by decide) (by decide) (by decide)) c1449

theorem c1451 : goal 29 536379388 8 18 8 5 3 [28672, 3584, 448, 56] :=
  @splitRule 29 536379388 8 17 8 5 3 [28672, 3584, 448, 56] 12 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1352 (by decide) (by decide) (by decide)) c1450

theorem c1452 : goal 29 536379390 9 19 8 5 3 [28672, 3584, 448, 56, 7] :=
  @pairRule 29 536379390 8 18 8 5 3 [28672, 3584, 448, 56, 7] 1 2 (by decide) rfl c1451

theorem c1453 : goal 29 536115207 6 10 3 2 3 [8196, 1052672, 2050, 262145, 28672, 7] :=
  @splitRule 29 536115207 6 9 3 2 3 [8196, 1052672, 2050, 262145, 28672, 7] 6307840 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1066 (by decide) (by decide) (by decide)) p1067

theorem c1454 : goal 29 536115207 6 11 3 3 3 [1052672, 2050, 262145, 28672, 7] :=
  @splitRule 29 536115207 6 10 3 3 3 [1052672, 2050, 262145, 28672, 7] 8196 (by decide +kernel) p1065 (expand (k' := 3) (z' := 3) (w' := 3) c1453 (by decide) (by decide) (by decide))

theorem c1455 : goal 29 536115207 6 12 3 3 3 [2050, 262145, 28672, 7] :=
  @splitRule 29 536115207 6 11 3 3 3 [2050, 262145, 28672, 7] 1052672 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1064 (by decide) (by decide) (by decide)) c1454

theorem c1456 : goal 29 536115207 6 13 3 3 3 [262145, 28672, 7] :=
  @splitRule 29 536115207 6 12 3 3 3 [262145, 28672, 7] 2050 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1063 (by decide) (by decide) (by decide)) c1455

theorem c1457 : goal 29 536116231 7 14 3 3 3 [262145, 28672, 3584, 7] :=
  @pairRule 29 536116231 6 13 3 3 3 [262145, 28672, 3584, 7] 10 11 (by decide) rfl c1456

theorem c1458 : goal 29 536115973 7 9 3 2 3 [4456448, 8448, 2101248, 1048580, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536115973 7 8 3 2 3 [4456448, 8448, 2101248, 1048580, 768, 262145, 28672, 3584, 7] 18432 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1072 (by decide) (by decide) (by decide)) p1073

theorem c1459 : goal 29 536115973 7 10 3 2 3 [8448, 2101248, 1048580, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536115973 7 9 3 2 3 [8448, 2101248, 1048580, 768, 262145, 28672, 3584, 7] 4456448 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1071 (by decide) (by decide) (by decide)) c1458

theorem c1460 : goal 29 536115973 7 11 3 3 3 [2101248, 1048580, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536115973 7 10 3 3 3 [2101248, 1048580, 768, 262145, 28672, 3584, 7] 8448 (by decide +kernel) p1070 (expand (k' := 3) (z' := 3) (w' := 3) c1459 (by decide) (by decide) (by decide))

theorem c1461 : goal 29 536115973 7 12 3 3 3 [1048580, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536115973 7 11 3 3 3 [1048580, 768, 262145, 28672, 3584, 7] 2101248 (by decide +kernel) p1069 c1460

theorem c1462 : goal 29 536115973 7 13 3 3 3 [768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536115973 7 12 3 3 3 [768, 262145, 28672, 3584, 7] 1048580 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1068 (by decide) (by decide) (by decide)) c1461

theorem c1463 : goal 29 535056135 6 9 4 3 3 [16388, 6307840, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 535056135 6 8 4 3 3 [16388, 6307840, 1026, 768, 262145, 3584, 7] 10487808 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1075 (by decide) (by decide) (by decide)) p1076

theorem c1464 : goal 29 535056135 6 10 4 3 3 [6307840, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 535056135 6 9 4 3 3 [6307840, 1026, 768, 262145, 3584, 7] 16388 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1074 (by decide) (by decide) (by decide)) c1463

theorem c1465 : goal 29 535056135 6 11 5 4 3 [1026, 768, 262145, 3584, 7] :=
  @splitRule 29 535056135 6 10 5 4 3 [1026, 768, 262145, 3584, 7] 6307840 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p750 (by decide) (by decide) (by decide)) c1464

theorem c1466 : goal 29 535064327 7 12 5 4 3 [1026, 768, 262145, 28672, 3584, 7] :=
  @pairRule 29 535064327 6 11 5 4 3 [1026, 768, 262145, 28672, 3584, 7] 13 14 (by decide) rfl c1465

theorem c1467 : goal 29 532967175 6 9 4 3 3 [8196, 4218880, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 532967175 6 8 4 3 3 [8196, 4218880, 1026, 768, 262145, 3584, 7] 8407040 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1078 (by decide) (by decide) (by decide)) p1079

theorem c1468 : goal 29 532967175 6 10 4 3 3 [4218880, 1026, 768, 262145, 3584, 7] :=
  @splitRule 29 532967175 6 9 4 3 3 [4218880, 1026, 768, 262145, 3584, 7] 8196 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1077 (by decide) (by decide) (by decide)) c1467

theorem c1469 : goal 29 532967175 6 11 5 4 3 [1026, 768, 262145, 3584, 7] :=
  @splitRule 29 532967175 6 10 5 4 3 [1026, 768, 262145, 3584, 7] 4218880 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p750 (by decide) (by decide) (by decide)) c1468

theorem c1470 : goal 29 532971271 7 11 5 4 3 [1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @pinRule 29 532971271 6 11 5 4 3 [1052672, 1026, 768, 262145, 28672, 3584, 7] 12 rfl c1469

theorem c1471 : goal 29 536114183 6 10 4 3 3 [3145728, 1052672, 1026, 262145, 28672, 7] :=
  @splitRule 29 536114183 6 9 4 3 3 [3145728, 1052672, 1026, 262145, 28672, 7] 12582916 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1080 (by decide) (by decide) (by decide)) p1081

theorem c1472 : goal 29 536114695 7 10 4 3 3 [3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @pinRule 29 536114695 6 10 4 3 3 [3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] 9 rfl c1471

theorem c1473 : goal 29 531914499 7 9 3 2 3 [2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 531914499 7 8 3 2 3 [2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] 8404992 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1082 (by decide) (by decide) (by decide)) p1083

theorem c1474 : goal 29 536116999 7 8 3 2 3 [25427968, 4202500, 2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 7 3 2 3 [25427968, 4202500, 2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] 16385 (by decide +kernel) p1085 (expand (k' := 3) (z' := 2) (w' := 3) p1086 (by decide) (by decide) (by decide))

theorem c1475 : goal 29 536116999 7 9 4 3 3 [4202500, 2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 8 4 3 3 [4202500, 2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] 25427968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1084 (by decide) (by decide) (by decide)) c1474

theorem c1476 : goal 29 536116999 7 10 5 4 3 [2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 9 5 4 3 [2304, 3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] 4202500 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1473 (by decide) (by decide) (by decide)) c1475

theorem c1477 : goal 29 536116999 7 11 5 4 3 [3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 10 5 4 3 [3145728, 1052672, 1026, 768, 262145, 28672, 3584, 7] 2304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1472 (by decide) (by decide) (by decide)) c1476

theorem c1478 : goal 29 536116999 7 12 5 4 3 [1052672, 1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 11 5 4 3 [1052672, 1026, 768, 262145, 28672, 3584, 7] 3145728 (by decide +kernel) c1470 c1477

theorem c1479 : goal 29 536116999 7 13 5 4 3 [1026, 768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 12 5 4 3 [1026, 768, 262145, 28672, 3584, 7] 1052672 (by decide +kernel) c1466 c1478

theorem c1480 : goal 29 536116999 7 14 5 4 3 [768, 262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 13 5 4 3 [768, 262145, 28672, 3584, 7] 1026 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1462 (by decide) (by decide) (by decide)) c1479

theorem c1481 : goal 29 536116999 7 15 5 4 3 [262145, 28672, 3584, 7] :=
  @splitRule 29 536116999 7 14 5 4 3 [262145, 28672, 3584, 7] 768 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1457 (by decide) (by decide) (by decide)) c1480

theorem c1482 : goal 29 536117127 8 16 5 4 3 [262145, 28672, 3584, 448, 7] :=
  @pairRule 29 536117127 7 15 5 4 3 [262145, 28672, 3584, 448, 7] 7 8 (by decide) rfl c1481

theorem c1483 : goal 29 535066981 7 9 3 2 3 [4196352, 8448, 2101248, 2052, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535066981 7 8 3 2 3 [4196352, 8448, 2101248, 2052, 96, 262145, 28672, 448, 7] 16416 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1091 (by decide) (by decide) (by decide)) p1092

theorem c1484 : goal 29 535066981 7 10 3 2 3 [8448, 2101248, 2052, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535066981 7 9 3 2 3 [8448, 2101248, 2052, 96, 262145, 28672, 448, 7] 4196352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1090 (by decide) (by decide) (by decide)) c1483

theorem c1485 : goal 29 535066981 7 11 3 3 3 [2101248, 2052, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535066981 7 10 3 3 3 [2101248, 2052, 96, 262145, 28672, 448, 7] 8448 (by decide +kernel) p1089 (expand (k' := 3) (z' := 3) (w' := 3) c1484 (by decide) (by decide) (by decide))

theorem c1486 : goal 29 535066981 7 12 3 3 3 [2052, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535066981 7 11 3 3 3 [2052, 96, 262145, 28672, 448, 7] 2101248 (by decide +kernel) p1088 c1485

theorem c1487 : goal 29 535066981 7 13 3 3 3 [96, 262145, 28672, 448, 7] :=
  @splitRule 29 535066981 7 12 3 3 3 [96, 262145, 28672, 448, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1087 (by decide) (by decide) (by decide)) c1486

theorem c1488 : goal 29 535052775 6 9 4 3 3 [16388, 6307840, 130, 96, 262145, 448, 7] :=
  @splitRule 29 535052775 6 8 4 3 3 [16388, 6307840, 130, 96, 262145, 448, 7] 10486016 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1094 (by decide) (by decide) (by decide)) p1095

theorem c1489 : goal 29 535052775 6 10 4 3 3 [6307840, 130, 96, 262145, 448, 7] :=
  @splitRule 29 535052775 6 9 4 3 3 [6307840, 130, 96, 262145, 448, 7] 16388 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1093 (by decide) (by decide) (by decide)) c1488

theorem c1490 : goal 29 535052775 6 11 5 4 3 [130, 96, 262145, 448, 7] :=
  @splitRule 29 535052775 6 10 5 4 3 [130, 96, 262145, 448, 7] 6307840 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p348 (by decide) (by decide) (by decide)) c1489

theorem c1491 : goal 29 535060967 7 12 5 4 3 [130, 96, 262145, 28672, 448, 7] :=
  @pairRule 29 535060967 6 11 5 4 3 [130, 96, 262145, 28672, 448, 7] 13 14 (by decide) rfl c1490

theorem c1492 : goal 29 532963815 6 9 4 3 3 [8196, 4218880, 130, 96, 262145, 448, 7] :=
  @splitRule 29 532963815 6 8 4 3 3 [8196, 4218880, 130, 96, 262145, 448, 7] 8405248 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1097 (by decide) (by decide) (by decide)) p1098

theorem c1493 : goal 29 532963815 6 10 4 3 3 [4218880, 130, 96, 262145, 448, 7] :=
  @splitRule 29 532963815 6 9 4 3 3 [4218880, 130, 96, 262145, 448, 7] 8196 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1096 (by decide) (by decide) (by decide)) c1492

theorem c1494 : goal 29 532963815 6 11 5 4 3 [130, 96, 262145, 448, 7] :=
  @splitRule 29 532963815 6 10 5 4 3 [130, 96, 262145, 448, 7] 4218880 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p348 (by decide) (by decide) (by decide)) c1493

theorem c1495 : goal 29 532967911 7 11 5 4 3 [6144, 130, 96, 262145, 28672, 448, 7] :=
  @pinRule 29 532967911 6 11 5 4 3 [6144, 130, 96, 262145, 28672, 448, 7] 12 rfl c1494

theorem c1496 : goal 29 534804962 6 10 4 3 3 [2099200, 6144, 130, 96, 28672, 448] :=
  @splitRule 29 534804962 6 9 4 3 3 [2099200, 6144, 130, 96, 28672, 448] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1099 (by decide) (by decide) (by decide)) p1100

theorem c1497 : goal 29 534804963 7 10 4 3 3 [2099200, 6144, 130, 96, 262145, 28672, 448, 7] :=
  @pinRule 29 534804963 6 10 4 3 3 [2099200, 6144, 130, 96, 262145, 28672, 448, 7] 0 rfl c1496

theorem c1498 : goal 29 530864359 7 9 3 2 3 [262148, 2099200, 6144, 130, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 530864359 7 8 3 2 3 [262148, 2099200, 6144, 130, 96, 262145, 28672, 448, 7] 8404992 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1101 (by decide) (by decide) (by decide)) p1102

theorem c1499 : goal 29 535067111 7 9 4 3 3 [4202752, 262148, 2099200, 6144, 130, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535067111 7 8 4 3 3 [4202752, 262148, 2099200, 6144, 130, 96, 262145, 28672, 448, 7] 25165856 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1103 (by decide) (by decide) (by decide)) p1104

theorem c1500 : goal 29 535067111 7 10 5 4 3 [262148, 2099200, 6144, 130, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535067111 7 9 5 4 3 [262148, 2099200, 6144, 130, 96, 262145, 28672, 448, 7] 4202752 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1498 (by decide) (by decide) (by decide)) c1499

theorem c1501 : goal 29 535067111 7 11 5 4 3 [2099200, 6144, 130, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535067111 7 10 5 4 3 [2099200, 6144, 130, 96, 262145, 28672, 448, 7] 262148 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1497 (by decide) (by decide) (by decide)) c1500

theorem c1502 : goal 29 535067111 7 12 5 4 3 [6144, 130, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535067111 7 11 5 4 3 [6144, 130, 96, 262145, 28672, 448, 7] 2099200 (by decide +kernel) c1495 c1501

theorem c1503 : goal 29 535067111 7 13 5 4 3 [130, 96, 262145, 28672, 448, 7] :=
  @splitRule 29 535067111 7 12 5 4 3 [130, 96, 262145, 28672, 448, 7] 6144 (by decide +kernel) c1491 c1502

theorem c1504 : goal 29 535067111 7 14 5 4 3 [96, 262145, 28672, 448, 7] :=
  @splitRule 29 535067111 7 13 5 4 3 [96, 262145, 28672, 448, 7] 130 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1487 (by decide) (by decide) (by decide)) c1503

theorem c1505 : goal 29 535068135 8 15 5 4 3 [96, 262145, 28672, 3584, 448, 7] :=
  @pairRule 29 535068135 7 14 5 4 3 [96, 262145, 28672, 3584, 448, 7] 10 11 (by decide) rfl c1504

theorem c1506 : goal 29 534007653 7 9 3 2 3 [4194308, 1280, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007653 7 8 3 2 3 [4194308, 1280, 278528, 1049088, 96, 262145, 3584, 448, 7] 2080 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1107 (by decide) (by decide) (by decide)) p1108

theorem c1507 : goal 29 534007653 7 10 3 2 3 [1280, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007653 7 9 3 2 3 [1280, 278528, 1049088, 96, 262145, 3584, 448, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1106 (by decide) (by decide) (by decide)) c1506

theorem c1508 : goal 29 534007653 7 11 3 3 3 [278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007653 7 10 3 3 3 [278528, 1049088, 96, 262145, 3584, 448, 7] 1280 (by decide +kernel) p1105 (expand (k' := 3) (z' := 3) (w' := 3) c1507 (by decide) (by decide) (by decide))

theorem c1509 : goal 29 533990375 7 10 4 3 3 [130, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @pinRule 29 533990375 6 10 4 3 3 [130, 278528, 1049088, 96, 262145, 3584, 448, 7] 18 rfl c1057

theorem c1510 : goal 29 532958439 6 9 3 2 3 [17408, 130, 278528, 96, 262145, 448, 7] :=
  @splitRule 29 532958439 6 8 3 2 3 [17408, 130, 278528, 96, 262145, 448, 7] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1109 (by decide) (by decide) (by decide)) p1110

theorem c1511 : goal 29 532958951 7 9 3 2 3 [17408, 130, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @pinRule 29 532958951 6 9 3 2 3 [17408, 130, 278528, 1049088, 96, 262145, 3584, 448, 7] 9 rfl c1510

theorem c1512 : goal 29 534007783 7 9 3 2 3 [1048832, 17408, 130, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007783 7 8 3 2 3 [1048832, 17408, 130, 278528, 1049088, 96, 262145, 3584, 448, 7] 36 (by decide +kernel) p1111 p1112

theorem c1513 : goal 29 534007783 7 10 3 2 3 [17408, 130, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007783 7 9 3 2 3 [17408, 130, 278528, 1049088, 96, 262145, 3584, 448, 7] 1048832 (by decide +kernel) c1511 c1512

theorem c1514 : goal 29 534007783 7 11 4 3 3 [130, 278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007783 7 10 4 3 3 [130, 278528, 1049088, 96, 262145, 3584, 448, 7] 17408 (by decide +kernel) c1509 (expand (k' := 4) (z' := 3) (w' := 3) c1513 (by decide) (by decide) (by decide))

theorem c1515 : goal 29 534007783 7 12 4 3 3 [278528, 1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007783 7 11 4 3 3 [278528, 1049088, 96, 262145, 3584, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1508 (by decide) (by decide) (by decide)) c1514

theorem c1516 : goal 29 534007783 7 13 5 4 3 [1049088, 96, 262145, 3584, 448, 7] :=
  @splitRule 29 534007783 7 12 5 4 3 [1049088, 96, 262145, 3584, 448, 7] 278528 (by decide +kernel) c1052 (expand (k' := 5) (z' := 4) (w' := 3) c1515 (by decide) (by decide) (by decide))

theorem c1517 : goal 29 534015975 8 14 5 4 3 [1049088, 96, 262145, 28672, 3584, 448, 7] :=
  @pairRule 29 534015975 7 13 5 4 3 [1049088, 96, 262145, 28672, 3584, 448, 7] 13 14 (by decide) rfl c1516

theorem c1518 : goal 29 535855040 7 12 5 4 3 [2101248, 1049088, 96, 28672, 3584, 448] :=
  @pinRule 29 535855040 6 12 5 4 3 [2101248, 1049088, 96, 28672, 3584, 448] 6 rfl c1421

theorem c1519 : goal 29 536116064 7 9 3 2 3 [4194560, 10240, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536116064 7 8 3 2 3 [4194560, 10240, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 1064960 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1115 (by decide) (by decide) (by decide)) p1116

theorem c1520 : goal 29 536116064 7 10 3 2 3 [10240, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536116064 7 9 3 2 3 [10240, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 4194560 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1114 (by decide) (by decide) (by decide)) c1519

theorem c1521 : goal 29 536116064 7 11 3 3 3 [262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536116064 7 10 3 3 3 [262176, 2101248, 1049088, 96, 28672, 3584, 448] 10240 (by decide +kernel) p1113 (expand (k' := 3) (z' := 3) (w' := 3) c1520 (by decide) (by decide) (by decide))

theorem c1522 : goal 29 535846880 7 10 4 3 3 [1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @pinRule 29 535846880 6 10 4 3 3 [1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 5 rfl c1427

theorem c1523 : goal 29 534013920 6 9 3 2 3 [270336, 1152, 262176, 1049088, 96, 3584, 448] :=
  @splitRule 29 534013920 6 8 3 2 3 [270336, 1152, 262176, 1049088, 96, 3584, 448] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1117 (by decide) (by decide) (by decide)) p1118

theorem c1524 : goal 29 534018016 7 9 3 2 3 [270336, 1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @pinRule 29 534018016 6 9 3 2 3 [270336, 1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 12 rfl c1523

theorem c1525 : goal 29 536117216 7 9 3 2 3 [2099200, 270336, 1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117216 7 8 3 2 3 [2099200, 270336, 1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 1048832 (by decide +kernel) p1119 p1120

theorem c1526 : goal 29 536117216 7 10 3 2 3 [270336, 1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117216 7 9 3 2 3 [270336, 1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 2099200 (by decide +kernel) c1524 c1525

theorem c1527 : goal 29 536117216 7 11 4 3 3 [1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117216 7 10 4 3 3 [1152, 262176, 2101248, 1049088, 96, 28672, 3584, 448] 270336 (by decide +kernel) c1522 (expand (k' := 4) (z' := 3) (w' := 3) c1526 (by decide) (by decide) (by decide))

theorem c1528 : goal 29 536117216 7 12 4 3 3 [262176, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117216 7 11 4 3 3 [262176, 2101248, 1049088, 96, 28672, 3584, 448] 1152 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1521 (by decide) (by decide) (by decide)) c1527

theorem c1529 : goal 29 536117216 7 13 5 4 3 [2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117216 7 12 5 4 3 [2101248, 1049088, 96, 28672, 3584, 448] 262176 (by decide +kernel) c1518 (expand (k' := 5) (z' := 4) (w' := 3) c1528 (by decide) (by decide) (by decide))

theorem c1530 : goal 29 536117217 8 13 5 4 3 [2101248, 1049088, 96, 262145, 28672, 3584, 448, 7] :=
  @pinRule 29 536117217 7 13 5 4 3 [2101248, 1049088, 96, 262145, 28672, 3584, 448, 7] 0 rfl c1529

theorem c1531 : goal 29 536116064 6 9 6 4 3 [4464640, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536116064 6 8 6 4 3 [4464640, 2101248, 1049088, 96, 28672, 3584, 448] 16672 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1122 (by decide) (by decide) (by decide)) p1123

theorem c1532 : goal 29 536116064 6 10 7 5 3 [2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536116064 6 9 7 5 3 [2101248, 1049088, 96, 28672, 3584, 448] 4464640 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p1121 (by decide) (by decide) (by decide)) c1531

theorem c1533 : goal 29 535854724 5 9 6 4 3 [1156, 2101248, 1049088, 28672, 3584] :=
  @splitRule 29 535854724 5 8 6 4 3 [1156, 2101248, 1049088, 28672, 3584] 4204544 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1124 (by decide) (by decide) (by decide)) p1125

theorem c1534 : goal 29 535854788 6 9 6 4 3 [1156, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @pinRule 29 535854788 5 9 6 4 3 [1156, 2101248, 1049088, 96, 28672, 3584, 448] 6 rfl c1533

theorem c1535 : goal 29 536117220 6 8 5 2 3 [2099204, 262432, 1156, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117220 6 7 5 2 3 [2099204, 262432, 1156, 2101248, 1049088, 96, 28672, 3584, 448] 271360 (by decide +kernel) p1127 p1128

theorem c1536 : goal 29 536117220 6 9 6 3 3 [262432, 1156, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117220 6 8 6 3 3 [262432, 1156, 2101248, 1049088, 96, 28672, 3584, 448] 2099204 (by decide +kernel) p1126 c1535

theorem c1537 : goal 29 536117220 6 10 7 4 3 [1156, 2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117220 6 9 7 4 3 [1156, 2101248, 1049088, 96, 28672, 3584, 448] 262432 (by decide +kernel) c1534 c1536

theorem c1538 : goal 29 536117220 6 11 8 5 3 [2101248, 1049088, 96, 28672, 3584, 448] :=
  @splitRule 29 536117220 6 10 8 5 3 [2101248, 1049088, 96, 28672, 3584, 448] 1156 (by decide +kernel) c1532 c1537

theorem c1539 : goal 29 536117221 7 12 8 5 3 [2101248, 1049088, 96, 262145, 28672, 3584, 448] :=
  @pairRule 29 536117221 6 11 8 5 3 [2101248, 1049088, 96, 262145, 28672, 3584, 448] 0 18 (by decide) rfl c1538

theorem c1540 : goal 29 536117223 8 13 8 5 3 [6, 2101248, 1049088, 96, 262145, 28672, 3584, 448, 7] :=
  @pairRule 29 536117223 7 12 8 5 3 [6, 2101248, 1049088, 96, 262145, 28672, 3584, 448, 7] 1 2 (by decide) rfl c1539

theorem c1541 : goal 29 536117223 8 14 8 5 3 [2101248, 1049088, 96, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 536117223 8 13 8 5 3 [2101248, 1049088, 96, 262145, 28672, 3584, 448, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1530 (by decide) (by decide) (by decide)) c1540

theorem c1542 : goal 29 536117223 8 15 8 5 3 [1049088, 96, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 536117223 8 14 8 5 3 [1049088, 96, 262145, 28672, 3584, 448, 7] 2101248 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1517 (by decide) (by decide) (by decide)) c1541

theorem c1543 : goal 29 536117223 8 16 8 5 3 [96, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 536117223 8 15 8 5 3 [96, 262145, 28672, 3584, 448, 7] 1049088 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1505 (by decide) (by decide) (by decide)) c1542

theorem c1544 : goal 29 536117223 8 17 8 5 3 [262145, 28672, 3584, 448, 7] :=
  @splitRule 29 536117223 8 16 8 5 3 [262145, 28672, 3584, 448, 7] 96 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1482 (by decide) (by decide) (by decide)) c1543

theorem c1545 : goal 29 536117239 9 18 8 5 3 [262145, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 536117239 8 17 8 5 3 [262145, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl c1544

theorem c1546 : goal 29 535590957 7 9 3 2 3 [4196352, 8224, 2101248, 2052, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590957 7 8 3 2 3 [4196352, 8224, 2101248, 2052, 524296, 262145, 28672, 56, 7] 540672 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1133 (by decide) (by decide) (by decide)) p1134

theorem c1547 : goal 29 535590957 7 10 3 2 3 [8224, 2101248, 2052, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590957 7 9 3 2 3 [8224, 2101248, 2052, 524296, 262145, 28672, 56, 7] 4196352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1132 (by decide) (by decide) (by decide)) c1546

theorem c1548 : goal 29 535590957 7 11 3 3 3 [2101248, 2052, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590957 7 10 3 3 3 [2101248, 2052, 524296, 262145, 28672, 56, 7] 8224 (by decide +kernel) p1131 (expand (k' := 3) (z' := 3) (w' := 3) c1547 (by decide) (by decide) (by decide))

theorem c1549 : goal 29 535590957 7 12 3 3 3 [2052, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590957 7 11 3 3 3 [2052, 524296, 262145, 28672, 56, 7] 2101248 (by decide +kernel) p1130 c1548

theorem c1550 : goal 29 535590957 7 13 3 3 3 [524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590957 7 12 3 3 3 [524296, 262145, 28672, 56, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1129 (by decide) (by decide) (by decide)) c1549

theorem c1551 : goal 29 535576639 6 9 4 3 3 [16388, 6307840, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 535576639 6 8 4 3 3 [16388, 6307840, 18, 524296, 262145, 56, 7] 10485792 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1136 (by decide) (by decide) (by decide)) p1137

theorem c1552 : goal 29 535576639 6 10 4 3 3 [6307840, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 535576639 6 9 4 3 3 [6307840, 18, 524296, 262145, 56, 7] 16388 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1135 (by decide) (by decide) (by decide)) c1551

theorem c1553 : goal 29 535576639 6 11 5 4 3 [18, 524296, 262145, 56, 7] :=
  @splitRule 29 535576639 6 10 5 4 3 [18, 524296, 262145, 56, 7] 6307840 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p399 (by decide) (by decide) (by decide)) c1552

theorem c1554 : goal 29 535584831 7 12 5 4 3 [18, 524296, 262145, 28672, 56, 7] :=
  @pairRule 29 535584831 6 11 5 4 3 [18, 524296, 262145, 28672, 56, 7] 13 14 (by decide) rfl c1553

theorem c1555 : goal 29 533487679 6 9 4 3 3 [8196, 4218880, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 533487679 6 8 4 3 3 [8196, 4218880, 18, 524296, 262145, 56, 7] 8405024 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1139 (by decide) (by decide) (by decide)) p1140

theorem c1556 : goal 29 533487679 6 10 4 3 3 [4218880, 18, 524296, 262145, 56, 7] :=
  @splitRule 29 533487679 6 9 4 3 3 [4218880, 18, 524296, 262145, 56, 7] 8196 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1138 (by decide) (by decide) (by decide)) c1555

theorem c1557 : goal 29 533487679 6 11 5 4 3 [18, 524296, 262145, 56, 7] :=
  @splitRule 29 533487679 6 10 5 4 3 [18, 524296, 262145, 56, 7] 4218880 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p399 (by decide) (by decide) (by decide)) c1556

theorem c1558 : goal 29 533491775 7 11 5 4 3 [6144, 18, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 533491775 6 11 5 4 3 [6144, 18, 524296, 262145, 28672, 56, 7] 12 rfl c1557

theorem c1559 : goal 29 535328826 6 10 4 3 3 [2099200, 6144, 18, 524296, 28672, 56] :=
  @splitRule 29 535328826 6 9 4 3 3 [2099200, 6144, 18, 524296, 28672, 56] 12582944 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1141 (by decide) (by decide) (by decide)) p1142

theorem c1560 : goal 29 535328827 7 10 4 3 3 [2099200, 6144, 18, 524296, 262145, 28672, 56, 7] :=
  @pinRule 29 535328827 6 10 4 3 3 [2099200, 6144, 18, 524296, 262145, 28672, 56, 7] 0 rfl c1559

theorem c1561 : goal 29 531388447 7 9 3 2 3 [262148, 2099200, 6144, 18, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 531388447 7 8 3 2 3 [262148, 2099200, 6144, 18, 524296, 262145, 28672, 56, 7] 8404992 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1143 (by decide) (by decide) (by decide)) p1144

theorem c1562 : goal 29 535590975 7 9 4 3 3 [4202528, 262148, 2099200, 6144, 18, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590975 7 8 4 3 3 [4202528, 262148, 2099200, 6144, 18, 524296, 262145, 28672, 56, 7] 25690112 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1145 (by decide) (by decide) (by decide)) p1146

theorem c1563 : goal 29 535590975 7 10 5 4 3 [262148, 2099200, 6144, 18, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590975 7 9 5 4 3 [262148, 2099200, 6144, 18, 524296, 262145, 28672, 56, 7] 4202528 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) c1561 (by decide) (by decide) (by decide)) c1562

theorem c1564 : goal 29 535590975 7 11 5 4 3 [2099200, 6144, 18, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590975 7 10 5 4 3 [2099200, 6144, 18, 524296, 262145, 28672, 56, 7] 262148 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1560 (by decide) (by decide) (by decide)) c1563

theorem c1565 : goal 29 535590975 7 12 5 4 3 [6144, 18, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590975 7 11 5 4 3 [6144, 18, 524296, 262145, 28672, 56, 7] 2099200 (by decide +kernel) c1558 c1564

theorem c1566 : goal 29 535590975 7 13 5 4 3 [18, 524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590975 7 12 5 4 3 [18, 524296, 262145, 28672, 56, 7] 6144 (by decide +kernel) c1554 c1565

theorem c1567 : goal 29 535590975 7 14 5 4 3 [524296, 262145, 28672, 56, 7] :=
  @splitRule 29 535590975 7 13 5 4 3 [524296, 262145, 28672, 56, 7] 18 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1550 (by decide) (by decide) (by decide)) c1566

theorem c1568 : goal 29 535591999 8 15 5 4 3 [524296, 262145, 28672, 3584, 56, 7] :=
  @pairRule 29 535591999 7 14 5 4 3 [524296, 262145, 28672, 3584, 56, 7] 10 11 (by decide) rfl c1567

theorem c1569 : goal 29 533483309 7 9 3 2 3 [4194308, 1056, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483309 7 8 3 2 3 [4194308, 1056, 278528, 768, 524296, 262145, 3584, 56, 7] 526336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1149 (by decide) (by decide) (by decide)) p1150

theorem c1570 : goal 29 533483309 7 10 3 2 3 [1056, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483309 7 9 3 2 3 [1056, 278528, 768, 524296, 262145, 3584, 56, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1148 (by decide) (by decide) (by decide)) c1569

theorem c1571 : goal 29 533483309 7 11 3 3 3 [278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483309 7 10 3 3 3 [278528, 768, 524296, 262145, 3584, 56, 7] 1056 (by decide +kernel) p1147 (expand (k' := 3) (z' := 3) (w' := 3) c1570 (by decide) (by decide) (by decide))

theorem c1572 : goal 29 533465919 7 10 4 3 3 [18, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 533465919 6 10 4 3 3 [18, 278528, 768, 524296, 262145, 3584, 56, 7] 18 rfl c1120

theorem c1573 : goal 29 533482527 6 9 3 2 3 [17408, 18, 278528, 524296, 262145, 56, 7] :=
  @splitRule 29 533482527 6 8 3 2 3 [17408, 18, 278528, 524296, 262145, 56, 7] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1151 (by decide) (by decide) (by decide)) p1152

theorem c1574 : goal 29 533483039 7 9 3 2 3 [17408, 18, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 533483039 6 9 3 2 3 [17408, 18, 278528, 768, 524296, 262145, 3584, 56, 7] 9 rfl c1573

theorem c1575 : goal 29 533483327 7 9 3 2 3 [288, 17408, 18, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483327 7 8 3 2 3 [288, 17408, 18, 278528, 768, 524296, 262145, 3584, 56, 7] 524292 (by decide +kernel) p1153 p1154

theorem c1576 : goal 29 533483327 7 10 3 2 3 [17408, 18, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483327 7 9 3 2 3 [17408, 18, 278528, 768, 524296, 262145, 3584, 56, 7] 288 (by decide +kernel) c1574 c1575

theorem c1577 : goal 29 533483327 7 11 4 3 3 [18, 278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483327 7 10 4 3 3 [18, 278528, 768, 524296, 262145, 3584, 56, 7] 17408 (by decide +kernel) c1572 (expand (k' := 4) (z' := 3) (w' := 3) c1576 (by decide) (by decide) (by decide))

theorem c1578 : goal 29 533483327 7 12 4 3 3 [278528, 768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483327 7 11 4 3 3 [278528, 768, 524296, 262145, 3584, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1571 (by decide) (by decide) (by decide)) c1577

theorem c1579 : goal 29 533483327 7 13 5 4 3 [768, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 533483327 7 12 5 4 3 [768, 524296, 262145, 3584, 56, 7] 278528 (by decide +kernel) c1115 (expand (k' := 5) (z' := 4) (w' := 3) c1578 (by decide) (by decide) (by decide))

theorem c1580 : goal 29 533491519 8 14 5 4 3 [768, 524296, 262145, 28672, 3584, 56, 7] :=
  @pairRule 29 533491519 7 13 5 4 3 [768, 524296, 262145, 28672, 3584, 56, 7] 13 14 (by decide) rfl c1579

theorem c1581 : goal 29 534806320 6 9 4 3 3 [2064, 4194352, 9216, 2101248, 768, 28672, 3584] :=
  @splitRule 29 534806320 6 8 4 3 3 [2064, 4194352, 9216, 2101248, 768, 28672, 3584] 8405024 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1158 (by decide) (by decide) (by decide)) p1159

theorem c1582 : goal 29 534806320 6 10 4 3 3 [4194352, 9216, 2101248, 768, 28672, 3584] :=
  @splitRule 29 534806320 6 9 4 3 3 [4194352, 9216, 2101248, 768, 28672, 3584] 2064 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1157 (by decide) (by decide) (by decide)) c1581

theorem c1583 : goal 29 534806320 6 11 5 4 3 [9216, 2101248, 768, 28672, 3584] :=
  @splitRule 29 534806320 6 10 5 4 3 [9216, 2101248, 768, 28672, 3584] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1156 (by decide) (by decide) (by decide)) c1582

theorem c1584 : goal 29 534806320 6 12 5 4 3 [2101248, 768, 28672, 3584] :=
  @splitRule 29 534806320 6 11 5 4 3 [2101248, 768, 28672, 3584] 9216 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1155 (by decide) (by decide) (by decide)) c1583

theorem c1585 : goal 29 534806328 7 12 5 4 3 [2101248, 768, 524296, 28672, 3584, 56] :=
  @pinRule 29 534806328 6 12 5 4 3 [2101248, 768, 524296, 28672, 3584, 56] 3 rfl c1584

theorem c1586 : goal 29 535591720 7 9 3 2 3 [4194336, 10240, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535591720 7 8 3 2 3 [4194336, 10240, 786432, 2101248, 768, 524296, 28672, 3584, 56] 16640 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1162 (by decide) (by decide) (by decide)) p1163

theorem c1587 : goal 29 535591720 7 10 3 2 3 [10240, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535591720 7 9 3 2 3 [10240, 786432, 2101248, 768, 524296, 28672, 3584, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1161 (by decide) (by decide) (by decide)) c1586

theorem c1588 : goal 29 535591720 7 11 3 3 3 [786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535591720 7 10 3 3 3 [786432, 2101248, 768, 524296, 28672, 3584, 56] 10240 (by decide +kernel) p1160 (expand (k' := 3) (z' := 3) (w' := 3) c1587 (by decide) (by decide) (by decide))

theorem c1589 : goal 29 534798136 6 9 3 2 3 [12584960, 1040, 2101248, 768, 28672, 3584, 56] :=
  @splitRule 29 534798136 6 8 3 2 3 [12584960, 1040, 2101248, 768, 28672, 3584, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1165 (by decide) (by decide) (by decide)) p1166

theorem c1590 : goal 29 534798136 6 10 4 3 3 [1040, 2101248, 768, 28672, 3584, 56] :=
  @splitRule 29 534798136 6 9 4 3 3 [1040, 2101248, 768, 28672, 3584, 56] 12584960 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1164 (by decide) (by decide) (by decide)) c1589

theorem c1591 : goal 29 535322424 7 10 4 3 3 [1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @pinRule 29 535322424 6 10 4 3 3 [1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] 19 rfl c1590

theorem c1592 : goal 29 533489464 6 9 3 2 3 [270336, 1040, 786432, 768, 524296, 3584, 56] :=
  @splitRule 29 533489464 6 8 3 2 3 [270336, 1040, 786432, 768, 524296, 3584, 56] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1167 (by decide) (by decide) (by decide)) p1168

theorem c1593 : goal 29 533493560 7 9 3 2 3 [270336, 1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @pinRule 29 533493560 6 9 3 2 3 [270336, 1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] 12 rfl c1592

theorem c1594 : goal 29 535592760 7 9 3 2 3 [2099200, 270336, 1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592760 7 8 3 2 3 [2099200, 270336, 1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] 288 (by decide +kernel) p1169 p1170

theorem c1595 : goal 29 535592760 7 10 3 2 3 [270336, 1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592760 7 9 3 2 3 [270336, 1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] 2099200 (by decide +kernel) c1593 c1594

theorem c1596 : goal 29 535592760 7 11 4 3 3 [1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592760 7 10 4 3 3 [1040, 786432, 2101248, 768, 524296, 28672, 3584, 56] 270336 (by decide +kernel) c1591 (expand (k' := 4) (z' := 3) (w' := 3) c1595 (by decide) (by decide) (by decide))

theorem c1597 : goal 29 535592760 7 12 4 3 3 [786432, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592760 7 11 4 3 3 [786432, 2101248, 768, 524296, 28672, 3584, 56] 1040 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1588 (by decide) (by decide) (by decide)) c1596

theorem c1598 : goal 29 535592760 7 13 5 4 3 [2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592760 7 12 5 4 3 [2101248, 768, 524296, 28672, 3584, 56] 786432 (by decide +kernel) c1585 (expand (k' := 5) (z' := 4) (w' := 3) c1597 (by decide) (by decide) (by decide))

theorem c1599 : goal 29 535592761 8 13 5 4 3 [2101248, 768, 524296, 262145, 28672, 3584, 56, 7] :=
  @pinRule 29 535592761 7 13 5 4 3 [2101248, 768, 524296, 262145, 28672, 3584, 56, 7] 0 rfl c1598

theorem c1600 : goal 29 535591720 6 9 6 4 3 [4464640, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535591720 6 8 6 4 3 [4464640, 2101248, 768, 524296, 28672, 3584, 56] 540704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1172 (by decide) (by decide) (by decide)) p1173

theorem c1601 : goal 29 535591720 6 10 7 5 3 [2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535591720 6 9 7 5 3 [2101248, 768, 524296, 28672, 3584, 56] 4464640 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p1171 (by decide) (by decide) (by decide)) c1600

theorem c1602 : goal 29 534806292 5 9 6 4 3 [1044, 2101248, 768, 28672, 3584] :=
  @splitRule 29 534806292 5 8 6 4 3 [1044, 2101248, 768, 28672, 3584] 4204544 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1174 (by decide) (by decide) (by decide)) p1175

theorem c1603 : goal 29 534806300 6 9 6 4 3 [1044, 2101248, 768, 524296, 28672, 3584, 56] :=
  @pinRule 29 534806300 5 9 6 4 3 [1044, 2101248, 768, 524296, 28672, 3584, 56] 3 rfl c1602

theorem c1604 : goal 29 535592764 6 8 5 2 3 [2099204, 786464, 1044, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592764 6 7 5 2 3 [2099204, 786464, 1044, 2101248, 768, 524296, 28672, 3584, 56] 271360 (by decide +kernel) p1177 p1178

theorem c1605 : goal 29 535592764 6 9 6 3 3 [786464, 1044, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592764 6 8 6 3 3 [786464, 1044, 2101248, 768, 524296, 28672, 3584, 56] 2099204 (by decide +kernel) p1176 c1604

theorem c1606 : goal 29 535592764 6 10 7 4 3 [1044, 2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592764 6 9 7 4 3 [1044, 2101248, 768, 524296, 28672, 3584, 56] 786464 (by decide +kernel) c1603 c1605

theorem c1607 : goal 29 535592764 6 11 8 5 3 [2101248, 768, 524296, 28672, 3584, 56] :=
  @splitRule 29 535592764 6 10 8 5 3 [2101248, 768, 524296, 28672, 3584, 56] 1044 (by decide +kernel) c1601 c1606

theorem c1608 : goal 29 535592765 7 12 8 5 3 [2101248, 768, 524296, 262145, 28672, 3584, 56] :=
  @pairRule 29 535592765 6 11 8 5 3 [2101248, 768, 524296, 262145, 28672, 3584, 56] 0 18 (by decide) rfl c1607

theorem c1609 : goal 29 535592767 8 13 8 5 3 [6, 2101248, 768, 524296, 262145, 28672, 3584, 56, 7] :=
  @pairRule 29 535592767 7 12 8 5 3 [6, 2101248, 768, 524296, 262145, 28672, 3584, 56, 7] 1 2 (by decide) rfl c1608

theorem c1610 : goal 29 535592767 8 14 8 5 3 [2101248, 768, 524296, 262145, 28672, 3584, 56, 7] :=
  @splitRule 29 535592767 8 13 8 5 3 [2101248, 768, 524296, 262145, 28672, 3584, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1599 (by decide) (by decide) (by decide)) c1609

theorem c1611 : goal 29 535592767 8 15 8 5 3 [768, 524296, 262145, 28672, 3584, 56, 7] :=
  @splitRule 29 535592767 8 14 8 5 3 [768, 524296, 262145, 28672, 3584, 56, 7] 2101248 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1580 (by decide) (by decide) (by decide)) c1610

theorem c1612 : goal 29 535592767 8 16 8 5 3 [524296, 262145, 28672, 3584, 56, 7] :=
  @splitRule 29 535592767 8 15 8 5 3 [524296, 262145, 28672, 3584, 56, 7] 768 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1568 (by decide) (by decide) (by decide)) c1611

theorem c1613 : goal 29 535592895 9 17 8 5 3 [524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 535592895 8 16 8 5 3 [524296, 262145, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl c1612

theorem c1614 : goal 29 534528493 7 9 3 2 3 [4194308, 160, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528493 7 8 3 2 3 [4194308, 160, 278528, 1048640, 524296, 262145, 448, 56, 7] 524544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1181 (by decide) (by decide) (by decide)) p1182

theorem c1615 : goal 29 534528493 7 10 3 2 3 [160, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528493 7 9 3 2 3 [160, 278528, 1048640, 524296, 262145, 448, 56, 7] 4194308 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1180 (by decide) (by decide) (by decide)) c1614

theorem c1616 : goal 29 534528493 7 11 3 3 3 [278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528493 7 10 3 3 3 [278528, 1048640, 524296, 262145, 448, 56, 7] 160 (by decide +kernel) p1179 (expand (k' := 3) (z' := 3) (w' := 3) c1615 (by decide) (by decide) (by decide))

theorem c1617 : goal 29 534511999 7 10 4 3 3 [18, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @pinRule 29 534511999 6 10 4 3 3 [18, 278528, 1048640, 524296, 262145, 448, 56, 7] 18 rfl c619

theorem c1618 : goal 29 533479839 6 9 3 2 3 [16512, 18, 278528, 524296, 262145, 56, 7] :=
  @splitRule 29 533479839 6 8 3 2 3 [16512, 18, 278528, 524296, 262145, 56, 7] 384 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1183 (by decide) (by decide) (by decide)) p1184

theorem c1619 : goal 29 533479903 7 9 3 2 3 [16512, 18, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @pinRule 29 533479903 6 9 3 2 3 [16512, 18, 278528, 1048640, 524296, 262145, 448, 56, 7] 6 rfl c1618

theorem c1620 : goal 29 534528511 7 9 3 2 3 [1048608, 16512, 18, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528511 7 8 3 2 3 [1048608, 16512, 18, 278528, 1048640, 524296, 262145, 448, 56, 7] 524292 (by decide +kernel) p1185 p1186

theorem c1621 : goal 29 534528511 7 10 3 2 3 [16512, 18, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528511 7 9 3 2 3 [16512, 18, 278528, 1048640, 524296, 262145, 448, 56, 7] 1048608 (by decide +kernel) c1619 c1620

theorem c1622 : goal 29 534528511 7 11 4 3 3 [18, 278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528511 7 10 4 3 3 [18, 278528, 1048640, 524296, 262145, 448, 56, 7] 16512 (by decide +kernel) c1617 (expand (k' := 4) (z' := 3) (w' := 3) c1621 (by decide) (by decide) (by decide))

theorem c1623 : goal 29 534528511 7 12 4 3 3 [278528, 1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528511 7 11 4 3 3 [278528, 1048640, 524296, 262145, 448, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1616 (by decide) (by decide) (by decide)) c1622

theorem c1624 : goal 29 534528511 7 13 5 4 3 [1048640, 524296, 262145, 448, 56, 7] :=
  @splitRule 29 534528511 7 12 5 4 3 [1048640, 524296, 262145, 448, 56, 7] 278528 (by decide +kernel) c614 (expand (k' := 5) (z' := 4) (w' := 3) c1623 (by decide) (by decide) (by decide))

theorem c1625 : goal 29 534536703 8 14 5 4 3 [1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @pairRule 29 534536703 7 13 5 4 3 [1048640, 524296, 262145, 28672, 448, 56, 7] 13 14 (by decide) rfl c1624

theorem c1626 : goal 29 533756400 6 9 4 3 3 [272, 4194352, 8320, 6144, 1048640, 28672, 448] :=
  @splitRule 29 533756400 6 8 4 3 3 [272, 4194352, 8320, 6144, 1048640, 28672, 448] 8405024 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1190 (by decide) (by decide) (by decide)) p1191

theorem c1627 : goal 29 533756400 6 10 4 3 3 [4194352, 8320, 6144, 1048640, 28672, 448] :=
  @splitRule 29 533756400 6 9 4 3 3 [4194352, 8320, 6144, 1048640, 28672, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1189 (by decide) (by decide) (by decide)) c1626

theorem c1628 : goal 29 533756400 6 11 5 4 3 [8320, 6144, 1048640, 28672, 448] :=
  @splitRule 29 533756400 6 10 5 4 3 [8320, 6144, 1048640, 28672, 448] 4194352 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1188 (by decide) (by decide) (by decide)) c1627

theorem c1629 : goal 29 533756400 6 12 5 4 3 [6144, 1048640, 28672, 448] :=
  @splitRule 29 533756400 6 11 5 4 3 [6144, 1048640, 28672, 448] 8320 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1187 (by decide) (by decide) (by decide)) c1628

theorem c1630 : goal 29 533756408 7 12 5 4 3 [6144, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 533756408 6 12 5 4 3 [6144, 1048640, 524296, 28672, 448, 56] 3 rfl c1629

theorem c1631 : goal 29 534542696 7 9 3 2 3 [4194336, 8448, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542696 7 8 3 2 3 [4194336, 8448, 786432, 6144, 1048640, 524296, 28672, 448, 56] 1064960 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1194 (by decide) (by decide) (by decide)) p1195

theorem c1632 : goal 29 534542696 7 10 3 2 3 [8448, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542696 7 9 3 2 3 [8448, 786432, 6144, 1048640, 524296, 28672, 448, 56] 4194336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1193 (by decide) (by decide) (by decide)) c1631

theorem c1633 : goal 29 534542696 7 11 3 3 3 [786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542696 7 10 3 3 3 [786432, 6144, 1048640, 524296, 28672, 448, 56] 8448 (by decide +kernel) p1192 (expand (k' := 3) (z' := 3) (w' := 3) c1632 (by decide) (by decide) (by decide))

theorem c1634 : goal 29 533748216 6 9 3 2 3 [12583168, 144, 6144, 1048640, 28672, 448, 56] :=
  @splitRule 29 533748216 6 8 3 2 3 [12583168, 144, 6144, 1048640, 28672, 448, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1197 (by decide) (by decide) (by decide)) p1198

theorem c1635 : goal 29 533748216 6 10 4 3 3 [144, 6144, 1048640, 28672, 448, 56] :=
  @splitRule 29 533748216 6 9 4 3 3 [144, 6144, 1048640, 28672, 448, 56] 12583168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1196 (by decide) (by decide) (by decide)) c1634

theorem c1636 : goal 29 534272504 7 10 4 3 3 [144, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 534272504 6 10 4 3 3 [144, 786432, 6144, 1048640, 524296, 28672, 448, 56] 19 rfl c1635

theorem c1637 : goal 29 534536440 6 9 3 2 3 [270336, 144, 786432, 1048640, 524296, 448, 56] :=
  @splitRule 29 534536440 6 8 3 2 3 [270336, 144, 786432, 1048640, 524296, 448, 56] 24576 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1199 (by decide) (by decide) (by decide)) p1200

theorem c1638 : goal 29 534540536 7 9 3 2 3 [270336, 144, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 534540536 6 9 3 2 3 [270336, 144, 786432, 6144, 1048640, 524296, 28672, 448, 56] 12 rfl c1637

theorem c1639 : goal 29 534542840 7 9 3 2 3 [2304, 270336, 144, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542840 7 8 3 2 3 [2304, 270336, 144, 786432, 6144, 1048640, 524296, 28672, 448, 56] 1048608 (by decide +kernel) p1201 p1202

theorem c1640 : goal 29 534542840 7 10 3 2 3 [270336, 144, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542840 7 9 3 2 3 [270336, 144, 786432, 6144, 1048640, 524296, 28672, 448, 56] 2304 (by decide +kernel) c1638 c1639

theorem c1641 : goal 29 534542840 7 11 4 3 3 [144, 786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542840 7 10 4 3 3 [144, 786432, 6144, 1048640, 524296, 28672, 448, 56] 270336 (by decide +kernel) c1636 (expand (k' := 4) (z' := 3) (w' := 3) c1640 (by decide) (by decide) (by decide))

theorem c1642 : goal 29 534542840 7 12 4 3 3 [786432, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542840 7 11 4 3 3 [786432, 6144, 1048640, 524296, 28672, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1633 (by decide) (by decide) (by decide)) c1641

theorem c1643 : goal 29 534542840 7 13 5 4 3 [6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542840 7 12 5 4 3 [6144, 1048640, 524296, 28672, 448, 56] 786432 (by decide +kernel) c1630 (expand (k' := 5) (z' := 4) (w' := 3) c1642 (by decide) (by decide) (by decide))

theorem c1644 : goal 29 534542841 8 13 5 4 3 [6144, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @pinRule 29 534542841 7 13 5 4 3 [6144, 1048640, 524296, 262145, 28672, 448, 56, 7] 0 rfl c1643

theorem c1645 : goal 29 534542696 6 9 6 4 3 [4464640, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542696 6 8 6 4 3 [4464640, 6144, 1048640, 524296, 28672, 448, 56] 540704 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1204 (by decide) (by decide) (by decide)) p1205

theorem c1646 : goal 29 534542696 6 10 7 5 3 [6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542696 6 9 7 5 3 [6144, 1048640, 524296, 28672, 448, 56] 4464640 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p1203 (by decide) (by decide) (by decide)) c1645

theorem c1647 : goal 29 533756372 5 9 6 4 3 [148, 6144, 1048640, 28672, 448] :=
  @splitRule 29 533756372 5 8 6 4 3 [148, 6144, 1048640, 28672, 448] 4202752 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1206 (by decide) (by decide) (by decide)) p1207

theorem c1648 : goal 29 533756380 6 9 6 4 3 [148, 6144, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 533756380 5 9 6 4 3 [148, 6144, 1048640, 524296, 28672, 448, 56] 3 rfl c1647

theorem c1649 : goal 29 534542844 6 8 5 2 3 [2308, 786464, 148, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542844 6 7 5 2 3 [2308, 786464, 148, 6144, 1048640, 524296, 28672, 448, 56] 270464 (by decide +kernel) p1209 p1210

theorem c1650 : goal 29 534542844 6 9 6 3 3 [786464, 148, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542844 6 8 6 3 3 [786464, 148, 6144, 1048640, 524296, 28672, 448, 56] 2308 (by decide +kernel) p1208 c1649

theorem c1651 : goal 29 534542844 6 10 7 4 3 [148, 6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542844 6 9 7 4 3 [148, 6144, 1048640, 524296, 28672, 448, 56] 786464 (by decide +kernel) c1648 c1650

theorem c1652 : goal 29 534542844 6 11 8 5 3 [6144, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534542844 6 10 8 5 3 [6144, 1048640, 524296, 28672, 448, 56] 148 (by decide +kernel) c1646 c1651

theorem c1653 : goal 29 534542845 7 12 8 5 3 [6144, 1048640, 524296, 262145, 28672, 448, 56] :=
  @pairRule 29 534542845 6 11 8 5 3 [6144, 1048640, 524296, 262145, 28672, 448, 56] 0 18 (by decide) rfl c1652

theorem c1654 : goal 29 534542847 8 13 8 5 3 [6, 6144, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @pairRule 29 534542847 7 12 8 5 3 [6, 6144, 1048640, 524296, 262145, 28672, 448, 56, 7] 1 2 (by decide) rfl c1653

theorem c1655 : goal 29 534542847 8 14 8 5 3 [6144, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @splitRule 29 534542847 8 13 8 5 3 [6144, 1048640, 524296, 262145, 28672, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1644 (by decide) (by decide) (by decide)) c1654

theorem c1656 : goal 29 534542847 8 15 8 5 3 [1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @splitRule 29 534542847 8 14 8 5 3 [1048640, 524296, 262145, 28672, 448, 56, 7] 6144 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1625 (by decide) (by decide) (by decide)) c1655

theorem c1657 : goal 29 534543871 9 16 8 5 3 [1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 534543871 8 15 8 5 3 [1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl c1656

theorem c1658 : goal 29 531648496 6 9 4 3 3 [272, 16432, 1152, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531648496 6 8 4 3 3 [272, 16432, 1152, 2097664, 1048640, 3584, 448] 8390688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1213 (by decide) (by decide) (by decide)) p1214

theorem c1659 : goal 29 531648496 6 10 4 3 3 [16432, 1152, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531648496 6 9 4 3 3 [16432, 1152, 2097664, 1048640, 3584, 448] 272 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1212 (by decide) (by decide) (by decide)) c1658

theorem c1660 : goal 29 531648496 6 11 5 4 3 [1152, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531648496 6 10 5 4 3 [1152, 2097664, 1048640, 3584, 448] 16432 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p881 (by decide) (by decide) (by decide)) c1659

theorem c1661 : goal 29 531648496 6 12 5 4 3 [2097664, 1048640, 3584, 448] :=
  @splitRule 29 531648496 6 11 5 4 3 [2097664, 1048640, 3584, 448] 1152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1211 (by decide) (by decide) (by decide)) c1660

theorem c1662 : goal 29 531648504 7 12 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 531648504 6 12 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] 3 rfl c1661

theorem c1663 : goal 29 532434792 7 9 3 2 3 [16416, 1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434792 7 8 3 2 3 [16416, 1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 1050624 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1216 (by decide) (by decide) (by decide)) p1217

theorem c1664 : goal 29 532434792 7 10 3 2 3 [1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434792 7 9 3 2 3 [1280, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 16416 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p886 (by decide) (by decide) (by decide)) c1663

theorem c1665 : goal 29 532434792 7 11 3 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434792 7 10 3 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] 1280 (by decide +kernel) p1215 (expand (k' := 3) (z' := 3) (w' := 3) c1664 (by decide) (by decide) (by decide))

theorem c1666 : goal 29 531647480 6 9 3 2 3 [8405248, 144, 2097664, 1048640, 3584, 448, 56] :=
  @splitRule 29 531647480 6 8 3 2 3 [8405248, 144, 2097664, 1048640, 3584, 448, 56] 16392 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1218 (by decide) (by decide) (by decide)) p1219

theorem c1667 : goal 29 531647480 6 10 4 3 3 [144, 2097664, 1048640, 3584, 448, 56] :=
  @splitRule 29 531647480 6 9 4 3 3 [144, 2097664, 1048640, 3584, 448, 56] 8405248 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p889 (by decide) (by decide) (by decide)) c1666

theorem c1668 : goal 29 532171768 7 10 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 532171768 6 10 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 19 rfl c1667

theorem c1669 : goal 29 530337016 6 9 3 2 3 [263168, 144, 786432, 1048640, 524296, 448, 56] :=
  @splitRule 29 530337016 6 8 3 2 3 [263168, 144, 786432, 1048640, 524296, 448, 56] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1220 (by decide) (by decide) (by decide)) p1221

theorem c1670 : goal 29 530337528 7 9 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 530337528 6 9 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 9 rfl c1669

theorem c1671 : goal 29 532434936 7 9 3 2 3 [2097408, 263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434936 7 8 3 2 3 [2097408, 263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 1048608 (by decide +kernel) p1222 p1223

theorem c1672 : goal 29 532434936 7 10 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434936 7 9 3 2 3 [263168, 144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 2097408 (by decide +kernel) c1670 c1671

theorem c1673 : goal 29 532434936 7 11 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434936 7 10 4 3 3 [144, 786432, 2097664, 1048640, 524296, 3584, 448, 56] 263168 (by decide +kernel) c1668 (expand (k' := 4) (z' := 3) (w' := 3) c1672 (by decide) (by decide) (by decide))

theorem c1674 : goal 29 532434936 7 12 4 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434936 7 11 4 3 3 [786432, 2097664, 1048640, 524296, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1665 (by decide) (by decide) (by decide)) c1673

theorem c1675 : goal 29 532434936 7 13 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434936 7 12 5 4 3 [2097664, 1048640, 524296, 3584, 448, 56] 786432 (by decide +kernel) c1662 (expand (k' := 5) (z' := 4) (w' := 3) c1674 (by decide) (by decide) (by decide))

theorem c1676 : goal 29 532434937 8 13 5 4 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] :=
  @pinRule 29 532434937 7 13 5 4 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] 0 rfl c1675

theorem c1677 : goal 29 532434792 6 9 6 4 3 [279552, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434792 6 8 6 4 3 [279552, 2097664, 1048640, 524296, 3584, 448, 56] 526368 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1224 (by decide) (by decide) (by decide)) p1225

theorem c1678 : goal 29 532434792 6 10 7 5 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434792 6 9 7 5 3 [2097664, 1048640, 524296, 3584, 448, 56] 279552 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) p896 (by decide) (by decide) (by decide)) c1677

theorem c1679 : goal 29 531648468 5 9 6 4 3 [148, 2097664, 1048640, 3584, 448] :=
  @splitRule 29 531648468 5 8 6 4 3 [148, 2097664, 1048640, 3584, 448] 17664 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p899 (by decide) (by decide) (by decide)) p1226

theorem c1680 : goal 29 531648476 6 9 6 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 531648476 5 9 6 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] 3 rfl c1679

theorem c1681 : goal 29 532434940 6 8 5 2 3 [2097412, 786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434940 6 7 5 2 3 [2097412, 786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] 263296 (by decide +kernel) p1228 p1229

theorem c1682 : goal 29 532434940 6 9 6 3 3 [786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434940 6 8 6 3 3 [786464, 148, 2097664, 1048640, 524296, 3584, 448, 56] 2097412 (by decide +kernel) p1227 c1681

theorem c1683 : goal 29 532434940 6 10 7 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434940 6 9 7 4 3 [148, 2097664, 1048640, 524296, 3584, 448, 56] 786464 (by decide +kernel) c1680 c1682

theorem c1684 : goal 29 532434940 6 11 8 5 3 [2097664, 1048640, 524296, 3584, 448, 56] :=
  @splitRule 29 532434940 6 10 8 5 3 [2097664, 1048640, 524296, 3584, 448, 56] 148 (by decide +kernel) c1678 c1683

theorem c1685 : goal 29 532434941 7 12 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56] :=
  @pairRule 29 532434941 6 11 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56] 0 18 (by decide) rfl c1684

theorem c1686 : goal 29 532434943 8 13 8 5 3 [6, 2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] :=
  @pairRule 29 532434943 7 12 8 5 3 [6, 2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] 1 2 (by decide) rfl c1685

theorem c1687 : goal 29 532434943 8 14 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] :=
  @splitRule 29 532434943 8 13 8 5 3 [2097664, 1048640, 524296, 262145, 3584, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1676 (by decide) (by decide) (by decide)) c1686

theorem c1688 : goal 29 532443135 9 15 8 5 3 [2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 532443135 8 14 8 5 3 [2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl c1687

theorem c1689 : goal 29 536378884 6 8 2 1 3 [4210688, 2052, 1572868, 9216, 4198400, 2097664, 28672, 3584] :=
  @splitRule 29 536378884 6 7 2 1 3 [4210688, 2052, 1572868, 9216, 4198400, 2097664, 28672, 3584] 10485760 (by decide +kernel) p1234 p1235

theorem c1690 : goal 29 536378884 6 9 3 2 3 [2052, 1572868, 9216, 4198400, 2097664, 28672, 3584] :=
  @splitRule 29 536378884 6 8 3 2 3 [2052, 1572868, 9216, 4198400, 2097664, 28672, 3584] 4210688 (by decide +kernel) p1233 (expand (k' := 3) (z' := 2) (w' := 3) c1689 (by decide) (by decide) (by decide))

theorem c1691 : goal 29 536378884 6 10 4 3 3 [1572868, 9216, 4198400, 2097664, 28672, 3584] :=
  @splitRule 29 536378884 6 9 4 3 3 [1572868, 9216, 4198400, 2097664, 28672, 3584] 2052 (by decide +kernel) p1232 (expand (k' := 4) (z' := 3) (w' := 3) c1690 (by decide) (by decide) (by decide))

theorem c1692 : goal 29 536378884 6 11 5 4 3 [9216, 4198400, 2097664, 28672, 3584] :=
  @splitRule 29 536378884 6 10 5 4 3 [9216, 4198400, 2097664, 28672, 3584] 1572868 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1231 (by decide) (by decide) (by decide)) c1691

theorem c1693 : goal 29 536378884 6 12 5 4 3 [4198400, 2097664, 28672, 3584] :=
  @splitRule 29 536378884 6 11 5 4 3 [4198400, 2097664, 28672, 3584] 9216 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) p1230 (by decide) (by decide) (by decide)) c1692

theorem c1694 : goal 29 536378892 7 12 5 4 3 [4198400, 2097664, 524296, 28672, 3584, 56] :=
  @pinRule 29 536378892 6 12 5 4 3 [4198400, 2097664, 524296, 28672, 3584, 56] 3 rfl c1693

theorem c1695 : goal 29 536375342 6 10 3 2 3 [8196, 34, 4198400, 524296, 28672, 56] :=
  @splitRule 29 536375342 6 9 3 2 3 [8196, 34, 4198400, 524296, 28672, 56] 3162112 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1237 (by decide) (by decide) (by decide)) p1238

theorem c1696 : goal 29 536375342 6 11 3 3 3 [34, 4198400, 524296, 28672, 56] :=
  @splitRule 29 536375342 6 10 3 3 3 [34, 4198400, 524296, 28672, 56] 8196 (by decide +kernel) p1236 (expand (k' := 3) (z' := 3) (w' := 3) c1695 (by decide) (by decide) (by decide))

theorem c1697 : goal 29 536375854 7 11 3 3 3 [34, 4198400, 2097664, 524296, 28672, 3584, 56] :=
  @pinRule 29 536375854 6 11 3 3 3 [34, 4198400, 2097664, 524296, 28672, 3584, 56] 9 rfl c1696

theorem c1698 : goal 29 536377390 5 9 5 4 3 [34, 4198400, 524296, 28672, 56] :=
  @splitRule 29 536377390 5 8 5 4 3 [34, 4198400, 524296, 28672, 56] 4196356 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1239 (by decide) (by decide) (by decide)) p1240

theorem c1699 : goal 29 536377902 6 10 5 4 3 [34, 4198400, 2097664, 524296, 28672, 56] :=
  @pairRule 29 536377902 5 9 5 4 3 [34, 4198400, 2097664, 524296, 28672, 56] 9 21 (by decide) rfl c1698

theorem c1700 : goal 29 536378926 7 11 5 4 3 [3072, 34, 4198400, 2097664, 524296, 28672, 3584, 56] :=
  @pairRule 29 536378926 6 10 5 4 3 [3072, 34, 4198400, 2097664, 524296, 28672, 3584, 56] 10 11 (by decide) rfl c1699

theorem c1701 : goal 29 536378926 7 12 5 4 3 [34, 4198400, 2097664, 524296, 28672, 3584, 56] :=
  @splitRule 29 536378926 7 11 5 4 3 [34, 4198400, 2097664, 524296, 28672, 3584, 56] 3072 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1697 (by decide) (by decide) (by decide)) c1700

theorem c1702 : goal 29 536378926 7 13 5 4 3 [4198400, 2097664, 524296, 28672, 3584, 56] :=
  @splitRule 29 536378926 7 12 5 4 3 [4198400, 2097664, 524296, 28672, 3584, 56] 34 (by decide +kernel) c1694 c1701

theorem c1703 : goal 29 536378990 8 13 5 4 3 [4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @pinRule 29 536378990 7 13 5 4 3 [4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 6 rfl c1702

theorem c1704 : goal 29 530083164 6 9 3 3 3 [1028, 524292, 272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530083164 6 8 3 3 3 [1028, 524292, 272, 1048640, 524296, 448, 56] 3072 (by decide +kernel) p1243 (expand (k' := 3) (z' := 3) (w' := 3) p1244 (by decide) (by decide) (by decide))

theorem c1705 : goal 29 530083164 6 10 3 3 3 [524292, 272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530083164 6 9 3 3 3 [524292, 272, 1048640, 524296, 448, 56] 1028 (by decide +kernel) p1242 c1704

theorem c1706 : goal 29 530083164 6 11 3 3 3 [272, 1048640, 524296, 448, 56] :=
  @splitRule 29 530083164 6 10 3 3 3 [272, 1048640, 524296, 448, 56] 524292 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1241 (by decide) (by decide) (by decide)) c1705

theorem c1707 : goal 29 530087260 7 11 3 3 3 [272, 4198400, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 530087260 6 11 3 3 3 [272, 4198400, 1048640, 524296, 28672, 448, 56] 12 rfl c1706

theorem c1708 : goal 29 533757266 6 10 3 3 3 [4194306, 272, 4198400, 1048640, 28672, 448] :=
  @splitRule 29 533757266 6 9 3 3 3 [4194306, 272, 4198400, 1048640, 28672, 448] 1026 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1245 (by decide) (by decide) (by decide)) p1246

theorem c1709 : goal 29 533757274 7 10 3 3 3 [4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] :=
  @pinRule 29 533757274 6 10 3 3 3 [4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] 3 rfl c1708

theorem c1710 : goal 29 534281566 7 9 4 3 3 [3074, 524292, 4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534281566 7 8 4 3 3 [3074, 524292, 4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] 4194304 (by decide +kernel) p1248 (expand (k' := 4) (z' := 3) (w' := 3) p1249 (by decide) (by decide) (by decide))

theorem c1711 : goal 29 534281566 7 10 5 4 3 [524292, 4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534281566 7 9 5 4 3 [524292, 4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] 3074 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1247 (by decide) (by decide) (by decide)) c1710

theorem c1712 : goal 29 534281566 7 11 5 4 3 [4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534281566 7 10 5 4 3 [4194306, 272, 4198400, 1048640, 524296, 28672, 448, 56] 524292 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1709 (by decide) (by decide) (by decide)) c1711

theorem c1713 : goal 29 534281566 7 12 5 4 3 [272, 4198400, 1048640, 524296, 28672, 448, 56] :=
  @splitRule 29 534281566 7 11 5 4 3 [272, 4198400, 1048640, 524296, 28672, 448, 56] 4194306 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1707 (by decide) (by decide) (by decide)) c1712

theorem c1714 : goal 29 534282078 8 12 5 4 3 [272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @pinRule 29 534282078 7 12 5 4 3 [272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 9 rfl c1713

theorem c1715 : goal 29 535854964 7 9 3 2 3 [1028, 20, 2097184, 272, 4198400, 2097664, 1048640, 28672, 3584, 448] :=
  @splitRule 29 535854964 7 8 3 2 3 [1028, 20, 2097184, 272, 4198400, 2097664, 1048640, 28672, 3584, 448] 8704 (by decide +kernel) p1252 (expand (k' := 3) (z' := 2) (w' := 3) p1253 (by decide) (by decide) (by decide))

theorem c1716 : goal 29 535854964 7 10 3 2 3 [20, 2097184, 272, 4198400, 2097664, 1048640, 28672, 3584, 448] :=
  @splitRule 29 535854964 7 9 3 2 3 [20, 2097184, 272, 4198400, 2097664, 1048640, 28672, 3584, 448] 1028 (by decide +kernel) p1251 c1715

theorem c1717 : goal 29 535854964 7 11 3 3 3 [2097184, 272, 4198400, 2097664, 1048640, 28672, 3584, 448] :=
  @splitRule 29 535854964 7 10 3 3 3 [2097184, 272, 4198400, 2097664, 1048640, 28672, 3584, 448] 20 (by decide +kernel) p1250 (expand (k' := 3) (z' := 3) (w' := 3) c1716 (by decide) (by decide) (by decide))

theorem c1718 : goal 29 535854972 8 11 3 3 3 [2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @pinRule 29 535854972 7 11 3 3 3 [2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 3 rfl c1717

theorem c1719 : goal 29 531656566 6 10 5 3 3 [2097184, 272, 2097664, 1048640, 3584, 448, 56] :=
  @splitRule 29 531656566 6 9 5 3 3 [2097184, 272, 2097664, 1048640, 3584, 448, 56] 256 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1254 (by decide) (by decide) (by decide)) p1255

theorem c1720 : goal 29 532180854 7 10 5 3 3 [524290, 2097184, 272, 2097664, 1048640, 524296, 3584, 448, 56] :=
  @pinRule 29 532180854 6 10 5 3 3 [524290, 2097184, 272, 2097664, 1048640, 524296, 3584, 448, 56] 19 rfl c1719

theorem c1721 : goal 29 532184950 8 10 5 3 3 [524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @pinRule 29 532184950 7 10 5 3 3 [524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 12 rfl c1720

theorem c1722 : goal 29 536379262 8 9 4 2 3 [1026, 4194312, 524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536379262 8 8 4 2 3 [1026, 4194312, 524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 532480 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p1257 (by decide) (by decide) (by decide)) p1258

theorem c1723 : goal 29 536379262 8 10 4 2 3 [4194312, 524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536379262 8 9 4 2 3 [4194312, 524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 1026 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p1256 (by decide) (by decide) (by decide)) c1722

theorem c1724 : goal 29 536379262 8 11 5 3 3 [524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536379262 8 10 5 3 3 [524290, 2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 4194312 (by decide +kernel) c1721 (expand (k' := 5) (z' := 3) (w' := 3) c1723 (by decide) (by decide) (by decide))

theorem c1725 : goal 29 536379262 8 12 5 3 3 [2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536379262 8 11 5 3 3 [2097184, 272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 524290 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1718 (by decide) (by decide) (by decide)) c1724

theorem c1726 : goal 29 536379262 8 13 5 4 3 [272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536379262 8 12 5 4 3 [272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 2097184 (by decide +kernel) c1714 (expand (k' := 5) (z' := 4) (w' := 3) c1725 (by decide) (by decide) (by decide))

theorem c1727 : goal 29 536379262 8 14 5 4 3 [4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536379262 8 13 5 4 3 [4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 272 (by decide +kernel) c1703 c1726

theorem c1728 : goal 29 536379263 9 14 5 4 3 [4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536379263 8 14 5 4 3 [4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 0 rfl c1727

theorem c1729 : goal 29 528249029 7 9 1 1 3 [52428800, 524292, 262272, 4198400, 1048640, 262145, 28672, 448, 7] :=
  @splitRule 29 528249029 7 8 1 1 3 [52428800, 524292, 262272, 4198400, 1048640, 262145, 28672, 448, 7] 532480 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1261 (by decide) (by decide) (by decide)) p1262

theorem c1730 : goal 29 528249029 7 10 2 2 3 [524292, 262272, 4198400, 1048640, 262145, 28672, 448, 7] :=
  @splitRule 29 528249029 7 9 2 2 3 [524292, 262272, 4198400, 1048640, 262145, 28672, 448, 7] 52428800 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) p1260 (by decide) (by decide) (by decide)) c1729

theorem c1731 : goal 29 528249029 7 11 2 2 3 [262272, 4198400, 1048640, 262145, 28672, 448, 7] :=
  @splitRule 29 528249029 7 10 2 2 3 [262272, 4198400, 1048640, 262145, 28672, 448, 7] 524292 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1259 (by decide) (by decide) (by decide)) c1730

theorem c1732 : goal 29 528249541 8 11 2 2 3 [262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @pinRule 29 528249541 7 11 2 2 3 [262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 9 rfl c1731

theorem c1733 : goal 29 528251845 8 11 4 3 3 [2304, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528251845 8 10 4 3 3 [2304, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 128 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1263 (by decide) (by decide) (by decide)) p1264

theorem c1734 : goal 29 528251845 8 12 4 3 3 [262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528251845 8 11 4 3 3 [262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 2304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1732 (by decide) (by decide) (by decide)) c1733

theorem c1735 : goal 29 526153159 7 11 4 3 3 [1026, 262272, 4198400, 1048640, 262145, 28672, 448, 7] :=
  @splitRule 29 526153159 7 10 4 3 3 [1026, 262272, 4198400, 1048640, 262145, 28672, 448, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1265 (by decide) (by decide) (by decide)) p1266

theorem c1736 : goal 29 526153671 8 11 4 3 3 [1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @pinRule 29 526153671 7 11 4 3 3 [1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 9 rfl c1735

theorem c1737 : goal 29 526154951 7 9 3 2 3 [1056768, 1026, 262272, 4198400, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 526154951 7 8 3 2 3 [1056768, 1026, 262272, 4198400, 1048640, 262145, 28672, 3584, 448, 7] 16386 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1268 (by decide) (by decide) (by decide)) (expand (k' := 3) (z' := 2) (w' := 3) p1269 (by decide) (by decide) (by decide))

theorem c1738 : goal 29 526154951 7 10 3 3 3 [1026, 262272, 4198400, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 526154951 7 9 3 3 3 [1026, 262272, 4198400, 1048640, 262145, 28672, 3584, 448, 7] 1056768 (by decide +kernel) p1267 (expand (k' := 3) (z' := 3) (w' := 3) c1737 (by decide) (by decide) (by decide))

theorem c1739 : goal 29 528252103 8 10 3 3 3 [2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @pinRule 29 528252103 7 10 3 3 3 [2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 21 rfl c1738

theorem c1740 : goal 29 527982534 7 9 5 3 3 [768, 2099200, 1026, 4198400, 2097664, 1048640, 28672, 3584, 448, 7] :=
  @splitRule 29 527982534 7 8 5 3 3 [768, 2099200, 1026, 4198400, 2097664, 1048640, 28672, 3584, 448, 7] 2048 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1270 (by decide) (by decide) (by decide)) p1271

theorem c1741 : goal 29 528244678 8 9 5 3 3 [768, 2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @pinRule 29 528244678 7 9 5 3 3 [768, 2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 18 rfl c1740

theorem c1742 : goal 29 528252871 8 9 4 2 3 [8193, 768, 2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528252871 8 8 4 2 3 [8193, 768, 2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 18432 (by decide +kernel) p1272 p1273

theorem c1743 : goal 29 528252871 8 10 5 3 3 [768, 2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528252871 8 9 5 3 3 [768, 2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 8193 (by decide +kernel) c1741 (expand (k' := 5) (z' := 3) (w' := 3) c1742 (by decide) (by decide) (by decide))

theorem c1744 : goal 29 528252871 8 11 5 3 3 [2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528252871 8 10 5 3 3 [2099200, 1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 768 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1739 (by decide) (by decide) (by decide)) c1743

theorem c1745 : goal 29 528252871 8 12 5 3 3 [1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528252871 8 11 5 3 3 [1026, 262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 2099200 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1736 (by decide) (by decide) (by decide)) c1744

theorem c1746 : goal 29 528252871 8 13 5 3 3 [262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] :=
  @splitRule 29 528252871 8 12 5 3 3 [262272, 4198400, 2097664, 1048640, 262145, 28672, 3584, 448, 7] 1026 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1734 (by decide) (by decide) (by decide)) c1745

theorem c1747 : goal 29 528252879 9 13 5 3 3 [262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 528252879 8 13 5 3 3 [262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 3 rfl c1746

theorem c1748 : goal 29 536632056 8 9 3 2 3 [9437184, 17039360, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536632056 8 8 3 2 3 [9437184, 17039360, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 526336 (by decide +kernel) p1276 (expand (k' := 3) (z' := 2) (w' := 3) p1277 (by decide) (by decide) (by decide))

theorem c1749 : goal 29 536632056 8 10 4 3 3 [17039360, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536632056 8 9 4 3 3 [17039360, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 9437184 (by decide +kernel) p1275 (expand (k' := 4) (z' := 3) (w' := 3) c1748 (by decide) (by decide) (by decide))

theorem c1750 : goal 29 536632056 8 11 4 3 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] :=
  @splitRule 29 536632056 8 10 4 3 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56] 17039360 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1274 (by decide) (by decide) (by decide)) c1749

theorem c1751 : goal 29 536632057 9 11 4 3 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536632057 8 11 4 3 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 0 rfl c1750

theorem c1752 : goal 29 519600701 7 9 2 2 3 [8388609, 8196, 8388656, 4198400, 2097664, 524296, 28672, 3584, 56, 7] :=
  @splitRule 29 519600701 7 8 2 2 3 [8388609, 8196, 8388656, 4198400, 2097664, 524296, 28672, 3584, 56, 7] 4196352 (by decide +kernel) p1279 (expand (k' := 2) (z' := 2) (w' := 3) p1280 (by decide) (by decide) (by decide))

theorem c1753 : goal 29 519600701 7 10 3 2 3 [8196, 8388656, 4198400, 2097664, 524296, 28672, 3584, 56, 7] :=
  @splitRule 29 519600701 7 9 3 2 3 [8196, 8388656, 4198400, 2097664, 524296, 28672, 3584, 56, 7] 8388609 (by decide +kernel) p1278 (expand (k' := 3) (z' := 2) (w' := 3) c1752 (by decide) (by decide) (by decide))

theorem c1754 : goal 29 519862845 8 10 3 2 3 [8196, 8388656, 262272, 4198400, 2097664, 524296, 262145, 28672, 3584, 56, 7] :=
  @pinRule 29 519862845 7 10 3 2 3 [8196, 8388656, 262272, 4198400, 2097664, 524296, 262145, 28672, 3584, 56, 7] 18 rfl c1753

theorem c1755 : goal 29 519862909 9 10 3 2 3 [8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 519862909 8 10 3 2 3 [8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 6 rfl c1754

theorem c1756 : goal 29 536640253 9 9 4 2 3 [2064, 16777344, 8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536640253 9 8 4 2 3 [2064, 16777344, 8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 1064960 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p1282 (by decide) (by decide) (by decide)) p1283

theorem c1757 : goal 29 536640253 9 10 4 2 3 [16777344, 8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536640253 9 9 4 2 3 [16777344, 8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 2064 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p1281 (by decide) (by decide) (by decide)) c1756

theorem c1758 : goal 29 536640253 9 11 4 2 3 [8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536640253 9 10 4 2 3 [8196, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 16777344 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c1755 (by decide) (by decide) (by decide)) c1757

theorem c1759 : goal 29 536640253 9 12 4 3 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536640253 9 11 4 3 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 8196 (by decide +kernel) c1751 (expand (k' := 4) (z' := 3) (w' := 3) c1758 (by decide) (by decide) (by decide))

theorem c1760 : goal 29 519593966 8 9 3 2 3 [524416, 1282, 8388656, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 519593966 8 8 3 2 3 [524416, 1282, 8388656, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56, 7] 1048704 (by decide +kernel) p1285 (expand (k' := 3) (z' := 2) (w' := 3) p1286 (by decide) (by decide) (by decide))

theorem c1761 : goal 29 519593966 8 10 3 2 3 [1282, 8388656, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 519593966 8 9 3 2 3 [1282, 8388656, 4198400, 2097664, 1048640, 524296, 28672, 3584, 448, 56, 7] 524416 (by decide +kernel) p1284 c1760

theorem c1762 : goal 29 519856110 9 10 3 2 3 [1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 519856110 8 10 3 2 3 [1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 18 rfl c1761

theorem c1763 : goal 29 536629743 8 9 2 1 3 [16777217, 1282, 8388656, 262272, 4198400, 1048640, 524296, 262145, 28672, 448, 56, 7] :=
  @splitRule 29 536629743 8 8 2 1 3 [16777217, 1282, 8388656, 262272, 4198400, 1048640, 524296, 262145, 28672, 448, 56, 7] 1064960 (by decide +kernel) p1287 p1288

theorem c1764 : goal 29 536630255 9 9 2 1 3 [16777217, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536630255 8 9 2 1 3 [16777217, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 9 rfl c1763

theorem c1765 : goal 29 536633327 9 10 6 3 3 [16777217, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536633327 9 9 6 3 3 [16777217, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 3072 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c1764 (by decide) (by decide) (by decide)) p1289

theorem c1766 : goal 29 536633327 9 11 6 3 3 [1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536633327 9 10 6 3 3 [1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 16777217 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c1762 (by decide) (by decide) (by decide)) c1765

theorem c1767 : goal 29 530870199 6 9 5 3 3 [8208, 1282, 8388656, 262272, 2097664, 262145, 3584, 7] :=
  @splitRule 29 530870199 6 8 5 3 3 [8208, 1282, 8388656, 262272, 2097664, 262145, 3584, 7] 33 (by decide +kernel) p1290 (expand (k' := 5) (z' := 3) (w' := 3) p1291 (by decide) (by decide) (by decide))

theorem c1768 : goal 29 530870207 7 9 5 3 3 [8208, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 530870207 6 9 5 3 3 [8208, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] 3 rfl c1767

theorem c1769 : goal 29 530870207 6 9 6 3 3 [8208, 1282, 8388656, 262272, 2097664, 262145, 3584, 56, 7] :=
  @splitRule 29 530870207 6 8 6 3 3 [8208, 1282, 8388656, 262272, 2097664, 262145, 3584, 56, 7] 8193 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1292 (by decide) (by decide) (by decide)) p1293

theorem c1770 : goal 29 531394495 7 9 6 3 3 [524288, 8208, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] :=
  @pinRule 29 531394495 6 9 6 3 3 [524288, 8208, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] 19 rfl c1769

theorem c1771 : goal 29 531394495 7 10 6 3 3 [8208, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] :=
  @splitRule 29 531394495 7 9 6 3 3 [8208, 1282, 8388656, 262272, 2097664, 524296, 262145, 3584, 56, 7] 524288 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c1768 (by decide) (by decide) (by decide)) c1770

theorem c1772 : goal 29 531398591 8 10 6 3 3 [8208, 1282, 8388656, 262272, 4198400, 2097664, 524296, 262145, 28672, 3584, 56, 7] :=
  @pinRule 29 531398591 7 10 6 3 3 [8208, 1282, 8388656, 262272, 4198400, 2097664, 524296, 262145, 28672, 3584, 56, 7] 12 rfl c1771

theorem c1773 : goal 29 531398655 9 10 6 3 3 [8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 531398655 8 10 6 3 3 [8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 6 rfl c1772

theorem c1774 : goal 29 536641535 9 8 4 1 3 [2097156, 2105344, 5242880, 8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 7 4 1 3 [2097156, 2105344, 5242880, 8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 514 (by decide +kernel) p1296 (expand (k' := 4) (z' := 1) (w' := 3) p1297 (by decide) (by decide) (by decide))

theorem c1775 : goal 29 536641535 9 9 4 1 3 [2105344, 5242880, 8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 8 4 1 3 [2105344, 5242880, 8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 2097156 (by decide +kernel) p1295 c1774

theorem c1776 : goal 29 536641535 9 10 5 2 3 [5242880, 8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 9 5 2 3 [5242880, 8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 2105344 (by decide +kernel) p1294 (expand (k' := 5) (z' := 2) (w' := 3) c1775 (by decide) (by decide) (by decide))

theorem c1777 : goal 29 536641535 9 11 6 3 3 [8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 10 6 3 3 [8208, 1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 5242880 (by decide +kernel) c1773 (expand (k' := 6) (z' := 3) (w' := 3) c1776 (by decide) (by decide) (by decide))

theorem c1778 : goal 29 536641535 9 12 6 3 3 [1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 11 6 3 3 [1282, 8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 8208 (by decide +kernel) c1766 c1777

theorem c1779 : goal 29 536641535 9 13 7 4 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 12 7 4 3 [8388656, 262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 1282 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c1759 (by decide) (by decide) (by decide)) c1778

theorem c1780 : goal 29 536641535 9 14 8 5 3 [262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 13 8 5 3 [262272, 4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 8388656 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c1747 (by decide) (by decide) (by decide)) c1779

theorem c1781 : goal 29 536641535 9 15 8 5 3 [4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 14 8 5 3 [4198400, 2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 262272 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c1728 (by decide) (by decide) (by decide)) c1780

theorem c1782 : goal 29 536641535 9 16 8 5 3 [2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 15 8 5 3 [2097664, 1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 4198400 (by decide +kernel) c1688 c1781

theorem c1783 : goal 29 536641535 9 17 8 5 3 [1048640, 524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 16 8 5 3 [1048640, 524296, 262145, 28672, 3584, 448, 56, 7] 2097664 (by decide +kernel) c1657 c1782

theorem c1784 : goal 29 536641535 9 18 8 5 3 [524296, 262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 17 8 5 3 [524296, 262145, 28672, 3584, 448, 56, 7] 1048640 (by decide +kernel) c1613 c1783

theorem c1785 : goal 29 536641535 9 19 8 5 3 [262145, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 18 8 5 3 [262145, 28672, 3584, 448, 56, 7] 524296 (by decide +kernel) c1545 c1784

theorem c1786 : goal 29 536641535 9 20 8 5 3 [28672, 3584, 448, 56, 7] :=
  @splitRule 29 536641535 9 19 8 5 3 [28672, 3584, 448, 56, 7] 262145 (by decide +kernel) c1452 c1785

theorem c1787 : goal 29 528743936 5 11 2 2 3 [229376, 28672, 3584] :=
  @splitRule 29 528743936 5 10 2 2 3 [229376, 28672, 3584] 8389120 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1299 (by decide) (by decide) (by decide)) p1300

theorem c1788 : goal 29 528744192 6 12 2 2 3 [8388864, 229376, 28672, 3584] :=
  @pairRule 29 528744192 5 11 2 2 3 [8388864, 229376, 28672, 3584] 8 23 (by decide) rfl c1787

theorem c1789 : goal 29 528744192 6 13 2 2 3 [229376, 28672, 3584] :=
  @splitRule 29 528744192 6 12 2 2 3 [229376, 28672, 3584] 8388864 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1298 (by decide) (by decide) (by decide)) c1788

theorem c1790 : goal 29 528744320 7 14 2 2 3 [229376, 28672, 3584, 448] :=
  @pairRule 29 528744320 6 13 2 2 3 [229376, 28672, 3584, 448] 7 8 (by decide) rfl c1789

theorem c1791 : goal 29 520355680 7 11 1 1 3 [33554944, 16777248, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 520355680 7 10 1 1 3 [33554944, 16777248, 96, 229376, 28672, 3584, 448] 67112960 (by decide +kernel) p1303 p1304

theorem c1792 : goal 29 520355680 7 12 1 1 3 [16777248, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 520355680 7 11 1 1 3 [16777248, 96, 229376, 28672, 3584, 448] 33554944 (by decide +kernel) p1302 c1791

theorem c1793 : goal 29 520355680 7 13 1 1 3 [96, 229376, 28672, 3584, 448] :=
  @splitRule 29 520355680 7 12 1 1 3 [96, 229376, 28672, 3584, 448] 16777248 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1301 (by decide) (by decide) (by decide)) c1792

theorem c1794 : goal 29 411303872 6 11 0 0 3 [8388736, 229376, 28672, 3584, 448] :=
  @splitRule 29 411303872 6 10 0 0 3 [8388736, 229376, 28672, 3584, 448] 8388608 (by decide +kernel) p1306 p1307

theorem c1795 : goal 29 411303904 7 11 0 0 3 [32, 8388736, 96, 229376, 28672, 3584, 448] :=
  @pinRule 29 411303904 6 11 0 0 3 [32, 8388736, 96, 229376, 28672, 3584, 448] 5 rfl c1794

theorem c1796 : goal 29 411303904 7 12 0 0 3 [8388736, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 411303904 7 11 0 0 3 [8388736, 96, 229376, 28672, 3584, 448] 32 (by decide +kernel) p1305 c1795

theorem c1797 : goal 29 528744416 7 11 1 1 3 [288, 117440512, 8388736, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 7 10 1 1 3 [288, 117440512, 8388736, 96, 229376, 28672, 3584, 448] 320 (by decide +kernel) p1309 p1310

theorem c1798 : goal 29 528744416 7 12 1 1 3 [117440512, 8388736, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 7 11 1 1 3 [117440512, 8388736, 96, 229376, 28672, 3584, 448] 288 (by decide +kernel) p1308 c1797

theorem c1799 : goal 29 528744416 7 13 2 2 3 [8388736, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 7 12 2 2 3 [8388736, 96, 229376, 28672, 3584, 448] 117440512 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) c1796 (by decide) (by decide) (by decide)) c1798

theorem c1800 : goal 29 528744416 7 14 2 2 3 [96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 7 13 2 2 3 [96, 229376, 28672, 3584, 448] 8388736 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) c1793 (by decide) (by decide) (by decide)) c1799

theorem c1801 : goal 29 528744416 7 15 2 2 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 7 14 2 2 3 [229376, 28672, 3584, 448] 96 (by decide +kernel) c1790 c1800

theorem c1802 : goal 29 528744432 8 16 2 2 3 [229376, 28672, 3584, 448, 56] :=
  @pairRule 29 528744432 7 15 2 2 3 [229376, 28672, 3584, 448, 56] 4 5 (by decide) rfl c1801

theorem c1803 : goal 29 507772712 7 11 1 1 3 [33554944, 288, 4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 507772712 7 10 1 1 3 [33554944, 288, 4194312, 229376, 28672, 3584, 56] 67112960 (by decide +kernel) p1313 p1314

theorem c1804 : goal 29 507772712 7 12 1 1 3 [288, 4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 507772712 7 11 1 1 3 [288, 4194312, 229376, 28672, 3584, 56] 33554944 (by decide +kernel) p1312 c1803

theorem c1805 : goal 29 507772712 7 13 1 1 3 [4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 507772712 7 12 1 1 3 [4194312, 229376, 28672, 3584, 56] 288 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1311 (by decide) (by decide) (by decide)) c1804

theorem c1806 : goal 29 507772840 8 14 1 1 3 [4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 507772840 7 13 1 1 3 [4194312, 229376, 28672, 3584, 448, 56] 7 8 (by decide) rfl c1805

theorem c1807 : goal 29 490994152 7 9 1 1 3 [160, 67141632, 6144, 16777280, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 490994152 7 8 1 1 3 [160, 67141632, 6144, 16777280, 4194312, 229376, 28672, 448, 56] 4194560 (by decide +kernel) p1318 p1319

theorem c1808 : goal 29 490994152 7 10 1 1 3 [67141632, 6144, 16777280, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 490994152 7 9 1 1 3 [67141632, 6144, 16777280, 4194312, 229376, 28672, 448, 56] 160 (by decide +kernel) p1317 c1807

theorem c1809 : goal 29 490994152 7 11 1 1 3 [6144, 16777280, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 490994152 7 10 1 1 3 [6144, 16777280, 4194312, 229376, 28672, 448, 56] 67141632 (by decide +kernel) p1316 c1808

theorem c1810 : goal 29 490994152 7 12 1 1 3 [16777280, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 490994152 7 11 1 1 3 [16777280, 4194312, 229376, 28672, 448, 56] 6144 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1315 (by decide) (by decide) (by decide)) c1809

theorem c1811 : goal 29 490995176 8 13 1 1 3 [16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 490995176 7 12 1 1 3 [16777280, 4194312, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c1810

theorem c1812 : goal 29 457428968 7 9 1 1 3 [160, 49152, 33554944, 16777280, 4194312, 229376, 3584, 448, 56] :=
  @splitRule 29 457428968 7 8 1 1 3 [160, 49152, 33554944, 16777280, 4194312, 229376, 3584, 448, 56] 4194560 (by decide +kernel) p1322 p1323

theorem c1813 : goal 29 457428968 7 10 1 1 3 [49152, 33554944, 16777280, 4194312, 229376, 3584, 448, 56] :=
  @splitRule 29 457428968 7 9 1 1 3 [49152, 33554944, 16777280, 4194312, 229376, 3584, 448, 56] 160 (by decide +kernel) p1321 c1812

theorem c1814 : goal 29 457428968 7 11 1 1 3 [33554944, 16777280, 4194312, 229376, 3584, 448, 56] :=
  @splitRule 29 457428968 7 10 1 1 3 [33554944, 16777280, 4194312, 229376, 3584, 448, 56] 49152 (by decide +kernel) p1320 c1813

theorem c1815 : goal 29 457437160 8 12 1 1 3 [33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 457437160 7 11 1 1 3 [33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c1814

theorem c1816 : goal 29 524549952 7 9 1 1 3 [1280, 4227072, 67112960, 33554944, 16777280, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 7 8 1 1 3 [1280, 4227072, 67112960, 33554944, 16777280, 229376, 28672, 3584, 448] 16779264 (by decide +kernel) p1326 p1327

theorem c1817 : goal 29 524549952 7 10 1 1 3 [4227072, 67112960, 33554944, 16777280, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 7 9 1 1 3 [4227072, 67112960, 33554944, 16777280, 229376, 28672, 3584, 448] 1280 (by decide +kernel) p1325 c1816

theorem c1818 : goal 29 524549952 7 11 1 1 3 [67112960, 33554944, 16777280, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 7 10 1 1 3 [67112960, 33554944, 16777280, 229376, 28672, 3584, 448] 4227072 (by decide +kernel) p1324 c1817

theorem c1819 : goal 29 524549960 8 11 1 1 3 [67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 524549960 7 11 1 1 3 [67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 3 rfl c1818

theorem c1820 : goal 29 524451560 7 9 1 1 3 [160, 67112960, 33554944, 16777280, 4194312, 28672, 3584, 448, 56] :=
  @splitRule 29 524451560 7 8 1 1 3 [160, 67112960, 33554944, 16777280, 4194312, 28672, 3584, 448, 56] 33562624 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1328 (by decide) (by decide) (by decide)) p1329

theorem c1821 : goal 29 524517096 8 10 1 1 3 [160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 524517096 7 9 1 1 3 [160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 16 17 (by decide) rfl c1820

theorem c1822 : goal 29 520354784 7 9 2 1 3 [33024, 160, 67112960, 33554944, 16777280, 229376, 28672, 3584, 448] :=
  @splitRule 29 520354784 7 8 2 1 3 [33024, 160, 67112960, 33554944, 16777280, 229376, 28672, 3584, 448] 65792 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) p1330 (by decide) (by decide) (by decide)) p1331

theorem c1823 : goal 29 520354792 8 9 2 1 3 [33024, 160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 520354792 7 9 2 1 3 [33024, 160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 3 rfl c1822

theorem c1824 : goal 29 524550120 8 9 1 1 3 [4195328, 33024, 160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 8 1 1 3 [4195328, 33024, 160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 9216 (by decide +kernel) p1332 p1333

theorem c1825 : goal 29 524550120 8 10 2 1 3 [33024, 160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 9 2 1 3 [33024, 160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 4195328 (by decide +kernel) c1823 (expand (k' := 2) (z' := 1) (w' := 3) c1824 (by decide) (by decide) (by decide))

theorem c1826 : goal 29 524550120 8 11 2 1 3 [160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 10 2 1 3 [160, 67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 33024 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1821 (by decide) (by decide) (by decide)) c1825

theorem c1827 : goal 29 524550120 8 12 2 1 3 [67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 11 2 1 3 [67112960, 33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 160 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1819 (by decide) (by decide) (by decide)) c1826

theorem c1828 : goal 29 524550120 8 13 2 1 3 [33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 12 2 1 3 [33554944, 16777280, 4194312, 229376, 28672, 3584, 448, 56] 67112960 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1815 (by decide) (by decide) (by decide)) c1827

theorem c1829 : goal 29 524550120 8 14 2 1 3 [16777280, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 13 2 1 3 [16777280, 4194312, 229376, 28672, 3584, 448, 56] 33554944 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1811 (by decide) (by decide) (by decide)) c1828

theorem c1830 : goal 29 524550120 8 15 2 1 3 [4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 524550120 8 14 2 1 3 [4194312, 229376, 28672, 3584, 448, 56] 16777280 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1806 (by decide) (by decide) (by decide)) c1829

theorem c1831 : goal 29 411303480 6 11 0 0 3 [8388624, 229376, 28672, 3584, 56] :=
  @splitRule 29 411303480 6 10 0 0 3 [8388624, 229376, 28672, 3584, 56] 8388608 (by decide +kernel) p1335 p1336

theorem c1832 : goal 29 415497784 7 11 0 0 3 [4194304, 8388624, 4194312, 229376, 28672, 3584, 56] :=
  @pinRule 29 415497784 6 11 0 0 3 [4194304, 8388624, 4194312, 229376, 28672, 3584, 56] 22 rfl c1831

theorem c1833 : goal 29 415497784 7 12 0 0 3 [8388624, 4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 415497784 7 11 0 0 3 [8388624, 4194312, 229376, 28672, 3584, 56] 4194304 (by decide +kernel) p1334 c1832

theorem c1834 : goal 29 516161336 7 11 1 1 3 [4194336, 100663552, 8388624, 4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 516161336 7 10 1 1 3 [4194336, 100663552, 8388624, 4194312, 229376, 28672, 3584, 56] 40 (by decide +kernel) p1338 p1339

theorem c1835 : goal 29 516161336 7 12 1 1 3 [100663552, 8388624, 4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 516161336 7 11 1 1 3 [100663552, 8388624, 4194312, 229376, 28672, 3584, 56] 4194336 (by decide +kernel) p1337 c1834

theorem c1836 : goal 29 516161336 7 13 2 2 3 [8388624, 4194312, 229376, 28672, 3584, 56] :=
  @splitRule 29 516161336 7 12 2 2 3 [8388624, 4194312, 229376, 28672, 3584, 56] 100663552 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 3) c1833 (by decide) (by decide) (by decide)) c1835

theorem c1837 : goal 29 516161464 8 14 2 2 3 [8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 516161464 7 13 2 2 3 [8388624, 4194312, 229376, 28672, 3584, 448, 56] 7 8 (by decide) rfl c1836

theorem c1838 : goal 29 532922840 6 10 2 2 3 [16777280, 8388624, 4194312, 229376, 448, 56] :=
  @splitRule 29 532922840 6 9 2 2 3 [16777280, 8388624, 4194312, 229376, 448, 56] 49152 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1340 (by decide) (by decide) (by decide)) p1341

theorem c1839 : goal 29 532931032 7 11 2 2 3 [16777280, 8388624, 4194312, 229376, 28672, 448, 56] :=
  @pairRule 29 532931032 6 10 2 2 3 [16777280, 8388624, 4194312, 229376, 28672, 448, 56] 13 14 (by decide) rfl c1838

theorem c1840 : goal 29 532937176 7 10 2 2 3 [2176, 6144, 16777280, 8388624, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 532937176 7 9 2 2 3 [2176, 6144, 16777280, 8388624, 4194312, 229376, 28672, 448, 56] 33554560 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1343 (by decide) (by decide) (by decide)) p1344

theorem c1841 : goal 29 532937176 7 11 2 2 3 [6144, 16777280, 8388624, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 532937176 7 10 2 2 3 [6144, 16777280, 8388624, 4194312, 229376, 28672, 448, 56] 2176 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1342 (by decide) (by decide) (by decide)) c1840

theorem c1842 : goal 29 532937176 7 12 2 2 3 [16777280, 8388624, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 532937176 7 11 2 2 3 [16777280, 8388624, 4194312, 229376, 28672, 448, 56] 6144 (by decide +kernel) c1839 c1841

theorem c1843 : goal 29 532938200 8 13 2 2 3 [16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 532938200 7 12 2 2 3 [16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c1842

theorem c1844 : goal 29 532926328 7 11 2 1 3 [544, 16777280, 8388624, 4194312, 229376, 3584, 448, 56] :=
  @splitRule 29 532926328 7 10 2 1 3 [544, 16777280, 8388624, 4194312, 229376, 3584, 448, 56] 1056 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) p1345 (by decide) (by decide) (by decide)) p1346

theorem c1845 : goal 29 532934520 8 12 2 1 3 [544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 532934520 7 11 2 1 3 [544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c1844

theorem c1846 : goal 29 532839416 7 9 2 2 3 [4325376, 4224, 544, 16777280, 8388624, 4194312, 28672, 3584, 448, 56] :=
  @splitRule 29 532839416 7 8 2 2 3 [4325376, 4224, 544, 16777280, 8388624, 4194312, 28672, 3584, 448, 56] 8396800 (by decide +kernel) p1348 (expand (k' := 2) (z' := 2) (w' := 3) p1349 (by decide) (by decide) (by decide))

theorem c1847 : goal 29 532839416 7 10 2 2 3 [4224, 544, 16777280, 8388624, 4194312, 28672, 3584, 448, 56] :=
  @splitRule 29 532839416 7 9 2 2 3 [4224, 544, 16777280, 8388624, 4194312, 28672, 3584, 448, 56] 4325376 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1347 (by decide) (by decide) (by decide)) c1846

theorem c1848 : goal 29 532904952 8 11 2 2 3 [4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 532904952 7 10 2 2 3 [4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 16 17 (by decide) rfl c1847

theorem c1849 : goal 29 532872664 7 10 1 1 3 [33792, 4224, 16777280, 8388624, 4194312, 229376, 28672, 448, 56] :=
  @splitRule 29 532872664 7 9 1 1 3 [33792, 4224, 16777280, 8388624, 4194312, 229376, 28672, 448, 56] 4194560 (by decide +kernel) p1350 p1351

theorem c1850 : goal 29 532873176 8 10 1 1 3 [33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 532873176 7 10 1 1 3 [33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 9 rfl c1849

theorem c1851 : goal 29 532938744 8 9 3 1 3 [37748736, 65568, 33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 8 3 1 3 [37748736, 65568, 33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 8388616 (by decide +kernel) (expand (k' := 3) (z' := 1) (w' := 3) p1353 (by decide) (by decide) (by decide)) p1354

theorem c1852 : goal 29 532938744 8 10 3 1 3 [65568, 33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 9 3 1 3 [65568, 33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 37748736 (by decide +kernel) (expand (k' := 3) (z' := 1) (w' := 3) p1352 (by decide) (by decide) (by decide)) c1851

theorem c1853 : goal 29 532938744 8 11 3 1 3 [33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 10 3 1 3 [33792, 4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 65568 (by decide +kernel) (expand (k' := 3) (z' := 1) (w' := 3) c1850 (by decide) (by decide) (by decide)) c1852

theorem c1854 : goal 29 532938744 8 12 3 2 3 [4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 11 3 2 3 [4224, 544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 33792 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1848 (by decide) (by decide) (by decide)) (expand (k' := 3) (z' := 2) (w' := 3) c1853 (by decide) (by decide) (by decide))

theorem c1855 : goal 29 532938744 8 13 3 2 3 [544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 12 3 2 3 [544, 16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 4224 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1845 (by decide) (by decide) (by decide)) c1854

theorem c1856 : goal 29 532938744 8 14 3 2 3 [16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 13 3 2 3 [16777280, 8388624, 4194312, 229376, 28672, 3584, 448, 56] 544 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1843 (by decide) (by decide) (by decide)) c1855

theorem c1857 : goal 29 532938744 8 15 3 2 3 [8388624, 4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 14 3 2 3 [8388624, 4194312, 229376, 28672, 3584, 448, 56] 16777280 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1837 (by decide) (by decide) (by decide)) c1856

theorem c1858 : goal 29 532938744 8 16 3 2 3 [4194312, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 15 3 2 3 [4194312, 229376, 28672, 3584, 448, 56] 8388624 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1830 (by decide) (by decide) (by decide)) c1857

theorem c1859 : goal 29 532938744 8 17 3 2 3 [229376, 28672, 3584, 448, 56] :=
  @splitRule 29 532938744 8 16 3 2 3 [229376, 28672, 3584, 448, 56] 4194312 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1802 (by decide) (by decide) (by decide)) c1858

theorem c1860 : goal 29 528744192 5 10 2 2 3 [768, 229376, 28672, 3584] :=
  @splitRule 29 528744192 5 9 2 2 3 [768, 229376, 28672, 3584] 8392704 (by decide +kernel) p1356 (expand (k' := 2) (z' := 2) (w' := 3) p1357 (by decide) (by decide) (by decide))

theorem c1861 : goal 29 528744192 5 11 2 2 3 [229376, 28672, 3584] :=
  @splitRule 29 528744192 5 10 2 2 3 [229376, 28672, 3584] 768 (by decide +kernel) p1355 c1860

theorem c1862 : goal 29 528744320 6 12 2 2 3 [229376, 28672, 3584, 448] :=
  @pairRule 29 528744320 5 11 2 2 3 [229376, 28672, 3584, 448] 7 8 (by decide) rfl c1861

theorem c1863 : goal 29 520354272 5 10 2 2 3 [96, 229376, 28672, 448] :=
  @splitRule 29 520354272 5 9 2 2 3 [96, 229376, 28672, 448] 6144 (by decide +kernel) p1358 (expand (k' := 2) (z' := 2) (w' := 3) p1359 (by decide) (by decide) (by decide))

theorem c1864 : goal 29 520355296 6 11 2 2 3 [96, 229376, 28672, 3584, 448] :=
  @pairRule 29 520355296 5 10 2 2 3 [96, 229376, 28672, 3584, 448] 10 11 (by decide) rfl c1863

theorem c1865 : goal 29 528744416 6 10 3 2 3 [16778368, 8389120, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 6 9 3 2 3 [16778368, 8389120, 96, 229376, 28672, 3584, 448] 1280 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1361 (by decide) (by decide) (by decide)) p1362

theorem c1866 : goal 29 528744416 6 11 4 3 3 [8389120, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 6 10 4 3 3 [8389120, 96, 229376, 28672, 3584, 448] 16778368 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1360 (by decide) (by decide) (by decide)) c1865

theorem c1867 : goal 29 528744416 6 12 4 3 3 [96, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 6 11 4 3 3 [96, 229376, 28672, 3584, 448] 8389120 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1864 (by decide) (by decide) (by decide)) c1866

theorem c1868 : goal 29 528744416 6 13 4 3 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 528744416 6 12 4 3 3 [229376, 28672, 3584, 448] 96 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c1862 (by decide) (by decide) (by decide)) c1867

theorem c1869 : goal 29 528744432 7 14 4 3 3 [229376, 28672, 3584, 448, 56] :=
  @pairRule 29 528744432 6 13 4 3 3 [229376, 28672, 3584, 448, 56] 4 5 (by decide) rfl c1868

theorem c1870 : goal 29 530841384 6 11 3 2 3 [768, 2097160, 229376, 28672, 3584, 56] :=
  @splitRule 29 530841384 6 10 3 2 3 [768, 2097160, 229376, 28672, 3584, 56] 288 (by decide +kernel) p1364 p1365

theorem c1871 : goal 29 530841384 6 12 3 2 3 [2097160, 229376, 28672, 3584, 56] :=
  @splitRule 29 530841384 6 11 3 2 3 [2097160, 229376, 28672, 3584, 56] 768 (by decide +kernel) p1363 c1870

theorem c1872 : goal 29 530841512 7 13 3 2 3 [2097160, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 530841512 6 12 3 2 3 [2097160, 229376, 28672, 3584, 448, 56] 7 8 (by decide) rfl c1871

theorem c1873 : goal 29 530840024 6 11 3 2 3 [80, 2097160, 229376, 28672, 448, 56] :=
  @splitRule 29 530840024 6 10 3 2 3 [80, 2097160, 229376, 28672, 448, 56] 384 (by decide +kernel) p1366 p1367

theorem c1874 : goal 29 530841048 7 12 3 2 3 [80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 530841048 6 11 3 2 3 [80, 2097160, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c1873

theorem c1875 : goal 29 530829176 6 10 4 3 3 [544, 80, 2097160, 229376, 3584, 448, 56] :=
  @splitRule 29 530829176 6 9 4 3 3 [544, 80, 2097160, 229376, 3584, 448, 56] 1040 (by decide +kernel) p1368 p1369

theorem c1876 : goal 29 530837368 7 11 4 3 3 [544, 80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 530837368 6 10 4 3 3 [544, 80, 2097160, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c1875

theorem c1877 : goal 29 530841256 6 9 4 3 3 [40960, 4224, 544, 2097160, 229376, 28672, 3584, 56] :=
  @splitRule 29 530841256 6 8 4 3 3 [40960, 4224, 544, 2097160, 229376, 28672, 3584, 56] 1152 (by decide +kernel) p1371 (expand (k' := 4) (z' := 3) (w' := 3) p1372 (by decide) (by decide) (by decide))

theorem c1878 : goal 29 530841320 7 9 4 3 3 [40960, 4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 530841320 6 9 4 3 3 [40960, 4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] 6 rfl c1877

theorem c1879 : goal 29 530841592 7 9 5 2 3 [272, 40960, 4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 8 5 2 3 [272, 40960, 4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] 4096 (by decide +kernel) (expand (k' := 5) (z' := 2) (w' := 3) p1373 (by decide) (by decide) (by decide)) p1374

theorem c1880 : goal 29 530841592 7 10 5 3 3 [40960, 4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 9 5 3 3 [40960, 4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] 272 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1878 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 3) (w' := 3) c1879 (by decide) (by decide) (by decide))

theorem c1881 : goal 29 530841592 7 11 5 3 3 [4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 10 5 3 3 [4224, 544, 80, 2097160, 229376, 28672, 3584, 448, 56] 40960 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1370 (by decide) (by decide) (by decide)) c1880

theorem c1882 : goal 29 530841592 7 12 5 3 3 [544, 80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 11 5 3 3 [544, 80, 2097160, 229376, 28672, 3584, 448, 56] 4224 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1876 (by decide) (by decide) (by decide)) c1881

theorem c1883 : goal 29 530841592 7 13 5 3 3 [80, 2097160, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 12 5 3 3 [80, 2097160, 229376, 28672, 3584, 448, 56] 544 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1874 (by decide) (by decide) (by decide)) c1882

theorem c1884 : goal 29 530841592 7 14 5 3 3 [2097160, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 13 5 3 3 [2097160, 229376, 28672, 3584, 448, 56] 80 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1872 (by decide) (by decide) (by decide)) c1883

theorem c1885 : goal 29 530841592 7 15 5 3 3 [229376, 28672, 3584, 448, 56] :=
  @splitRule 29 530841592 7 14 5 3 3 [229376, 28672, 3584, 448, 56] 2097160 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c1869 (by decide) (by decide) (by decide)) c1884

theorem c1886 : goal 29 531890168 8 16 5 3 3 [3145732, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 531890168 7 15 5 3 3 [3145732, 229376, 28672, 3584, 448, 56] 20 21 (by decide) rfl c1885

theorem c1887 : goal 29 520355584 5 11 2 2 3 [229376, 28672, 3584] :=
  @splitRule 29 520355584 5 10 2 2 3 [229376, 28672, 3584] 768 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1299 (by decide) (by decide) (by decide)) p1375

theorem c1888 : goal 29 520355712 6 12 2 2 3 [229376, 28672, 3584, 448] :=
  @pairRule 29 520355712 5 11 2 2 3 [229376, 28672, 3584, 448] 7 8 (by decide) rfl c1887

theorem c1889 : goal 29 528744384 6 10 2 2 3 [8389632, 16777728, 8388672, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744384 6 9 2 2 3 [8389632, 16777728, 8388672, 229376, 28672, 3584, 448] 33555456 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1378 (by decide) (by decide) (by decide)) p1379

theorem c1890 : goal 29 528744384 6 11 2 2 3 [16777728, 8388672, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744384 6 10 2 2 3 [16777728, 8388672, 229376, 28672, 3584, 448] 8389632 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1377 (by decide) (by decide) (by decide)) c1889

theorem c1891 : goal 29 528744384 6 12 2 2 3 [8388672, 229376, 28672, 3584, 448] :=
  @splitRule 29 528744384 6 11 2 2 3 [8388672, 229376, 28672, 3584, 448] 16777728 (by decide +kernel) p1376 c1890

theorem c1892 : goal 29 528744384 6 13 2 2 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 528744384 6 12 2 2 3 [229376, 28672, 3584, 448] 8388672 (by decide +kernel) c1888 c1891

theorem c1893 : goal 29 528744388 7 13 2 2 3 [4194308, 3145732, 229376, 28672, 3584, 448] :=
  @pinRule 29 528744388 6 13 2 2 3 [4194308, 3145732, 229376, 28672, 3584, 448] 2 rfl c1892

theorem c1894 : goal 29 532938688 5 11 4 3 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 532938688 5 10 4 3 3 [229376, 28672, 3584, 448] 12582976 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1380 (by decide) (by decide) (by decide)) (expand (k' := 3) (z' := 2) (w' := 3) p1381 (by decide) (by decide) (by decide))

theorem c1895 : goal 29 532938720 6 12 4 3 3 [6291488, 229376, 28672, 3584, 448] :=
  @pairRule 29 532938720 5 11 4 3 3 [6291488, 229376, 28672, 3584, 448] 5 22 (by decide) rfl c1894

theorem c1896 : goal 29 532938724 7 12 4 3 3 [6291488, 4194308, 3145732, 229376, 28672, 3584, 448] :=
  @pinRule 29 532938724 6 12 4 3 3 [6291488, 4194308, 3145732, 229376, 28672, 3584, 448] 2 rfl c1895

theorem c1897 : goal 29 532938720 5 11 5 4 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 532938720 5 10 5 4 3 [229376, 28672, 3584, 448] 4194400 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1382 (by decide) (by decide) (by decide)) p1383

theorem c1898 : goal 29 532938724 6 12 5 4 3 [4194308, 229376, 28672, 3584, 448] :=
  @pairRule 29 532938724 5 11 5 4 3 [4194308, 229376, 28672, 3584, 448] 2 22 (by decide) rfl c1897

theorem c1899 : goal 29 535035876 7 12 5 4 3 [2097152, 6291488, 4194308, 3145732, 229376, 28672, 3584, 448] :=
  @pinRule 29 535035876 6 12 5 4 3 [2097152, 6291488, 4194308, 3145732, 229376, 28672, 3584, 448] 21 rfl c1898

theorem c1900 : goal 29 535035876 7 13 5 4 3 [6291488, 4194308, 3145732, 229376, 28672, 3584, 448] :=
  @splitRule 29 535035876 7 12 5 4 3 [6291488, 4194308, 3145732, 229376, 28672, 3584, 448] 2097152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c1896 (by decide) (by decide) (by decide)) c1899

theorem c1901 : goal 29 535035876 7 14 6 5 3 [4194308, 3145732, 229376, 28672, 3584, 448] :=
  @splitRule 29 535035876 7 13 6 5 3 [4194308, 3145732, 229376, 28672, 3584, 448] 6291488 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 3) c1893 (by decide) (by decide) (by decide)) c1900

theorem c1902 : goal 29 535035892 8 15 6 5 3 [4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 535035892 7 14 6 5 3 [4194308, 3145732, 229376, 28672, 3584, 448, 56] 4 5 (by decide) rfl c1901

theorem c1903 : goal 29 535035884 8 14 6 5 3 [1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 535035884 7 14 6 5 3 [1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 3 rfl c1901

theorem c1904 : goal 29 532938740 7 13 5 4 3 [4194308, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 532938740 6 12 5 4 3 [4194308, 229376, 28672, 3584, 448, 56] 4 5 (by decide) rfl c1898

theorem c1905 : goal 29 533987316 8 13 5 4 3 [1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 533987316 7 13 5 4 3 [1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 20 rfl c1904

theorem c1906 : goal 29 535035840 5 11 5 4 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 535035840 5 10 5 4 3 [229376, 28672, 3584, 448] 6291520 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1382 (by decide) (by decide) (by decide)) p1384

theorem c1907 : goal 29 535035844 6 12 5 4 3 [4194308, 229376, 28672, 3584, 448] :=
  @pairRule 29 535035844 5 11 5 4 3 [4194308, 229376, 28672, 3584, 448] 2 22 (by decide) rfl c1906

theorem c1908 : goal 29 536084420 7 12 5 4 3 [1048592, 4194308, 3145732, 229376, 28672, 3584, 448] :=
  @pinRule 29 536084420 6 12 5 4 3 [1048592, 4194308, 3145732, 229376, 28672, 3584, 448] 20 rfl c1907

theorem c1909 : goal 29 536084428 8 12 5 4 3 [2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 536084428 7 12 5 4 3 [2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 3 rfl c1908

theorem c1910 : goal 29 535035900 8 10 5 3 3 [96, 48, 2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 535035900 7 10 5 3 3 [96, 48, 2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 3 rfl p1386

theorem c1911 : goal 29 536084476 8 11 5 3 3 [96, 48, 2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 10 5 3 3 [96, 48, 2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 1048576 (by decide +kernel) c1910 (expand (k' := 5) (z' := 3) (w' := 3) p1387 (by decide) (by decide) (by decide))

theorem c1912 : goal 29 536084476 8 12 5 3 3 [48, 2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 11 5 3 3 [48, 2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 96 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1385 (by decide) (by decide) (by decide)) c1911

theorem c1913 : goal 29 536084476 8 13 5 4 3 [2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 12 5 4 3 [2097160, 1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 48 (by decide +kernel) c1909 (expand (k' := 5) (z' := 4) (w' := 3) c1912 (by decide) (by decide) (by decide))

theorem c1914 : goal 29 536084476 8 14 5 4 3 [1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 13 5 4 3 [1048592, 1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 2097160 (by decide +kernel) c1905 c1913

theorem c1915 : goal 29 536084476 8 15 6 5 3 [1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 14 6 5 3 [1048584, 4194308, 3145732, 229376, 28672, 3584, 448, 56] 1048592 (by decide +kernel) c1903 (expand (k' := 6) (z' := 5) (w' := 3) c1914 (by decide) (by decide) (by decide))

theorem c1916 : goal 29 536084476 8 16 6 5 3 [4194308, 3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 15 6 5 3 [4194308, 3145732, 229376, 28672, 3584, 448, 56] 1048584 (by decide +kernel) c1902 c1915

theorem c1917 : goal 29 536084476 8 17 6 5 3 [3145732, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 16 6 5 3 [3145732, 229376, 28672, 3584, 448, 56] 4194308 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c1886 (by decide) (by decide) (by decide)) c1916

theorem c1918 : goal 29 536084476 8 18 7 6 3 [229376, 28672, 3584, 448, 56] :=
  @splitRule 29 536084476 8 17 7 6 3 [229376, 28672, 3584, 448, 56] 3145732 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 3) c1859 (by decide) (by decide) (by decide)) c1917

theorem c1919 : goal 29 536084478 9 19 7 6 3 [229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 536084478 8 18 7 6 3 [229376, 28672, 3584, 448, 56, 7] 1 2 (by decide) rfl c1918

theorem c1920 : goal 29 504102661 7 11 1 1 3 [33554944, 260, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 504102661 7 10 1 1 3 [33554944, 260, 786433, 229376, 28672, 3584, 7] 67112960 (by decide +kernel) p1390 p1391

theorem c1921 : goal 29 504102661 7 12 1 1 3 [260, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 504102661 7 11 1 1 3 [260, 786433, 229376, 28672, 3584, 7] 33554944 (by decide +kernel) p1389 c1920

theorem c1922 : goal 29 504102661 7 13 1 1 3 [786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 504102661 7 12 1 1 3 [786433, 229376, 28672, 3584, 7] 260 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1388 (by decide) (by decide) (by decide)) c1921

theorem c1923 : goal 29 504102789 8 14 1 1 3 [786433, 229376, 28672, 3584, 448, 7] :=
  @pairRule 29 504102789 7 13 1 1 3 [786433, 229376, 28672, 3584, 448, 7] 7 8 (by decide) rfl c1922

theorem c1924 : goal 29 470546917 7 9 3 2 3 [132, 67141632, 6144, 96, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 470546917 7 8 3 2 3 [132, 67141632, 6144, 96, 786433, 229376, 28672, 448, 7] 288 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1395 (by decide) (by decide) (by decide)) p1396

theorem c1925 : goal 29 470546917 7 10 3 2 3 [67141632, 6144, 96, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 470546917 7 9 3 2 3 [67141632, 6144, 96, 786433, 229376, 28672, 448, 7] 132 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1394 (by decide) (by decide) (by decide)) c1924

theorem c1926 : goal 29 470546917 7 11 3 2 3 [6144, 96, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 470546917 7 10 3 2 3 [6144, 96, 786433, 229376, 28672, 448, 7] 67141632 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1393 (by decide) (by decide) (by decide)) c1925

theorem c1927 : goal 29 470546917 7 12 3 2 3 [96, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 470546917 7 11 3 2 3 [96, 786433, 229376, 28672, 448, 7] 6144 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1392 (by decide) (by decide) (by decide)) c1926

theorem c1928 : goal 29 470547941 8 13 3 2 3 [96, 786433, 229376, 28672, 3584, 448, 7] :=
  @pairRule 29 470547941 7 12 3 2 3 [96, 786433, 229376, 28672, 3584, 448, 7] 10 11 (by decide) rfl c1927

theorem c1929 : goal 29 436981733 7 9 3 2 3 [132, 49152, 33554944, 96, 786433, 229376, 3584, 448, 7] :=
  @splitRule 29 436981733 7 8 3 2 3 [132, 49152, 33554944, 96, 786433, 229376, 3584, 448, 7] 288 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1399 (by decide) (by decide) (by decide)) p1400

theorem c1930 : goal 29 436981733 7 10 3 2 3 [49152, 33554944, 96, 786433, 229376, 3584, 448, 7] :=
  @splitRule 29 436981733 7 9 3 2 3 [49152, 33554944, 96, 786433, 229376, 3584, 448, 7] 132 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1398 (by decide) (by decide) (by decide)) c1929

theorem c1931 : goal 29 436981733 7 11 3 2 3 [33554944, 96, 786433, 229376, 3584, 448, 7] :=
  @splitRule 29 436981733 7 10 3 2 3 [33554944, 96, 786433, 229376, 3584, 448, 7] 49152 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1397 (by decide) (by decide) (by decide)) c1930

theorem c1932 : goal 29 436989925 8 12 3 2 3 [33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @pairRule 29 436989925 7 11 3 2 3 [33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 13 14 (by decide) rfl c1931

theorem c1933 : goal 29 504102752 7 9 1 1 3 [1056, 557056, 67112960, 33554944, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 504102752 7 8 1 1 3 [1056, 557056, 67112960, 33554944, 96, 229376, 28672, 3584, 448] 2304 (by decide +kernel) p1403 p1404

theorem c1934 : goal 29 504102752 7 10 1 1 3 [557056, 67112960, 33554944, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 504102752 7 9 1 1 3 [557056, 67112960, 33554944, 96, 229376, 28672, 3584, 448] 1056 (by decide +kernel) p1402 c1933

theorem c1935 : goal 29 504102752 7 11 1 1 3 [67112960, 33554944, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 504102752 7 10 1 1 3 [67112960, 33554944, 96, 229376, 28672, 3584, 448] 557056 (by decide +kernel) p1401 c1934

theorem c1936 : goal 29 504102753 8 11 1 1 3 [67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 504102753 7 11 1 1 3 [67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 0 rfl c1935

theorem c1937 : goal 29 504004325 7 9 1 1 3 [132, 67112960, 33554944, 96, 786433, 28672, 3584, 448, 7] :=
  @splitRule 29 504004325 7 8 1 1 3 [132, 67112960, 33554944, 96, 786433, 28672, 3584, 448, 7] 33562624 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1405 (by decide) (by decide) (by decide)) p1406

theorem c1938 : goal 29 504069861 8 10 1 1 3 [132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @pairRule 29 504069861 7 9 1 1 3 [132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 16 17 (by decide) rfl c1937

theorem c1939 : goal 29 503577572 7 9 2 1 3 [33024, 132, 67112960, 33554944, 96, 229376, 28672, 3584, 448] :=
  @splitRule 29 503577572 7 8 2 1 3 [33024, 132, 67112960, 33554944, 96, 229376, 28672, 3584, 448] 65792 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) p1407 (by decide) (by decide) (by decide)) p1408

theorem c1940 : goal 29 503577573 8 9 2 1 3 [33024, 132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 503577573 7 9 2 1 3 [33024, 132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 0 rfl c1939

theorem c1941 : goal 29 504102885 8 9 1 1 3 [525312, 33024, 132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 8 1 1 3 [525312, 33024, 132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 9216 (by decide +kernel) p1409 p1410

theorem c1942 : goal 29 504102885 8 10 2 1 3 [33024, 132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 9 2 1 3 [33024, 132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 525312 (by decide +kernel) c1940 (expand (k' := 2) (z' := 1) (w' := 3) c1941 (by decide) (by decide) (by decide))

theorem c1943 : goal 29 504102885 8 11 2 1 3 [132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 10 2 1 3 [132, 67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 33024 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1938 (by decide) (by decide) (by decide)) c1942

theorem c1944 : goal 29 504102885 8 12 2 1 3 [67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 11 2 1 3 [67112960, 33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 132 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1936 (by decide) (by decide) (by decide)) c1943

theorem c1945 : goal 29 504102885 8 13 3 2 3 [33554944, 96, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 12 3 2 3 [33554944, 96, 786433, 229376, 28672, 3584, 448, 7] 67112960 (by decide +kernel) c1932 (expand (k' := 3) (z' := 2) (w' := 3) c1944 (by decide) (by decide) (by decide))

theorem c1946 : goal 29 504102885 8 14 3 2 3 [96, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 13 3 2 3 [96, 786433, 229376, 28672, 3584, 448, 7] 33554944 (by decide +kernel) c1928 c1945

theorem c1947 : goal 29 504102885 8 15 3 2 3 [786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 504102885 8 14 3 2 3 [786433, 229376, 28672, 3584, 448, 7] 96 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1923 (by decide) (by decide) (by decide)) c1946

theorem c1948 : goal 29 504102901 9 16 3 2 3 [786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 504102901 8 15 3 2 3 [786433, 229376, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl c1947

theorem c1949 : goal 29 487323709 7 9 1 1 3 [20, 67141632, 6144, 16777224, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 487323709 7 8 1 1 3 [20, 67141632, 6144, 16777224, 786433, 229376, 28672, 56, 7] 524320 (by decide +kernel) p1414 p1415

theorem c1950 : goal 29 487323709 7 10 1 1 3 [67141632, 6144, 16777224, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 487323709 7 9 1 1 3 [67141632, 6144, 16777224, 786433, 229376, 28672, 56, 7] 20 (by decide +kernel) p1413 c1949

theorem c1951 : goal 29 487323709 7 11 1 1 3 [6144, 16777224, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 487323709 7 10 1 1 3 [6144, 16777224, 786433, 229376, 28672, 56, 7] 67141632 (by decide +kernel) p1412 c1950

theorem c1952 : goal 29 487323709 7 12 1 1 3 [16777224, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 487323709 7 11 1 1 3 [16777224, 786433, 229376, 28672, 56, 7] 6144 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1411 (by decide) (by decide) (by decide)) c1951

theorem c1953 : goal 29 487324733 8 13 1 1 3 [16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @pairRule 29 487324733 7 12 1 1 3 [16777224, 786433, 229376, 28672, 3584, 56, 7] 10 11 (by decide) rfl c1952

theorem c1954 : goal 29 420204349 7 9 1 1 3 [20, 49152, 768, 16777224, 786433, 229376, 3584, 56, 7] :=
  @splitRule 29 420204349 7 8 1 1 3 [20, 49152, 768, 16777224, 786433, 229376, 3584, 56, 7] 524320 (by decide +kernel) p1418 p1419

theorem c1955 : goal 29 420204349 7 10 1 1 3 [49152, 768, 16777224, 786433, 229376, 3584, 56, 7] :=
  @splitRule 29 420204349 7 9 1 1 3 [49152, 768, 16777224, 786433, 229376, 3584, 56, 7] 20 (by decide +kernel) p1417 c1954

theorem c1956 : goal 29 420204349 7 11 1 1 3 [768, 16777224, 786433, 229376, 3584, 56, 7] :=
  @splitRule 29 420204349 7 10 1 1 3 [768, 16777224, 786433, 229376, 3584, 56, 7] 49152 (by decide +kernel) p1416 c1955

theorem c1957 : goal 29 420212541 8 12 1 1 3 [768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @pairRule 29 420212541 7 11 1 1 3 [768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 13 14 (by decide) rfl c1956

theorem c1958 : goal 29 487325480 7 9 3 2 3 [1056, 557056, 67112960, 768, 16777224, 229376, 28672, 3584, 56] :=
  @splitRule 29 487325480 7 8 3 2 3 [1056, 557056, 67112960, 768, 16777224, 229376, 28672, 3584, 56] 2304 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1422 (by decide) (by decide) (by decide)) p1423

theorem c1959 : goal 29 487325480 7 10 3 2 3 [557056, 67112960, 768, 16777224, 229376, 28672, 3584, 56] :=
  @splitRule 29 487325480 7 9 3 2 3 [557056, 67112960, 768, 16777224, 229376, 28672, 3584, 56] 1056 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1421 (by decide) (by decide) (by decide)) c1958

theorem c1960 : goal 29 487325480 7 11 3 2 3 [67112960, 768, 16777224, 229376, 28672, 3584, 56] :=
  @splitRule 29 487325480 7 10 3 2 3 [67112960, 768, 16777224, 229376, 28672, 3584, 56] 557056 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1420 (by decide) (by decide) (by decide)) c1959

theorem c1961 : goal 29 487325481 8 11 3 2 3 [67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 487325481 7 11 3 2 3 [67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 0 rfl c1960

theorem c1962 : goal 29 487227165 7 9 1 1 3 [20, 67112960, 768, 16777224, 786433, 28672, 3584, 56, 7] :=
  @splitRule 29 487227165 7 8 1 1 3 [20, 67112960, 768, 16777224, 786433, 28672, 3584, 56, 7] 8448 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1424 (by decide) (by decide) (by decide)) p1425

theorem c1963 : goal 29 487292701 8 10 1 1 3 [20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @pairRule 29 487292701 7 9 1 1 3 [20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 16 17 (by decide) rfl c1962

theorem c1964 : goal 29 486800188 7 9 2 1 3 [32800, 20, 67112960, 768, 16777224, 229376, 28672, 3584, 56] :=
  @splitRule 29 486800188 7 8 2 1 3 [32800, 20, 67112960, 768, 16777224, 229376, 28672, 3584, 56] 65568 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) p1426 (by decide) (by decide) (by decide)) p1427

theorem c1965 : goal 29 486800189 8 9 2 1 3 [32800, 20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 486800189 7 9 2 1 3 [32800, 20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 0 rfl c1964

theorem c1966 : goal 29 487325501 8 9 1 1 3 [525312, 32800, 20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 487325501 8 8 1 1 3 [525312, 32800, 20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 9216 (by decide +kernel) p1428 p1429

theorem c1967 : goal 29 487325501 8 10 2 1 3 [32800, 20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 487325501 8 9 2 1 3 [32800, 20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 525312 (by decide +kernel) c1965 (expand (k' := 2) (z' := 1) (w' := 3) c1966 (by decide) (by decide) (by decide))

theorem c1968 : goal 29 487325501 8 11 2 1 3 [20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 487325501 8 10 2 1 3 [20, 67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 32800 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1963 (by decide) (by decide) (by decide)) c1967

theorem c1969 : goal 29 487325501 8 12 3 2 3 [67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 487325501 8 11 3 2 3 [67112960, 768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 20 (by decide +kernel) c1961 (expand (k' := 3) (z' := 2) (w' := 3) c1968 (by decide) (by decide) (by decide))

theorem c1970 : goal 29 487325501 8 13 3 2 3 [768, 16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 487325501 8 12 3 2 3 [768, 16777224, 786433, 229376, 28672, 3584, 56, 7] 67112960 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1957 (by decide) (by decide) (by decide)) c1969

theorem c1971 : goal 29 487325501 8 14 3 2 3 [16777224, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 487325501 8 13 3 2 3 [16777224, 786433, 229376, 28672, 3584, 56, 7] 768 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1953 (by decide) (by decide) (by decide)) c1970

theorem c1972 : goal 29 487325629 9 15 3 2 3 [16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 487325629 8 14 3 2 3 [16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl c1971

theorem c1973 : goal 29 520354280 7 9 1 1 3 [160, 67141632, 6144, 33554496, 16777224, 229376, 28672, 448, 56] :=
  @splitRule 29 520354280 7 8 1 1 3 [160, 67141632, 6144, 33554496, 16777224, 229376, 28672, 448, 56] 16777472 (by decide +kernel) p1433 p1434

theorem c1974 : goal 29 520354280 7 10 1 1 3 [67141632, 6144, 33554496, 16777224, 229376, 28672, 448, 56] :=
  @splitRule 29 520354280 7 9 1 1 3 [67141632, 6144, 33554496, 16777224, 229376, 28672, 448, 56] 160 (by decide +kernel) p1432 c1973

theorem c1975 : goal 29 520354280 7 11 1 1 3 [6144, 33554496, 16777224, 229376, 28672, 448, 56] :=
  @splitRule 29 520354280 7 10 1 1 3 [6144, 33554496, 16777224, 229376, 28672, 448, 56] 67141632 (by decide +kernel) p1431 c1974

theorem c1976 : goal 29 520354280 7 12 1 1 3 [33554496, 16777224, 229376, 28672, 448, 56] :=
  @splitRule 29 520354280 7 11 1 1 3 [33554496, 16777224, 229376, 28672, 448, 56] 6144 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1430 (by decide) (by decide) (by decide)) c1975

theorem c1977 : goal 29 520355304 8 13 1 1 3 [33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 520355304 7 12 1 1 3 [33554496, 16777224, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c1976

theorem c1978 : goal 29 453758952 7 9 1 1 3 [160, 49152, 524800, 33554496, 16777224, 229376, 3584, 448, 56] :=
  @splitRule 29 453758952 7 8 1 1 3 [160, 49152, 524800, 33554496, 16777224, 229376, 3584, 448, 56] 16777472 (by decide +kernel) p1437 p1438

theorem c1979 : goal 29 453758952 7 10 1 1 3 [49152, 524800, 33554496, 16777224, 229376, 3584, 448, 56] :=
  @splitRule 29 453758952 7 9 1 1 3 [49152, 524800, 33554496, 16777224, 229376, 3584, 448, 56] 160 (by decide +kernel) p1436 c1978

theorem c1980 : goal 29 453758952 7 11 1 1 3 [524800, 33554496, 16777224, 229376, 3584, 448, 56] :=
  @splitRule 29 453758952 7 10 1 1 3 [524800, 33554496, 16777224, 229376, 3584, 448, 56] 49152 (by decide +kernel) p1435 c1979

theorem c1981 : goal 29 453767144 8 12 1 1 3 [524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 453767144 7 11 1 1 3 [524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c1980

theorem c1982 : goal 29 520879936 7 9 3 2 3 [1280, 16809984, 67112960, 524800, 33554496, 229376, 28672, 3584, 448] :=
  @splitRule 29 520879936 7 8 3 2 3 [1280, 16809984, 67112960, 524800, 33554496, 229376, 28672, 3584, 448] 526336 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1441 (by decide) (by decide) (by decide)) p1442

theorem c1983 : goal 29 520879936 7 10 3 2 3 [16809984, 67112960, 524800, 33554496, 229376, 28672, 3584, 448] :=
  @splitRule 29 520879936 7 9 3 2 3 [16809984, 67112960, 524800, 33554496, 229376, 28672, 3584, 448] 1280 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1440 (by decide) (by decide) (by decide)) c1982

theorem c1984 : goal 29 520879936 7 11 3 2 3 [67112960, 524800, 33554496, 229376, 28672, 3584, 448] :=
  @splitRule 29 520879936 7 10 3 2 3 [67112960, 524800, 33554496, 229376, 28672, 3584, 448] 16809984 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1439 (by decide) (by decide) (by decide)) c1983

theorem c1985 : goal 29 520879944 8 11 3 2 3 [67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 520879944 7 11 3 2 3 [67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 3 rfl c1984

theorem c1986 : goal 29 520781544 7 9 1 1 3 [160, 67112960, 524800, 33554496, 16777224, 28672, 3584, 448, 56] :=
  @splitRule 29 520781544 7 8 1 1 3 [160, 67112960, 524800, 33554496, 16777224, 28672, 3584, 448, 56] 532480 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1443 (by decide) (by decide) (by decide)) p1444

theorem c1987 : goal 29 520847080 8 10 1 1 3 [160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 520847080 7 9 1 1 3 [160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 16 17 (by decide) rfl c1986

theorem c1988 : goal 29 504101856 7 9 2 1 3 [33024, 160, 67112960, 524800, 33554496, 229376, 28672, 3584, 448] :=
  @splitRule 29 504101856 7 8 2 1 3 [33024, 160, 67112960, 524800, 33554496, 229376, 28672, 3584, 448] 65792 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) p1445 (by decide) (by decide) (by decide)) p1446

theorem c1989 : goal 29 504101864 8 9 2 1 3 [33024, 160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 504101864 7 9 2 1 3 [33024, 160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 3 rfl c1988

theorem c1990 : goal 29 520880104 8 9 1 1 3 [16778240, 33024, 160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520880104 8 8 1 1 3 [16778240, 33024, 160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 9216 (by decide +kernel) p1447 p1448

theorem c1991 : goal 29 520880104 8 10 2 1 3 [33024, 160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520880104 8 9 2 1 3 [33024, 160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 16778240 (by decide +kernel) c1989 (expand (k' := 2) (z' := 1) (w' := 3) c1990 (by decide) (by decide) (by decide))

theorem c1992 : goal 29 520880104 8 11 2 1 3 [160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520880104 8 10 2 1 3 [160, 67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 33024 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) c1987 (by decide) (by decide) (by decide)) c1991

theorem c1993 : goal 29 520880104 8 12 3 2 3 [67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520880104 8 11 3 2 3 [67112960, 524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 160 (by decide +kernel) c1985 (expand (k' := 3) (z' := 2) (w' := 3) c1992 (by decide) (by decide) (by decide))

theorem c1994 : goal 29 520880104 8 13 3 2 3 [524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520880104 8 12 3 2 3 [524800, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 67112960 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1981 (by decide) (by decide) (by decide)) c1993

theorem c1995 : goal 29 520880104 8 14 3 2 3 [33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520880104 8 13 3 2 3 [33554496, 16777224, 229376, 28672, 3584, 448, 56] 524800 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c1977 (by decide) (by decide) (by decide)) c1994

theorem c1996 : goal 29 520880105 9 14 3 2 3 [33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 520880105 8 14 3 2 3 [33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 0 rfl c1995

theorem c1997 : goal 29 453245404 7 11 1 1 3 [20, 33554496, 16777224, 229376, 28672, 448, 56] :=
  @splitRule 29 453245404 7 10 1 1 3 [20, 33554496, 16777224, 229376, 28672, 448, 56] 6144 (by decide +kernel) p1449 p1450

theorem c1998 : goal 29 453246428 8 12 1 1 3 [20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 453246428 7 11 1 1 3 [20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c1997

theorem c1999 : goal 29 386138048 6 10 1 1 3 [67109376, 33554496, 229376, 28672, 3584, 448] :=
  @splitRule 29 386138048 6 9 1 1 3 [67109376, 33554496, 229376, 28672, 3584, 448] 33554560 (by decide +kernel) p1451 p1452

theorem c2000 : goal 29 386138056 7 11 1 1 3 [67109376, 33554496, 16777224, 229376, 28672, 3584, 448] :=
  @pairRule 29 386138056 6 10 1 1 3 [67109376, 33554496, 16777224, 229376, 28672, 3584, 448] 3 24 (by decide) rfl c1999

theorem c2001 : goal 29 386138072 8 11 1 1 3 [67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 386138072 7 11 1 1 3 [67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 4 rfl c2000

theorem c2002 : goal 29 520343388 7 9 1 1 3 [134217732, 67109376, 20, 33554496, 16777224, 229376, 3584, 448, 56] :=
  @splitRule 29 520343388 7 8 1 1 3 [134217732, 67109376, 20, 33554496, 16777224, 229376, 3584, 448, 56] 16400 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1453 (by decide) (by decide) (by decide)) p1454

theorem c2003 : goal 29 520351580 8 10 1 1 3 [134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 520351580 7 9 1 1 3 [134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c2002

theorem c2004 : goal 29 520355804 8 9 1 1 3 [8208, 4224, 134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520355804 8 8 1 1 3 [8208, 4224, 134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 83886080 (by decide +kernel) p1456 p1457

theorem c2005 : goal 29 520355804 8 10 1 1 3 [4224, 134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520355804 8 9 1 1 3 [4224, 134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 8208 (by decide +kernel) p1455 c2004

theorem c2006 : goal 29 520355804 8 11 1 1 3 [134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520355804 8 10 1 1 3 [134217732, 67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 4224 (by decide +kernel) c2003 c2005

theorem c2007 : goal 29 520355804 8 12 1 1 3 [67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520355804 8 11 1 1 3 [67109376, 20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 134217732 (by decide +kernel) c2001 c2006

theorem c2008 : goal 29 520355804 8 13 1 1 3 [20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520355804 8 12 1 1 3 [20, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 67109376 (by decide +kernel) c1998 c2007

theorem c2009 : goal 29 520355805 9 13 1 1 3 [20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 520355805 8 13 1 1 3 [20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 0 rfl c2008

theorem c2010 : goal 29 520876393 7 9 1 1 3 [67112960, 524320, 33554496, 16777224, 786433, 229376, 28672, 448, 56] :=
  @splitRule 29 520876393 7 8 1 1 3 [67112960, 524320, 33554496, 16777224, 786433, 229376, 28672, 448, 56] 33 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1459 (by decide) (by decide) (by decide)) p1460

theorem c2011 : goal 29 520876393 7 10 1 1 3 [524320, 33554496, 16777224, 786433, 229376, 28672, 448, 56] :=
  @splitRule 29 520876393 7 9 1 1 3 [524320, 33554496, 16777224, 786433, 229376, 28672, 448, 56] 67112960 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1458 (by decide) (by decide) (by decide)) c2010

theorem c2012 : goal 29 520876397 8 10 1 1 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 520876397 7 10 1 1 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] 2 rfl c2011

theorem c2013 : goal 29 520878457 7 9 1 1 3 [2064, 524320, 33554496, 16777224, 786433, 229376, 28672, 448, 56] :=
  @splitRule 29 520878457 7 8 1 1 3 [2064, 524320, 33554496, 16777224, 786433, 229376, 28672, 448, 56] 4128 (by decide +kernel) p1462 p1463

theorem c2014 : goal 29 520878461 8 9 1 1 3 [4, 2064, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 520878461 7 9 1 1 3 [4, 2064, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] 2 rfl c2013

theorem c2015 : goal 29 520878461 8 10 3 2 3 [2064, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 520878461 8 9 3 2 3 [2064, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] 4 (by decide +kernel) p1461 (expand (k' := 3) (z' := 2) (w' := 3) c2014 (by decide) (by decide) (by decide))

theorem c2016 : goal 29 520878461 8 11 3 2 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 520878461 8 10 3 2 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 448, 56, 7] 2064 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) c2012 (by decide) (by decide) (by decide)) c2015

theorem c2017 : goal 29 520879485 9 12 3 2 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 520879485 8 11 3 2 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl c2016

theorem c2018 : goal 29 520866813 8 10 2 1 3 [640, 524320, 20, 33554496, 16777224, 786433, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 520866813 8 9 2 1 3 [640, 524320, 20, 33554496, 16777224, 786433, 229376, 3584, 448, 56, 7] 272 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 3) p1464 (by decide) (by decide) (by decide)) p1465

theorem c2019 : goal 29 520875005 9 11 2 1 3 [640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 520875005 8 10 2 1 3 [640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl c2018

theorem c2020 : goal 29 520353784 7 9 2 2 3 [32784, 5120, 640, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520353784 7 8 2 2 3 [32784, 5120, 640, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 16785408 (by decide +kernel) p1467 (expand (k' := 2) (z' := 2) (w' := 3) p1468 (by decide) (by decide) (by decide))

theorem c2021 : goal 29 520353784 7 10 2 2 3 [5120, 640, 33554496, 16777224, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 520353784 7 9 2 2 3 [5120, 640, 33554496, 16777224, 229376, 28672, 3584, 448, 56] 32784 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1466 (by decide) (by decide) (by decide)) c2020

theorem c2022 : goal 29 520878072 8 10 2 2 3 [5120, 640, 524320, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 520878072 7 10 2 2 3 [5120, 640, 524320, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56] 19 rfl c2021

theorem c2023 : goal 29 520878076 9 10 2 2 3 [5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 520878076 8 10 2 2 3 [5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 2 rfl c2022

theorem c2024 : goal 29 453771241 8 9 1 1 3 [2049, 5120, 640, 524320, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 453771241 8 8 1 1 3 [2049, 5120, 640, 524320, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56] 2304 (by decide +kernel) p1469 p1470

theorem c2025 : goal 29 453771245 9 9 1 1 3 [2049, 5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 453771245 8 9 1 1 3 [2049, 5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 2 rfl c2024

theorem c2026 : goal 29 520880125 9 9 4 2 3 [67108880, 2049, 5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 8 4 2 3 [67108880, 2049, 5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 132 (by decide +kernel) p1471 (expand (k' := 4) (z' := 2) (w' := 3) p1472 (by decide) (by decide) (by decide))

theorem c2027 : goal 29 520880125 9 10 4 2 3 [2049, 5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 9 4 2 3 [2049, 5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 67108880 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c2025 (by decide) (by decide) (by decide)) c2026

theorem c2028 : goal 29 520880125 9 11 4 2 3 [5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 10 4 2 3 [5120, 640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 2049 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c2023 (by decide) (by decide) (by decide)) c2027

theorem c2029 : goal 29 520880125 9 12 4 2 3 [640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 11 4 2 3 [640, 524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 5120 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c2019 (by decide) (by decide) (by decide)) c2028

theorem c2030 : goal 29 520880125 9 13 4 2 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 12 4 2 3 [524320, 20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 640 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c2017 (by decide) (by decide) (by decide)) c2029

theorem c2031 : goal 29 520880125 9 14 4 2 3 [20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 13 4 2 3 [20, 33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 524320 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c2009 (by decide) (by decide) (by decide)) c2030

theorem c2032 : goal 29 520880125 9 15 4 2 3 [33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 14 4 2 3 [33554496, 16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 20 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c1996 (by decide) (by decide) (by decide)) c2031

theorem c2033 : goal 29 520880125 9 16 4 2 3 [16777224, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 15 4 2 3 [16777224, 786433, 229376, 28672, 3584, 448, 56, 7] 33554496 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c1972 (by decide) (by decide) (by decide)) c2032

theorem c2034 : goal 29 520880125 9 17 4 2 3 [786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 520880125 9 16 4 2 3 [786433, 229376, 28672, 3584, 448, 56, 7] 16777224 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) c1948 (by decide) (by decide) (by decide)) c2033

theorem c2035 : goal 29 520879936 6 10 4 3 3 [16777728, 524384, 229376, 28672, 3584, 448] :=
  @splitRule 29 520879936 6 9 4 3 3 [16777728, 524384, 229376, 28672, 3584, 448] 100664320 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1474 (by decide) (by decide) (by decide)) p1475

theorem c2036 : goal 29 520879936 6 11 4 3 3 [524384, 229376, 28672, 3584, 448] :=
  @splitRule 29 520879936 6 10 4 3 3 [524384, 229376, 28672, 3584, 448] 16777728 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1473 (by decide) (by decide) (by decide)) c2035

theorem c2037 : goal 29 529266912 5 9 5 3 3 [8388768, 524384, 229376, 28672, 448] :=
  @splitRule 29 529266912 5 8 5 3 3 [8388768, 524384, 229376, 28672, 448] 2080 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1476 (by decide) (by decide) (by decide)) p1477

theorem c2038 : goal 29 529267936 6 10 5 3 3 [8388768, 524384, 229376, 28672, 3584, 448] :=
  @pairRule 29 529267936 5 9 5 3 3 [8388768, 524384, 229376, 28672, 3584, 448] 10 11 (by decide) rfl c2037

theorem c2039 : goal 29 529268704 6 9 5 3 3 [5120, 768, 8388768, 524384, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268704 6 8 5 3 3 [5120, 768, 8388768, 524384, 229376, 28672, 3584, 448] 2112 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1479 (by decide) (by decide) (by decide)) p1480

theorem c2040 : goal 29 529268704 6 10 5 3 3 [768, 8388768, 524384, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268704 6 9 5 3 3 [768, 8388768, 524384, 229376, 28672, 3584, 448] 5120 (by decide +kernel) p1478 c2039

theorem c2041 : goal 29 529268704 6 11 5 3 3 [8388768, 524384, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268704 6 10 5 3 3 [8388768, 524384, 229376, 28672, 3584, 448] 768 (by decide +kernel) c2038 c2040

theorem c2042 : goal 29 529268704 6 12 6 4 3 [524384, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268704 6 11 6 4 3 [524384, 229376, 28672, 3584, 448] 8388768 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2036 (by decide) (by decide) (by decide)) c2041

theorem c2043 : goal 29 529268704 6 13 7 5 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 529268704 6 12 7 5 3 [229376, 28672, 3584, 448] 524384 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c1862 (by decide) (by decide) (by decide)) c2042

theorem c2044 : goal 29 529268720 7 14 7 5 3 [229376, 28672, 3584, 448, 56] :=
  @pairRule 29 529268720 6 13 7 5 3 [229376, 28672, 3584, 448, 56] 4 5 (by decide) rfl c2043

theorem c2045 : goal 29 529268721 8 14 7 5 3 [786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 529268721 7 14 7 5 3 [786433, 229376, 28672, 3584, 448, 56, 7] 0 rfl c2044

theorem c2046 : goal 29 520879621 6 10 4 3 3 [16777728, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 520879621 6 9 4 3 3 [16777728, 786433, 229376, 28672, 3584, 7] 100664320 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1482 (by decide) (by decide) (by decide)) p1483

theorem c2047 : goal 29 520879621 6 11 4 3 3 [786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 520879621 6 10 4 3 3 [786433, 229376, 28672, 3584, 7] 16777728 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1481 (by decide) (by decide) (by decide)) c2046

theorem c2048 : goal 29 520879629 7 11 4 3 3 [12, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 520879629 6 11 4 3 3 [12, 786433, 229376, 28672, 3584, 56, 7] 3 rfl c2047

theorem c2049 : goal 29 528743980 6 10 5 3 3 [8388896, 12, 229376, 28672, 3584, 56] :=
  @splitRule 29 528743980 6 9 5 3 3 [8388896, 12, 229376, 28672, 3584, 56] 50332160 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1484 (by decide) (by decide) (by decide)) p1485

theorem c2050 : goal 29 528743981 7 10 5 3 3 [8388896, 12, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 528743981 6 10 5 3 3 [8388896, 12, 786433, 229376, 28672, 3584, 56, 7] 0 rfl c2049

theorem c2051 : goal 29 529268525 7 9 4 2 3 [25166336, 524544, 8388896, 12, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 529268525 7 8 4 2 3 [25166336, 524544, 8388896, 12, 786433, 229376, 28672, 3584, 56, 7] 33554464 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p1487 (by decide) (by decide) (by decide)) p1488

theorem c2052 : goal 29 529268525 7 10 5 3 3 [524544, 8388896, 12, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 529268525 7 9 5 3 3 [524544, 8388896, 12, 786433, 229376, 28672, 3584, 56, 7] 25166336 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1486 (by decide) (by decide) (by decide)) c2051

theorem c2053 : goal 29 529268525 7 11 5 3 3 [8388896, 12, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 529268525 7 10 5 3 3 [8388896, 12, 786433, 229376, 28672, 3584, 56, 7] 524544 (by decide +kernel) c2050 c2052

theorem c2054 : goal 29 529268525 7 12 6 4 3 [12, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 529268525 7 11 6 4 3 [12, 786433, 229376, 28672, 3584, 56, 7] 8388896 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2048 (by decide) (by decide) (by decide)) c2053

theorem c2055 : goal 29 529268653 8 13 6 4 3 [12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 529268653 7 12 6 4 3 [12, 786433, 229376, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl c2054

theorem c2056 : goal 29 503576956 6 9 3 2 3 [2064, 80, 12, 229376, 28672, 448, 56] :=
  @splitRule 29 503576956 6 8 3 2 3 [2064, 80, 12, 229376, 28672, 448, 56] 33554688 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1490 (by decide) (by decide) (by decide)) p1491

theorem c2057 : goal 29 503576956 6 10 3 2 3 [80, 12, 229376, 28672, 448, 56] :=
  @splitRule 29 503576956 6 9 3 2 3 [80, 12, 229376, 28672, 448, 56] 2064 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1489 (by decide) (by decide) (by decide)) c2056

theorem c2058 : goal 29 503577980 7 11 3 2 3 [80, 12, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 503577980 6 10 3 2 3 [80, 12, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c2057

theorem c2059 : goal 29 528731004 6 9 5 3 3 [25166336, 80, 12, 229376, 3584, 448, 56] :=
  @splitRule 29 528731004 6 8 5 3 3 [25166336, 80, 12, 229376, 3584, 448, 56] 8388612 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1492 (by decide) (by decide) (by decide)) p1493

theorem c2060 : goal 29 528739196 7 10 5 3 3 [25166336, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 528739196 6 9 5 3 3 [25166336, 80, 12, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c2059

theorem c2061 : goal 29 528637820 6 8 4 3 3 [5120, 25166336, 80, 12, 28672, 3584, 448, 56] :=
  @splitRule 29 528637820 6 7 4 3 3 [5120, 25166336, 80, 12, 28672, 3584, 448, 56] 8388624 (by decide +kernel) p1494 (expand (k' := 4) (z' := 3) (w' := 3) p1495 (by decide) (by decide) (by decide))

theorem c2062 : goal 29 528703356 7 9 4 3 3 [5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 528703356 6 8 4 3 3 [5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] 16 17 (by decide) rfl c2061

theorem c2063 : goal 29 528670588 7 8 4 3 3 [40960, 5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 528670588 6 8 4 3 3 [40960, 5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] 15 rfl c2061

theorem c2064 : goal 29 528744316 7 9 4 3 3 [40960, 5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 528744316 7 8 4 3 3 [40960, 5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] 73728 (by decide +kernel) c2063 (expand (k' := 4) (z' := 3) (w' := 3) p1496 (by decide) (by decide) (by decide))

theorem c2065 : goal 29 528744316 7 10 4 3 3 [5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 528744316 7 9 4 3 3 [5120, 25166336, 80, 12, 229376, 28672, 3584, 448, 56] 40960 (by decide +kernel) c2062 c2064

theorem c2066 : goal 29 528744316 7 11 5 3 3 [25166336, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 528744316 7 10 5 3 3 [25166336, 80, 12, 229376, 28672, 3584, 448, 56] 5120 (by decide +kernel) c2060 (expand (k' := 5) (z' := 3) (w' := 3) c2065 (by decide) (by decide) (by decide))

theorem c2067 : goal 29 528744316 7 12 6 4 3 [80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 528744316 7 11 6 4 3 [80, 12, 229376, 28672, 3584, 448, 56] 25166336 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2058 (by decide) (by decide) (by decide)) c2066

theorem c2068 : goal 29 528744317 8 12 6 4 3 [80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 528744317 7 12 6 4 3 [80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] 0 rfl c2067

theorem c2069 : goal 29 528744384 5 10 4 3 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 528744384 5 9 4 3 3 [229376, 28672, 3584, 448] 25165888 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1497 (by decide) (by decide) (by decide)) p1498

theorem c2070 : goal 29 528744400 6 10 4 3 3 [80, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 528744400 5 10 4 3 3 [80, 229376, 28672, 3584, 448, 56] 4 rfl c2069

theorem c2071 : goal 29 528744440 6 11 7 4 3 [80, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 528744440 6 10 7 4 3 [80, 229376, 28672, 3584, 448, 56] 40 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2070 (by decide) (by decide) (by decide)) p1499

theorem c2072 : goal 29 529268728 7 11 7 4 3 [524416, 80, 786433, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 529268728 6 11 7 4 3 [524416, 80, 786433, 229376, 28672, 3584, 448, 56] 19 rfl c2071

theorem c2073 : goal 29 529268732 8 11 7 4 3 [524416, 80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 529268732 7 11 7 4 3 [524416, 80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] 2 rfl c2072

theorem c2074 : goal 29 529266908 6 9 4 3 3 [524416, 80, 12, 229376, 28672, 448, 56] :=
  @splitRule 29 529266908 6 8 4 3 3 [524416, 80, 12, 229376, 28672, 448, 56] 8394752 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1500 (by decide) (by decide) (by decide)) p1501

theorem c2075 : goal 29 529267932 7 10 4 3 3 [524416, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 529267932 6 9 4 3 3 [524416, 80, 12, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c2074

theorem c2076 : goal 29 529268732 7 9 4 2 3 [260, 800, 524416, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 529268732 7 8 4 2 3 [260, 800, 524416, 80, 12, 229376, 28672, 3584, 448, 56] 5120 (by decide +kernel) p1503 (expand (k' := 4) (z' := 2) (w' := 3) p1504 (by decide) (by decide) (by decide))

theorem c2077 : goal 29 529268732 7 10 5 3 3 [800, 524416, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 529268732 7 9 5 3 3 [800, 524416, 80, 12, 229376, 28672, 3584, 448, 56] 260 (by decide +kernel) p1502 (expand (k' := 5) (z' := 3) (w' := 3) c2076 (by decide) (by decide) (by decide))

theorem c2078 : goal 29 529268732 7 11 6 4 3 [524416, 80, 12, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 529268732 7 10 6 4 3 [524416, 80, 12, 229376, 28672, 3584, 448, 56] 800 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2075 (by decide) (by decide) (by decide)) c2077

theorem c2079 : goal 29 529268733 8 11 6 4 3 [1, 524416, 80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 529268733 7 11 6 4 3 [1, 524416, 80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] 0 rfl c2078

theorem c2080 : goal 29 529268733 8 12 7 4 3 [524416, 80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 529268733 8 11 7 4 3 [524416, 80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] 1 (by decide +kernel) c2073 (expand (k' := 7) (z' := 4) (w' := 3) c2079 (by decide) (by decide) (by decide))

theorem c2081 : goal 29 529268733 8 13 7 4 3 [80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 529268733 8 12 7 4 3 [80, 12, 786433, 229376, 28672, 3584, 448, 56, 7] 524416 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2068 (by decide) (by decide) (by decide)) c2080

theorem c2082 : goal 29 529268733 8 14 7 4 3 [12, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 529268733 8 13 7 4 3 [12, 786433, 229376, 28672, 3584, 448, 56, 7] 80 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2055 (by decide) (by decide) (by decide)) c2081

theorem c2083 : goal 29 529268733 8 15 7 5 3 [786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 529268733 8 14 7 5 3 [786433, 229376, 28672, 3584, 448, 56, 7] 12 (by decide +kernel) c2045 (expand (k' := 7) (z' := 5) (w' := 3) c2082 (by decide) (by decide) (by decide))

theorem c2084 : goal 29 533463037 9 16 7 5 3 [12845056, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 533463037 8 15 7 5 3 [12845056, 786433, 229376, 28672, 3584, 448, 56, 7] 22 23 (by decide) rfl c2083

theorem c2085 : goal 29 524549952 6 10 4 3 3 [16777728, 4194400, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 6 9 4 3 3 [16777728, 4194400, 229376, 28672, 3584, 448] 100664320 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1506 (by decide) (by decide) (by decide)) p1507

theorem c2086 : goal 29 524549952 6 11 4 3 3 [4194400, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 6 10 4 3 3 [4194400, 229376, 28672, 3584, 448] 16777728 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1505 (by decide) (by decide) (by decide)) c2085

theorem c2087 : goal 29 532936928 5 9 5 3 3 [8388768, 4194400, 229376, 28672, 448] :=
  @splitRule 29 532936928 5 8 5 3 3 [8388768, 4194400, 229376, 28672, 448] 2080 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1508 (by decide) (by decide) (by decide)) p1509

theorem c2088 : goal 29 532937952 6 10 5 3 3 [8388768, 4194400, 229376, 28672, 3584, 448] :=
  @pairRule 29 532937952 5 9 5 3 3 [8388768, 4194400, 229376, 28672, 3584, 448] 10 11 (by decide) rfl c2087

theorem c2089 : goal 29 532938720 6 9 5 3 3 [5120, 768, 8388768, 4194400, 229376, 28672, 3584, 448] :=
  @splitRule 29 532938720 6 8 5 3 3 [5120, 768, 8388768, 4194400, 229376, 28672, 3584, 448] 2112 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1511 (by decide) (by decide) (by decide)) p1512

theorem c2090 : goal 29 532938720 6 10 5 3 3 [768, 8388768, 4194400, 229376, 28672, 3584, 448] :=
  @splitRule 29 532938720 6 9 5 3 3 [768, 8388768, 4194400, 229376, 28672, 3584, 448] 5120 (by decide +kernel) p1510 c2089

theorem c2091 : goal 29 532938720 6 11 5 3 3 [8388768, 4194400, 229376, 28672, 3584, 448] :=
  @splitRule 29 532938720 6 10 5 3 3 [8388768, 4194400, 229376, 28672, 3584, 448] 768 (by decide +kernel) c2088 c2090

theorem c2092 : goal 29 532938720 6 12 6 4 3 [4194400, 229376, 28672, 3584, 448] :=
  @splitRule 29 532938720 6 11 6 4 3 [4194400, 229376, 28672, 3584, 448] 8388768 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2086 (by decide) (by decide) (by decide)) c2091

theorem c2093 : goal 29 532938720 6 13 7 5 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 532938720 6 12 7 5 3 [229376, 28672, 3584, 448] 4194400 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c1862 (by decide) (by decide) (by decide)) c2092

theorem c2094 : goal 29 532938736 7 14 7 5 3 [229376, 28672, 3584, 448, 56] :=
  @pairRule 29 532938736 6 13 7 5 3 [229376, 28672, 3584, 448, 56] 4 5 (by decide) rfl c2093

theorem c2095 : goal 29 520879656 6 10 4 3 3 [16777728, 524300, 229376, 28672, 3584, 56] :=
  @splitRule 29 520879656 6 9 4 3 3 [16777728, 524300, 229376, 28672, 3584, 56] 100664320 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1514 (by decide) (by decide) (by decide)) p1515

theorem c2096 : goal 29 520879656 6 11 4 3 3 [524300, 229376, 28672, 3584, 56] :=
  @splitRule 29 520879656 6 10 4 3 3 [524300, 229376, 28672, 3584, 56] 16777728 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1513 (by decide) (by decide) (by decide)) c2095

theorem c2097 : goal 29 520878364 5 9 5 3 3 [276, 524300, 229376, 28672, 56] :=
  @splitRule 29 520878364 5 8 5 3 3 [276, 524300, 229376, 28672, 56] 2052 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1516 (by decide) (by decide) (by decide)) p1517

theorem c2098 : goal 29 520879388 6 10 5 3 3 [276, 524300, 229376, 28672, 3584, 56] :=
  @pairRule 29 520879388 5 9 5 3 3 [276, 524300, 229376, 28672, 3584, 56] 10 11 (by decide) rfl c2097

theorem c2099 : goal 29 520879932 6 9 5 3 3 [5120, 544, 276, 524300, 229376, 28672, 3584, 56] :=
  @splitRule 29 520879932 6 8 5 3 3 [5120, 544, 276, 524300, 229376, 28672, 3584, 56] 2064 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1519 (by decide) (by decide) (by decide)) p1520

theorem c2100 : goal 29 520879932 6 10 5 3 3 [544, 276, 524300, 229376, 28672, 3584, 56] :=
  @splitRule 29 520879932 6 9 5 3 3 [544, 276, 524300, 229376, 28672, 3584, 56] 5120 (by decide +kernel) p1518 c2099

theorem c2101 : goal 29 520879932 6 11 5 3 3 [276, 524300, 229376, 28672, 3584, 56] :=
  @splitRule 29 520879932 6 10 5 3 3 [276, 524300, 229376, 28672, 3584, 56] 544 (by decide +kernel) c2098 c2100

theorem c2102 : goal 29 520879932 6 12 6 4 3 [524300, 229376, 28672, 3584, 56] :=
  @splitRule 29 520879932 6 11 6 4 3 [524300, 229376, 28672, 3584, 56] 276 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2096 (by decide) (by decide) (by decide)) c2101

theorem c2103 : goal 29 520880060 7 13 6 4 3 [524300, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 520880060 6 12 6 4 3 [524300, 229376, 28672, 3584, 448, 56] 7 8 (by decide) rfl c2102

theorem c2104 : goal 29 533461484 6 8 5 2 3 [8324, 34816, 16783360, 12582976, 524300, 229376, 28672, 448, 56] :=
  @splitRule 29 533461484 6 7 5 2 3 [8324, 34816, 16783360, 12582976, 524300, 229376, 28672, 448, 56] 16777344 (by decide +kernel) (expand (k' := 5) (z' := 2) (w' := 3) p1524 (by decide) (by decide) (by decide)) p1525

theorem c2105 : goal 29 533461484 6 9 6 3 3 [34816, 16783360, 12582976, 524300, 229376, 28672, 448, 56] :=
  @splitRule 29 533461484 6 8 6 3 3 [34816, 16783360, 12582976, 524300, 229376, 28672, 448, 56] 8324 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1523 (by decide) (by decide) (by decide)) c2104

theorem c2106 : goal 29 533461484 6 10 6 3 3 [16783360, 12582976, 524300, 229376, 28672, 448, 56] :=
  @splitRule 29 533461484 6 9 6 3 3 [16783360, 12582976, 524300, 229376, 28672, 448, 56] 34816 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1522 (by decide) (by decide) (by decide)) c2105

theorem c2107 : goal 29 533461484 6 11 7 4 3 [12582976, 524300, 229376, 28672, 448, 56] :=
  @splitRule 29 533461484 6 10 7 4 3 [12582976, 524300, 229376, 28672, 448, 56] 16783360 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1521 (by decide) (by decide) (by decide)) c2106

theorem c2108 : goal 29 533462508 7 12 7 4 3 [12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 533462508 6 11 7 4 3 [12582976, 524300, 229376, 28672, 3584, 448, 56] 10 11 (by decide) rfl c2107

theorem c2109 : goal 29 529255260 6 9 4 3 3 [528, 12582976, 524300, 229376, 3584, 448, 56] :=
  @splitRule 29 529255260 6 8 4 3 3 [528, 12582976, 524300, 229376, 3584, 448, 56] 2304 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1526 (by decide) (by decide) (by decide)) p1527

theorem c2110 : goal 29 533449724 6 9 6 3 3 [4194464, 528, 12582976, 524300, 229376, 3584, 448, 56] :=
  @splitRule 29 533449724 6 8 6 3 3 [4194464, 528, 12582976, 524300, 229376, 3584, 448, 56] 8390912 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1528 (by decide) (by decide) (by decide)) p1529

theorem c2111 : goal 29 533449724 6 10 7 4 3 [528, 12582976, 524300, 229376, 3584, 448, 56] :=
  @splitRule 29 533449724 6 9 7 4 3 [528, 12582976, 524300, 229376, 3584, 448, 56] 4194464 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c2109 (by decide) (by decide) (by decide)) c2110

theorem c2112 : goal 29 533457916 7 11 7 4 3 [528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @pairRule 29 533457916 6 10 7 4 3 [528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 13 14 (by decide) rfl c2111

theorem c2113 : goal 29 528743984 5 9 4 3 3 [5120, 528, 229376, 28672, 3584] :=
  @splitRule 29 528743984 5 8 4 3 3 [5120, 528, 229376, 28672, 3584] 34816 (by decide +kernel) p1530 (expand (k' := 4) (z' := 3) (w' := 3) p1531 (by decide) (by decide) (by decide))

theorem c2114 : goal 29 528744048 6 9 4 3 3 [5120, 528, 12582976, 229376, 28672, 3584, 448] :=
  @pinRule 29 528744048 5 9 4 3 3 [5120, 528, 12582976, 229376, 28672, 3584, 448] 6 rfl c2113

theorem c2115 : goal 29 528744056 7 9 4 3 3 [5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @pinRule 29 528744056 6 9 4 3 3 [5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 3 rfl c2114

theorem c2116 : goal 29 529268600 7 9 5 3 3 [524544, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 529268600 7 8 5 3 3 [524544, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 2304 (by decide +kernel) p1532 (expand (k' := 5) (z' := 3) (w' := 3) p1533 (by decide) (by decide) (by decide))

theorem c2117 : goal 29 529268600 7 10 5 3 3 [5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 529268600 7 9 5 3 3 [5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 524544 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2115 (by decide) (by decide) (by decide)) c2116

theorem c2118 : goal 29 516683644 7 9 4 3 3 [4194436, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 516683644 7 8 4 3 3 [4194436, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 1024 (by decide +kernel) p1534 (expand (k' := 4) (z' := 3) (w' := 3) p1535 (by decide) (by decide) (by decide))

theorem c2119 : goal 29 533463036 7 9 6 3 3 [16779392, 4194436, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 8 6 3 3 [16779392, 4194436, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 16779268 (by decide +kernel) p1536 p1537

theorem c2120 : goal 29 533463036 7 10 7 4 3 [4194436, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 9 7 4 3 [4194436, 5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 16779392 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) c2118 (by decide) (by decide) (by decide)) c2119

theorem c2121 : goal 29 533463036 7 11 8 5 3 [5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 10 8 5 3 [5120, 528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 4194436 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c2117 (by decide) (by decide) (by decide)) c2120

theorem c2122 : goal 29 533463036 7 12 8 5 3 [528, 12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 11 8 5 3 [528, 12582976, 524300, 229376, 28672, 3584, 448, 56] 5120 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c2112 (by decide) (by decide) (by decide)) c2121

theorem c2123 : goal 29 533463036 7 13 8 5 3 [12582976, 524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 12 8 5 3 [12582976, 524300, 229376, 28672, 3584, 448, 56] 528 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c2108 (by decide) (by decide) (by decide)) c2122

theorem c2124 : goal 29 533463036 7 14 9 6 3 [524300, 229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 13 9 6 3 [524300, 229376, 28672, 3584, 448, 56] 12582976 (by decide +kernel) (expand (k' := 8) (z' := 6) (w' := 3) c2103 (by decide) (by decide) (by decide)) c2123

theorem c2125 : goal 29 533463036 7 15 10 7 3 [229376, 28672, 3584, 448, 56] :=
  @splitRule 29 533463036 7 14 10 7 3 [229376, 28672, 3584, 448, 56] 524300 (by decide +kernel) (expand (k' := 9) (z' := 7) (w' := 3) c2094 (by decide) (by decide) (by decide)) c2124

theorem c2126 : goal 29 533463037 8 16 10 7 3 [229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 533463037 7 15 10 7 3 [229376, 28672, 3584, 448, 56, 7] 0 2 (by decide) rfl c2125

theorem c2127 : goal 29 533725181 9 16 10 7 3 [262144, 12845056, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 533725181 8 16 10 7 3 [262144, 12845056, 786433, 229376, 28672, 3584, 448, 56, 7] 18 rfl c2126

theorem c2128 : goal 29 533725181 9 17 10 7 3 [12845056, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 533725181 9 16 10 7 3 [12845056, 786433, 229376, 28672, 3584, 448, 56, 7] 262144 (by decide +kernel) (expand (k' := 10) (z' := 7) (w' := 3) c2084 (by decide) (by decide) (by decide)) c2127

theorem c2129 : goal 29 533725181 9 18 11 8 3 [786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 533725181 9 17 11 8 3 [786433, 229376, 28672, 3584, 448, 56, 7] 12845056 (by decide +kernel) (expand (k' := 10) (z' := 8) (w' := 3) c2034 (by decide) (by decide) (by decide)) c2128

theorem c2130 : goal 29 524549952 6 10 4 3 3 [16777728, 6291520, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 6 9 4 3 3 [16777728, 6291520, 229376, 28672, 3584, 448] 100664320 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1539 (by decide) (by decide) (by decide)) p1540

theorem c2131 : goal 29 524549952 6 11 4 3 3 [6291520, 229376, 28672, 3584, 448] :=
  @splitRule 29 524549952 6 10 4 3 3 [6291520, 229376, 28672, 3584, 448] 16777728 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1538 (by decide) (by decide) (by decide)) c2130

theorem c2132 : goal 29 535034048 5 9 5 3 3 [10485888, 6291520, 229376, 28672, 448] :=
  @splitRule 29 535034048 5 8 5 3 3 [10485888, 6291520, 229376, 28672, 448] 2099200 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1541 (by decide) (by decide) (by decide)) p1542

theorem c2133 : goal 29 535035072 6 10 5 3 3 [10485888, 6291520, 229376, 28672, 3584, 448] :=
  @pairRule 29 535035072 5 9 5 3 3 [10485888, 6291520, 229376, 28672, 3584, 448] 10 11 (by decide) rfl c2132

theorem c2134 : goal 29 535035840 6 9 5 3 3 [5120, 768, 10485888, 6291520, 229376, 28672, 3584, 448] :=
  @splitRule 29 535035840 6 8 5 3 3 [5120, 768, 10485888, 6291520, 229376, 28672, 3584, 448] 2112 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1544 (by decide) (by decide) (by decide)) p1545

theorem c2135 : goal 29 535035840 6 10 5 3 3 [768, 10485888, 6291520, 229376, 28672, 3584, 448] :=
  @splitRule 29 535035840 6 9 5 3 3 [768, 10485888, 6291520, 229376, 28672, 3584, 448] 5120 (by decide +kernel) p1543 c2134

theorem c2136 : goal 29 535035840 6 11 5 3 3 [10485888, 6291520, 229376, 28672, 3584, 448] :=
  @splitRule 29 535035840 6 10 5 3 3 [10485888, 6291520, 229376, 28672, 3584, 448] 768 (by decide +kernel) c2133 c2135

theorem c2137 : goal 29 535035840 6 12 6 4 3 [6291520, 229376, 28672, 3584, 448] :=
  @splitRule 29 535035840 6 11 6 4 3 [6291520, 229376, 28672, 3584, 448] 10485888 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2131 (by decide) (by decide) (by decide)) c2136

theorem c2138 : goal 29 535035840 6 13 7 5 3 [229376, 28672, 3584, 448] :=
  @splitRule 29 535035840 6 12 7 5 3 [229376, 28672, 3584, 448] 6291520 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 3) c1862 (by decide) (by decide) (by decide)) c2137

theorem c2139 : goal 29 535035842 7 14 7 5 3 [3145730, 229376, 28672, 3584, 448] :=
  @pairRule 29 535035842 6 13 7 5 3 [3145730, 229376, 28672, 3584, 448] 1 21 (by decide) rfl c2138

theorem c2140 : goal 29 535035843 8 14 7 5 3 [3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 535035843 7 14 7 5 3 [3145730, 786433, 229376, 28672, 3584, 448, 7] 0 rfl c2139

theorem c2141 : goal 29 505675523 6 10 4 3 3 [768, 3145730, 229376, 28672, 3584, 7] :=
  @splitRule 29 505675523 6 9 4 3 3 [768, 3145730, 229376, 28672, 3584, 7] 100664320 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) p1547 (by decide) (by decide) (by decide)) p1548

theorem c2142 : goal 29 505675523 6 11 4 3 3 [3145730, 229376, 28672, 3584, 7] :=
  @splitRule 29 505675523 6 10 4 3 3 [3145730, 229376, 28672, 3584, 7] 768 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1546 (by decide) (by decide) (by decide)) c2141

theorem c2143 : goal 29 505675651 7 12 4 3 3 [3145730, 229376, 28672, 3584, 448, 7] :=
  @pairRule 29 505675651 6 11 4 3 3 [3145730, 229376, 28672, 3584, 448, 7] 7 8 (by decide) rfl c2142

theorem c2144 : goal 29 486801344 6 10 1 1 3 [67109376, 16777280, 229376, 28672, 3584, 448] :=
  @splitRule 29 486801344 6 9 1 1 3 [67109376, 16777280, 229376, 28672, 3584, 448] 16777344 (by decide +kernel) p1550 p1551

theorem c2145 : goal 29 486801344 6 11 1 1 3 [16777280, 229376, 28672, 3584, 448] :=
  @splitRule 29 486801344 6 10 1 1 3 [16777280, 229376, 28672, 3584, 448] 67109376 (by decide +kernel) p1549 c2144

theorem c2146 : goal 29 486801346 7 11 1 1 3 [16777280, 3145730, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 486801346 6 11 1 1 3 [16777280, 3145730, 229376, 28672, 3584, 448, 7] 1 rfl c2145

theorem c2147 : goal 29 522452931 7 11 3 2 3 [35651585, 16777280, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 522452931 7 10 3 2 3 [35651585, 16777280, 3145730, 229376, 28672, 3584, 448, 7] 1 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1552 (by decide) (by decide) (by decide)) p1553

theorem c2148 : goal 29 522452931 7 12 4 3 3 [16777280, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 522452931 7 11 4 3 3 [16777280, 3145730, 229376, 28672, 3584, 448, 7] 35651585 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 3) c2146 (by decide) (by decide) (by decide)) c2147

theorem c2149 : goal 29 522452931 7 13 4 3 3 [3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 522452931 7 12 4 3 3 [3145730, 229376, 28672, 3584, 448, 7] 16777280 (by decide +kernel) c2143 c2148

theorem c2150 : goal 29 522977219 8 13 4 3 3 [524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 522977219 7 13 4 3 3 [524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 19 rfl c2149

theorem c2151 : goal 29 478936865 6 10 1 1 3 [12582944, 524320, 786433, 229376, 28672, 3584] :=
  @splitRule 29 478936865 6 9 1 1 3 [12582944, 524320, 786433, 229376, 28672, 3584] 257 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1554 (by decide) (by decide) (by decide)) p1555

theorem c2152 : goal 29 478936993 7 11 1 1 3 [12582944, 524320, 786433, 229376, 28672, 3584, 448] :=
  @pairRule 29 478936993 6 10 1 1 3 [12582944, 524320, 786433, 229376, 28672, 3584, 448] 7 8 (by decide) rfl c2151

theorem c2153 : goal 29 529268705 7 9 2 2 3 [8389120, 129, 50331712, 12582944, 524320, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268705 7 8 2 2 3 [8389120, 129, 50331712, 12582944, 524320, 786433, 229376, 28672, 3584, 448] 16777344 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 3) p1558 (by decide) (by decide) (by decide)) p1559

theorem c2154 : goal 29 529268705 7 10 2 2 3 [129, 50331712, 12582944, 524320, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268705 7 9 2 2 3 [129, 50331712, 12582944, 524320, 786433, 229376, 28672, 3584, 448] 8389120 (by decide +kernel) p1557 c2153

theorem c2155 : goal 29 529268705 7 11 2 2 3 [50331712, 12582944, 524320, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268705 7 10 2 2 3 [50331712, 12582944, 524320, 786433, 229376, 28672, 3584, 448] 129 (by decide +kernel) p1556 c2154

theorem c2156 : goal 29 529268705 7 12 3 3 3 [12582944, 524320, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 529268705 7 11 3 3 3 [12582944, 524320, 786433, 229376, 28672, 3584, 448] 50331712 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 3) c2152 (by decide) (by decide) (by decide)) c2155

theorem c2157 : goal 29 529268707 8 12 3 3 3 [12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 529268707 7 12 3 3 3 [12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 1 rfl c2156

theorem c2158 : goal 29 535035843 7 10 3 2 3 [65, 6291456, 12582944, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535035843 7 9 3 2 3 [65, 6291456, 12582944, 3145730, 229376, 28672, 3584, 448, 7] 2097153 (by decide +kernel) p1561 (expand (k' := 3) (z' := 2) (w' := 3) p1562 (by decide) (by decide) (by decide))

theorem c2159 : goal 29 535035843 7 11 3 2 3 [6291456, 12582944, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535035843 7 10 3 2 3 [6291456, 12582944, 3145730, 229376, 28672, 3584, 448, 7] 65 (by decide +kernel) p1560 c2158

theorem c2160 : goal 29 535560131 8 11 3 2 3 [6291456, 12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 535560131 7 11 3 2 3 [6291456, 12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 19 rfl c2159

theorem c2161 : goal 29 535560131 7 9 4 2 3 [8389248, 66, 6291456, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560131 7 8 4 2 3 [8389248, 66, 6291456, 3145730, 786433, 229376, 28672, 3584, 448, 7] 3200 (by decide +kernel) p1565 (expand (k' := 3) (z' := 1) (w' := 3) p1566 (by decide) (by decide) (by decide))

theorem c2162 : goal 29 535560131 7 10 5 3 3 [66, 6291456, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560131 7 9 5 3 3 [66, 6291456, 3145730, 786433, 229376, 28672, 3584, 448, 7] 8389248 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1564 (by decide) (by decide) (by decide)) c2161

theorem c2163 : goal 29 535560131 7 11 5 3 3 [6291456, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560131 7 10 5 3 3 [6291456, 3145730, 786433, 229376, 28672, 3584, 448, 7] 66 (by decide +kernel) p1563 c2162

theorem c2164 : goal 29 535560163 8 11 5 3 3 [32, 6291456, 12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 535560163 7 11 5 3 3 [32, 6291456, 12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 5 rfl c2163

theorem c2165 : goal 29 535560163 8 12 5 3 3 [6291456, 12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560163 8 11 5 3 3 [6291456, 12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 32 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2160 (by decide) (by decide) (by decide)) c2164

theorem c2166 : goal 29 535560163 8 13 5 3 3 [12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560163 8 12 5 3 3 [12582944, 524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 6291456 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2157 (by decide) (by decide) (by decide)) c2165

theorem c2167 : goal 29 535560163 8 14 6 4 3 [524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560163 8 13 6 4 3 [524320, 3145730, 786433, 229376, 28672, 3584, 448, 7] 12582944 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2150 (by decide) (by decide) (by decide)) c2166

theorem c2168 : goal 29 535560163 8 15 7 5 3 [3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 535560163 8 14 7 5 3 [3145730, 786433, 229376, 28672, 3584, 448, 7] 524320 (by decide +kernel) c2140 (expand (k' := 7) (z' := 5) (w' := 3) c2167 (by decide) (by decide) (by decide))

theorem c2169 : goal 29 536082688 4 9 5 4 3 [6400, 229376, 28672] :=
  @splitRule 29 536082688 4 8 5 4 3 [6400, 229376, 28672] 3145984 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 3) p1568 (by decide) (by decide) (by decide)) p1569

theorem c2170 : goal 29 536082688 4 10 6 5 3 [229376, 28672] :=
  @splitRule 29 536082688 4 9 6 5 3 [229376, 28672] 6400 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 3) p1567 (by decide) (by decide) (by decide)) c2169

theorem c2171 : goal 29 536083712 5 11 6 5 3 [229376, 28672, 3584] :=
  @pairRule 29 536083712 4 10 6 5 3 [229376, 28672, 3584] 10 11 (by decide) rfl c2170

theorem c2172 : goal 29 536084256 5 9 6 3 3 [2336, 5120, 544, 229376, 28672, 3584] :=
  @splitRule 29 536084256 5 8 6 3 3 [2336, 5120, 544, 229376, 28672, 3584] 10240 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1572 (by decide) (by decide) (by decide)) p1573

theorem c2173 : goal 29 536084256 5 10 7 4 3 [5120, 544, 229376, 28672, 3584] :=
  @splitRule 29 536084256 5 9 7 4 3 [5120, 544, 229376, 28672, 3584] 2336 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1571 (by decide) (by decide) (by decide)) c2172

theorem c2174 : goal 29 536084256 5 11 7 4 3 [544, 229376, 28672, 3584] :=
  @splitRule 29 536084256 5 10 7 4 3 [544, 229376, 28672, 3584] 5120 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1570 (by decide) (by decide) (by decide)) c2173

theorem c2175 : goal 29 536084256 5 12 7 5 3 [229376, 28672, 3584] :=
  @splitRule 29 536084256 5 11 7 5 3 [229376, 28672, 3584] 544 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c2171 (by decide) (by decide) (by decide)) (expand (k' := 7) (z' := 5) (w' := 3) c2174 (by decide) (by decide) (by decide))

theorem c2176 : goal 29 536084384 6 13 7 5 3 [229376, 28672, 3584, 448] :=
  @pairRule 29 536084384 5 12 7 5 3 [229376, 28672, 3584, 448] 7 8 (by decide) rfl c2175

theorem c2177 : goal 29 536346528 7 13 7 5 3 [1310720, 786433, 229376, 28672, 3584, 448] :=
  @pinRule 29 536346528 6 13 7 5 3 [1310720, 786433, 229376, 28672, 3584, 448] 18 rfl c2176

theorem c2178 : goal 29 536084352 5 9 6 3 3 [2432, 5120, 640, 229376, 28672, 3584] :=
  @splitRule 29 536084352 5 8 6 3 3 [2432, 5120, 640, 229376, 28672, 3584] 10240 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1576 (by decide) (by decide) (by decide)) p1577

theorem c2179 : goal 29 536084352 5 10 7 4 3 [5120, 640, 229376, 28672, 3584] :=
  @splitRule 29 536084352 5 9 7 4 3 [5120, 640, 229376, 28672, 3584] 2432 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1575 (by decide) (by decide) (by decide)) c2178

theorem c2180 : goal 29 536084352 5 11 7 4 3 [640, 229376, 28672, 3584] :=
  @splitRule 29 536084352 5 10 7 4 3 [640, 229376, 28672, 3584] 5120 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1574 (by decide) (by decide) (by decide)) c2179

theorem c2181 : goal 29 536084352 5 12 7 5 3 [229376, 28672, 3584] :=
  @splitRule 29 536084352 5 11 7 5 3 [229376, 28672, 3584] 640 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c2171 (by decide) (by decide) (by decide)) (expand (k' := 7) (z' := 5) (w' := 3) c2180 (by decide) (by decide) (by decide))

theorem c2182 : goal 29 536346496 6 12 7 5 3 [1310720, 786433, 229376, 28672, 3584] :=
  @pinRule 29 536346496 5 12 7 5 3 [1310720, 786433, 229376, 28672, 3584] 18 rfl c2181

theorem c2183 : goal 29 536346560 7 12 7 5 3 [524352, 1310720, 786433, 229376, 28672, 3584, 448] :=
  @pinRule 29 536346560 6 12 7 5 3 [524352, 1310720, 786433, 229376, 28672, 3584, 448] 6 rfl c2182

theorem c2184 : goal 29 536870880 7 10 6 3 3 [896, 96, 524320, 524352, 1310720, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870880 7 9 6 3 3 [896, 96, 524320, 524352, 1310720, 786433, 229376, 28672, 3584, 448] 1049600 (by decide +kernel) p1580 p1581

theorem c2185 : goal 29 536870880 7 11 7 4 3 [96, 524320, 524352, 1310720, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870880 7 10 7 4 3 [96, 524320, 524352, 1310720, 786433, 229376, 28672, 3584, 448] 896 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1579 (by decide) (by decide) (by decide)) c2184

theorem c2186 : goal 29 536870880 7 12 7 4 3 [524320, 524352, 1310720, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870880 7 11 7 4 3 [524320, 524352, 1310720, 786433, 229376, 28672, 3584, 448] 96 (by decide +kernel) p1578 c2185

theorem c2187 : goal 29 536870880 7 13 7 5 3 [524352, 1310720, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870880 7 12 7 5 3 [524352, 1310720, 786433, 229376, 28672, 3584, 448] 524320 (by decide +kernel) c2183 (expand (k' := 7) (z' := 5) (w' := 3) c2186 (by decide) (by decide) (by decide))

theorem c2188 : goal 29 536870880 7 14 7 5 3 [1310720, 786433, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870880 7 13 7 5 3 [1310720, 786433, 229376, 28672, 3584, 448] 524352 (by decide +kernel) c2177 c2187

theorem c2189 : goal 29 536870882 8 14 7 5 3 [1310720, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 536870882 7 14 7 5 3 [1310720, 3145730, 786433, 229376, 28672, 3584, 448, 7] 1 rfl c2188

theorem c2190 : goal 29 532150274 5 9 5 3 3 [6144, 1310720, 3145730, 229376, 28672] :=
  @splitRule 29 532150274 5 8 5 3 3 [6144, 1310720, 3145730, 229376, 28672] 8396802 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1583 (by decide) (by decide) (by decide)) p1584

theorem c2191 : goal 29 532150274 5 10 5 3 3 [1310720, 3145730, 229376, 28672] :=
  @splitRule 29 532150274 5 9 5 3 3 [1310720, 3145730, 229376, 28672] 6144 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1582 (by decide) (by decide) (by decide)) c2190

theorem c2192 : goal 29 532151298 6 11 5 3 3 [1310720, 3145730, 229376, 28672, 3584] :=
  @pairRule 29 532151298 5 10 5 3 3 [1310720, 3145730, 229376, 28672, 3584] 10 11 (by decide) rfl c2191

theorem c2193 : goal 29 536346370 6 8 5 2 3 [9218, 8421376, 25169920, 4195072, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536346370 6 7 5 2 3 [9218, 8421376, 25169920, 4195072, 1310720, 3145730, 229376, 28672, 3584] 16778240 (by decide +kernel) (expand (k' := 5) (z' := 2) (w' := 3) p1588 (by decide) (by decide) (by decide)) p1589

theorem c2194 : goal 29 536346370 6 9 6 3 3 [8421376, 25169920, 4195072, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536346370 6 8 6 3 3 [8421376, 25169920, 4195072, 1310720, 3145730, 229376, 28672, 3584] 9218 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1587 (by decide) (by decide) (by decide)) c2193

theorem c2195 : goal 29 536346370 6 10 6 3 3 [25169920, 4195072, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536346370 6 9 6 3 3 [25169920, 4195072, 1310720, 3145730, 229376, 28672, 3584] 8421376 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1586 (by decide) (by decide) (by decide)) c2194

theorem c2196 : goal 29 536346370 6 11 7 4 3 [4195072, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536346370 6 10 7 4 3 [4195072, 1310720, 3145730, 229376, 28672, 3584] 25169920 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1585 (by decide) (by decide) (by decide)) c2195

theorem c2197 : goal 29 536346370 6 12 8 5 3 [1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536346370 6 11 8 5 3 [1310720, 3145730, 229376, 28672, 3584] 4195072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c2192 (by decide) (by decide) (by decide)) c2196

theorem c2198 : goal 29 536346498 7 13 8 5 3 [1310720, 3145730, 229376, 28672, 3584, 448] :=
  @pairRule 29 536346498 6 12 8 5 3 [1310720, 3145730, 229376, 28672, 3584, 448] 7 8 (by decide) rfl c2197

theorem c2199 : goal 29 536870402 6 8 5 2 3 [9218, 8421376, 25169920, 4719104, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536870402 6 7 5 2 3 [9218, 8421376, 25169920, 4719104, 1310720, 3145730, 229376, 28672, 3584] 16778240 (by decide +kernel) (expand (k' := 5) (z' := 2) (w' := 3) p1593 (by decide) (by decide) (by decide)) p1594

theorem c2200 : goal 29 536870402 6 9 6 3 3 [8421376, 25169920, 4719104, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536870402 6 8 6 3 3 [8421376, 25169920, 4719104, 1310720, 3145730, 229376, 28672, 3584] 9218 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1592 (by decide) (by decide) (by decide)) c2199

theorem c2201 : goal 29 536870402 6 10 6 3 3 [25169920, 4719104, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536870402 6 9 6 3 3 [25169920, 4719104, 1310720, 3145730, 229376, 28672, 3584] 8421376 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1591 (by decide) (by decide) (by decide)) c2200

theorem c2202 : goal 29 536870402 6 11 7 4 3 [4719104, 1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536870402 6 10 7 4 3 [4719104, 1310720, 3145730, 229376, 28672, 3584] 25169920 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1590 (by decide) (by decide) (by decide)) c2201

theorem c2203 : goal 29 536870402 6 12 8 5 3 [1310720, 3145730, 229376, 28672, 3584] :=
  @splitRule 29 536870402 6 11 8 5 3 [1310720, 3145730, 229376, 28672, 3584] 4719104 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) c2192 (by decide) (by decide) (by decide)) c2202

theorem c2204 : goal 29 536870466 7 12 8 5 3 [524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @pinRule 29 536870466 6 12 8 5 3 [524384, 1310720, 3145730, 229376, 28672, 3584, 448] 6 rfl c2203

theorem c2205 : goal 29 536345056 6 9 7 4 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 448] :=
  @splitRule 29 536345056 6 8 7 4 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 448] 264320 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1596 (by decide) (by decide) (by decide)) p1597

theorem c2206 : goal 29 536346080 7 10 7 4 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @pairRule 29 536346080 6 9 7 4 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] 10 11 (by decide) rfl c2205

theorem c2207 : goal 29 532151776 6 9 7 4 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 448] :=
  @splitRule 29 532151776 6 8 7 4 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 448] 263296 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1598 (by decide) (by decide) (by decide)) p1599

theorem c2208 : goal 29 532152288 7 9 7 4 3 [524802, 12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @pinRule 29 532152288 6 9 7 4 3 [524802, 12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] 9 rfl c2207

theorem c2209 : goal 29 536870882 7 10 8 4 3 [524802, 12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870882 7 9 8 4 3 [524802, 12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] 4718594 (by decide +kernel) c2208 (expand (k' := 7) (z' := 3) (w' := 3) p1600 (by decide) (by decide) (by decide))

theorem c2210 : goal 29 536870882 7 11 9 5 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870882 7 10 9 5 3 [12582944, 416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] 524802 (by decide +kernel) (expand (k' := 8) (z' := 5) (w' := 3) c2206 (by decide) (by decide) (by decide)) c2209

theorem c2211 : goal 29 536870882 7 12 10 6 3 [416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870882 7 11 10 6 3 [416, 524384, 1310720, 3145730, 229376, 28672, 3584, 448] 12582944 (by decide +kernel) (expand (k' := 9) (z' := 6) (w' := 3) p1595 (by decide) (by decide) (by decide)) c2210

theorem c2212 : goal 29 536870882 7 13 11 7 3 [524384, 1310720, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870882 7 12 11 7 3 [524384, 1310720, 3145730, 229376, 28672, 3584, 448] 416 (by decide +kernel) (expand (k' := 10) (z' := 7) (w' := 3) c2204 (by decide) (by decide) (by decide)) c2211

theorem c2213 : goal 29 536870882 7 14 12 8 3 [1310720, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 536870882 7 13 12 8 3 [1310720, 3145730, 229376, 28672, 3584, 448] 524384 (by decide +kernel) (expand (k' := 11) (z' := 8) (w' := 3) c2198 (by decide) (by decide) (by decide)) c2212

theorem c2214 : goal 29 536870883 8 14 12 8 3 [1, 1310720, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 536870883 7 14 12 8 3 [1, 1310720, 3145730, 786433, 229376, 28672, 3584, 448, 7] 0 rfl c2213

theorem c2215 : goal 29 536870883 8 15 12 8 3 [1310720, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 536870883 8 14 12 8 3 [1310720, 3145730, 786433, 229376, 28672, 3584, 448, 7] 1 (by decide +kernel) (expand (k' := 12) (z' := 8) (w' := 3) c2189 (by decide) (by decide) (by decide)) c2214

theorem c2216 : goal 29 536870883 8 16 12 8 3 [3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 536870883 8 15 12 8 3 [3145730, 786433, 229376, 28672, 3584, 448, 7] 1310720 (by decide +kernel) (expand (k' := 12) (z' := 8) (w' := 3) c2168 (by decide) (by decide) (by decide)) c2215

theorem c2217 : goal 29 536870899 9 17 12 8 3 [3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 536870899 8 16 12 8 3 [3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl c2216

theorem c2218 : goal 29 524021763 6 10 1 1 3 [17825792, 3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 524021763 6 9 1 1 3 [17825792, 3145730, 786433, 229376, 28672, 7] 33558528 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1602 (by decide) (by decide) (by decide)) p1603

theorem c2219 : goal 29 524021763 6 11 1 1 3 [3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 524021763 6 10 1 1 3 [3145730, 786433, 229376, 28672, 7] 17825792 (by decide +kernel) p1601 c2218

theorem c2220 : goal 29 521140481 5 10 3 2 3 [264448, 786433, 229376, 28672] :=
  @splitRule 29 521140481 5 9 3 2 3 [264448, 786433, 229376, 28672] 257 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 3) p1604 (by decide) (by decide) (by decide)) p1605

theorem c2221 : goal 29 521140483 6 10 3 2 3 [264448, 3145730, 786433, 229376, 28672, 7] :=
  @pinRule 29 521140483 5 10 3 2 3 [264448, 3145730, 786433, 229376, 28672, 7] 1 rfl c2220

theorem c2222 : goal 29 523237635 5 9 5 3 3 [264448, 786433, 229376, 28672, 7] :=
  @splitRule 29 523237635 5 8 5 3 3 [264448, 786433, 229376, 28672, 7] 2625536 (by decide +kernel) p1606 (expand (k' := 4) (z' := 2) (w' := 3) p1607 (by decide) (by decide) (by decide))

theorem c2223 : goal 29 524286211 6 10 5 3 3 [3145728, 264448, 3145730, 786433, 229376, 28672, 7] :=
  @pairRule 29 524286211 5 9 5 3 3 [3145728, 264448, 3145730, 786433, 229376, 28672, 7] 20 21 (by decide) rfl c2222

theorem c2224 : goal 29 524286211 6 11 5 3 3 [264448, 3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 524286211 6 10 5 3 3 [264448, 3145730, 786433, 229376, 28672, 7] 3145728 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2221 (by decide) (by decide) (by decide)) c2223

theorem c2225 : goal 29 524286211 6 12 6 4 3 [3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 524286211 6 11 6 4 3 [3145730, 786433, 229376, 28672, 7] 264448 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2219 (by decide) (by decide) (by decide)) c2224

theorem c2226 : goal 29 524287235 7 13 6 4 3 [3145730, 786433, 229376, 28672, 3584, 7] :=
  @pairRule 29 524287235 6 12 6 4 3 [3145730, 786433, 229376, 28672, 3584, 7] 10 11 (by decide) rfl c2225

theorem c2227 : goal 29 522452512 5 10 2 2 3 [544, 229376, 28672, 3584] :=
  @splitRule 29 522452512 5 9 2 2 3 [544, 229376, 28672, 3584] 2101248 (by decide +kernel) p1608 (expand (k' := 2) (z' := 2) (w' := 3) p1609 (by decide) (by decide) (by decide))

theorem c2228 : goal 29 522452514 6 11 2 2 3 [544, 3145730, 229376, 28672, 3584] :=
  @pairRule 29 522452514 5 10 2 2 3 [544, 3145730, 229376, 28672, 3584] 1 21 (by decide) rfl c2227

theorem c2229 : goal 29 522452515 7 11 2 2 3 [544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @pinRule 29 522452515 6 11 2 2 3 [544, 3145730, 786433, 229376, 28672, 3584, 7] 0 rfl c2228

theorem c2230 : goal 29 522973443 6 10 1 1 3 [524544, 3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 522973443 6 9 1 1 3 [524544, 3145730, 786433, 229376, 28672, 7] 16777472 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1610 (by decide) (by decide) (by decide)) p1611

theorem c2231 : goal 29 522973955 7 10 1 1 3 [524544, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @pinRule 29 522973955 6 10 1 1 3 [524544, 544, 3145730, 786433, 229376, 28672, 3584, 7] 9 rfl c2230

theorem c2232 : goal 29 522977059 7 10 4 2 3 [3104, 524544, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 522977059 7 9 4 2 3 [3104, 524544, 544, 3145730, 786433, 229376, 28672, 3584, 7] 4352 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 3) p1612 (by decide) (by decide) (by decide)) p1613

theorem c2233 : goal 29 522977059 7 11 5 3 3 [524544, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 522977059 7 10 5 3 3 [524544, 544, 3145730, 786433, 229376, 28672, 3584, 7] 3104 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) c2231 (by decide) (by decide) (by decide)) c2232

theorem c2234 : goal 29 522977059 7 12 5 3 3 [544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 522977059 7 11 5 3 3 [544, 3145730, 786433, 229376, 28672, 3584, 7] 524544 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2229 (by decide) (by decide) (by decide)) c2233

theorem c2235 : goal 29 524274467 6 9 4 3 3 [557056, 1310720, 544, 3145730, 786433, 229376, 3584, 7] :=
  @splitRule 29 524274467 6 8 4 3 3 [557056, 1310720, 544, 3145730, 786433, 229376, 3584, 7] 524320 (by decide +kernel) p1615 (expand (k' := 4) (z' := 3) (w' := 3) p1616 (by decide) (by decide) (by decide))

theorem c2236 : goal 29 524274467 6 10 4 3 3 [1310720, 544, 3145730, 786433, 229376, 3584, 7] :=
  @splitRule 29 524274467 6 9 4 3 3 [1310720, 544, 3145730, 786433, 229376, 3584, 7] 557056 (by decide +kernel) p1614 c2235

theorem c2237 : goal 29 524282659 7 11 4 3 3 [1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @pairRule 29 524282659 6 10 4 3 3 [1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 13 14 (by decide) rfl c2236

theorem c2238 : goal 29 523758371 6 9 5 3 3 [2129920, 1310720, 544, 3145730, 786433, 229376, 3584, 7] :=
  @splitRule 29 523758371 6 8 5 3 3 [2129920, 1310720, 544, 3145730, 786433, 229376, 3584, 7] 2 (by decide +kernel) p1618 p1619

theorem c2239 : goal 29 523758371 6 10 5 3 3 [1310720, 544, 3145730, 786433, 229376, 3584, 7] :=
  @splitRule 29 523758371 6 9 5 3 3 [1310720, 544, 3145730, 786433, 229376, 3584, 7] 2129920 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1617 (by decide) (by decide) (by decide)) c2238

theorem c2240 : goal 29 523762467 7 10 5 3 3 [5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @pinRule 29 523762467 6 10 5 3 3 [5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 12 rfl c2239

theorem c2241 : goal 29 522190083 6 9 3 2 3 [525312, 5120, 1310720, 3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 522190083 6 8 3 2 3 [525312, 5120, 1310720, 3145730, 786433, 229376, 28672, 7] 526592 (by decide +kernel) p1620 p1621

theorem c2242 : goal 29 522190595 7 9 3 2 3 [525312, 5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @pinRule 29 522190595 6 9 3 2 3 [525312, 5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 9 rfl c2241

theorem c2243 : goal 29 524287779 7 9 6 3 3 [2097184, 525312, 5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 524287779 7 8 6 3 3 [2097184, 525312, 5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 528640 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1622 (by decide) (by decide) (by decide)) p1623

theorem c2244 : goal 29 524287779 7 10 6 3 3 [525312, 5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 524287779 7 9 6 3 3 [525312, 5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 2097184 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c2242 (by decide) (by decide) (by decide)) c2243

theorem c2245 : goal 29 524287779 7 11 6 3 3 [5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 524287779 7 10 6 3 3 [5120, 1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 525312 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c2240 (by decide) (by decide) (by decide)) c2244

theorem c2246 : goal 29 524287779 7 12 6 3 3 [1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 524287779 7 11 6 3 3 [1310720, 544, 3145730, 786433, 229376, 28672, 3584, 7] 5120 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c2237 (by decide) (by decide) (by decide)) c2245

theorem c2247 : goal 29 524287779 7 13 6 3 3 [544, 3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 524287779 7 12 6 3 3 [544, 3145730, 786433, 229376, 28672, 3584, 7] 1310720 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) c2234 (by decide) (by decide) (by decide)) c2246

theorem c2248 : goal 29 524287779 7 14 6 4 3 [3145730, 786433, 229376, 28672, 3584, 7] :=
  @splitRule 29 524287779 7 13 6 4 3 [3145730, 786433, 229376, 28672, 3584, 7] 544 (by decide +kernel) c2226 (expand (k' := 6) (z' := 4) (w' := 3) c2247 (by decide) (by decide) (by decide))

theorem c2249 : goal 29 524287787 8 14 6 4 3 [12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 524287787 7 14 6 4 3 [12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 3 rfl c2248

theorem c2250 : goal 29 507248130 5 10 5 3 3 [3145730, 229376, 28672, 3584] :=
  @splitRule 29 507248130 5 9 5 3 3 [3145730, 229376, 28672, 3584] 34078722 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1624 (by decide) (by decide) (by decide)) p1625

theorem c2251 : goal 29 507510274 6 11 5 3 3 [3145730, 786433, 229376, 28672, 3584] :=
  @pairRule 29 507510274 5 10 5 3 3 [3145730, 786433, 229376, 28672, 3584] 18 19 (by decide) rfl c2250

theorem c2252 : goal 29 524287523 6 9 2 1 3 [262656, 34, 16777249, 3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287523 6 8 2 1 3 [262656, 34, 16777249, 3145730, 786433, 229376, 28672, 3584] 524320 (by decide +kernel) p1628 (expand (k' := 2) (z' := 1) (w' := 3) p1629 (by decide) (by decide) (by decide))

theorem c2253 : goal 29 524287523 6 10 3 2 3 [34, 16777249, 3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287523 6 9 3 2 3 [34, 16777249, 3145730, 786433, 229376, 28672, 3584] 262656 (by decide +kernel) p1627 (expand (k' := 3) (z' := 2) (w' := 3) c2252 (by decide) (by decide) (by decide))

theorem c2254 : goal 29 524287523 6 11 3 2 3 [16777249, 3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287523 6 10 3 2 3 [16777249, 3145730, 786433, 229376, 28672, 3584] 34 (by decide +kernel) p1626 c2253

theorem c2255 : goal 29 524287523 6 12 6 3 3 [3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287523 6 11 6 3 3 [3145730, 786433, 229376, 28672, 3584] 16777249 (by decide +kernel) c2251 (expand (k' := 5) (z' := 2) (w' := 3) c2254 (by decide) (by decide) (by decide))

theorem c2256 : goal 29 524287539 7 13 6 3 3 [3145730, 786433, 229376, 28672, 3584, 56] :=
  @pairRule 29 524287539 6 12 6 3 3 [3145730, 786433, 229376, 28672, 3584, 56] 4 5 (by decide) rfl c2255

theorem c2257 : goal 29 524287543 8 13 6 3 3 [20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 524287543 7 13 6 3 3 [20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 2 rfl c2256

theorem c2258 : goal 29 524287747 6 9 2 1 3 [262656, 258, 16777473, 3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287747 6 8 2 1 3 [262656, 258, 16777473, 3145730, 786433, 229376, 28672, 3584] 524544 (by decide +kernel) p1632 (expand (k' := 2) (z' := 1) (w' := 3) p1633 (by decide) (by decide) (by decide))

theorem c2259 : goal 29 524287747 6 10 3 2 3 [258, 16777473, 3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287747 6 9 3 2 3 [258, 16777473, 3145730, 786433, 229376, 28672, 3584] 262656 (by decide +kernel) p1631 (expand (k' := 3) (z' := 2) (w' := 3) c2258 (by decide) (by decide) (by decide))

theorem c2260 : goal 29 524287747 6 11 3 2 3 [16777473, 3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287747 6 10 3 2 3 [16777473, 3145730, 786433, 229376, 28672, 3584] 258 (by decide +kernel) p1630 c2259

theorem c2261 : goal 29 524287747 6 12 6 3 3 [3145730, 786433, 229376, 28672, 3584] :=
  @splitRule 29 524287747 6 11 6 3 3 [3145730, 786433, 229376, 28672, 3584] 16777473 (by decide +kernel) c2251 (expand (k' := 5) (z' := 2) (w' := 3) c2260 (by decide) (by decide) (by decide))

theorem c2262 : goal 29 524287755 7 12 6 3 3 [264, 3145730, 786433, 229376, 28672, 3584, 56] :=
  @pinRule 29 524287755 6 12 6 3 3 [264, 3145730, 786433, 229376, 28672, 3584, 56] 3 rfl c2261

theorem c2263 : goal 29 524287759 8 12 6 3 3 [264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 524287759 7 12 6 3 3 [264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 2 rfl c2262

theorem c2264 : goal 29 522977087 8 10 3 2 3 [544, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 522977087 8 9 3 2 3 [544, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 1028 (by decide +kernel) p1635 (expand (k' := 3) (z' := 2) (w' := 3) p1636 (by decide) (by decide) (by decide))

theorem c2265 : goal 29 522977087 8 11 3 2 3 [48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 522977087 8 10 3 2 3 [48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 544 (by decide +kernel) p1634 c2264

theorem c2266 : goal 29 523763517 8 9 3 2 3 [2097664, 1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 523763517 8 8 3 2 3 [2097664, 1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 2098176 (by decide +kernel) p1638 (expand (k' := 3) (z' := 2) (w' := 3) p1639 (by decide) (by decide) (by decide))

theorem c2267 : goal 29 523763517 8 10 3 2 3 [1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 523763517 8 9 3 2 3 [1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 2097664 (by decide +kernel) p1637 c2266

theorem c2268 : goal 29 524287807 8 9 6 3 3 [2097696, 524290, 1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 8 6 3 3 [2097696, 524290, 1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 5 (by decide +kernel) p1641 (expand (k' := 6) (z' := 3) (w' := 3) p1642 (by decide) (by decide) (by decide))

theorem c2269 : goal 29 524287807 8 10 7 4 3 [524290, 1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 9 7 4 3 [524290, 1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 2097696 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1640 (by decide) (by decide) (by decide)) c2268

theorem c2270 : goal 29 524287807 8 11 7 4 3 [1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 10 7 4 3 [1310720, 48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 524290 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2267 (by decide) (by decide) (by decide)) c2269

theorem c2271 : goal 29 524287807 8 12 7 4 3 [48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 11 7 4 3 [48, 264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 1310720 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2265 (by decide) (by decide) (by decide)) c2270

theorem c2272 : goal 29 524287807 8 13 7 4 3 [264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 12 7 4 3 [264, 20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 48 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2263 (by decide) (by decide) (by decide)) c2271

theorem c2273 : goal 29 524287807 8 14 7 4 3 [20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 13 7 4 3 [20, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 264 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2257 (by decide) (by decide) (by decide)) c2272

theorem c2274 : goal 29 524287807 8 15 7 4 3 [12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @splitRule 29 524287807 8 14 7 4 3 [12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 20 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) c2249 (by decide) (by decide) (by decide)) c2273

theorem c2275 : goal 29 524287935 9 16 7 4 3 [12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 524287935 8 15 7 4 3 [12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl c2274

theorem c2276 : goal 29 531876194 5 10 4 3 3 [12582976, 3145730, 229376, 448] :=
  @splitRule 29 531876194 5 9 4 3 3 [12582976, 3145730, 229376, 448] 32800 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1643 (by decide) (by decide) (by decide)) p1644

theorem c2277 : goal 29 531876195 6 10 4 3 3 [12582976, 3145730, 786433, 229376, 448, 7] :=
  @pinRule 29 531876195 5 10 4 3 3 [12582976, 3145730, 786433, 229376, 448, 7] 0 rfl c2276

theorem c2278 : goal 29 536594787 6 10 5 3 3 [4718592, 12582976, 3145730, 786433, 229376, 448, 7] :=
  @splitRule 29 536594787 6 9 5 3 3 [4718592, 12582976, 3145730, 786433, 229376, 448, 7] 1 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1645 (by decide) (by decide) (by decide)) p1646

theorem c2279 : goal 29 536594787 6 11 5 3 3 [12582976, 3145730, 786433, 229376, 448, 7] :=
  @splitRule 29 536594787 6 10 5 3 3 [12582976, 3145730, 786433, 229376, 448, 7] 4718592 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2277 (by decide) (by decide) (by decide)) c2278

theorem c2280 : goal 29 536594795 7 11 5 3 3 [12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @pinRule 29 536594795 6 11 5 3 3 [12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 3 rfl c2279

theorem c2281 : goal 29 536332615 6 9 5 3 3 [1048577, 262148, 12582976, 3145730, 786433, 229376, 448, 7] :=
  @splitRule 29 536332615 6 8 5 3 3 [1048577, 262148, 12582976, 3145730, 786433, 229376, 448, 7] 33024 (by decide +kernel) p1648 (expand (k' := 5) (z' := 3) (w' := 3) p1649 (by decide) (by decide) (by decide))

theorem c2282 : goal 29 536332615 6 10 5 3 3 [262148, 12582976, 3145730, 786433, 229376, 448, 7] :=
  @splitRule 29 536332615 6 9 5 3 3 [262148, 12582976, 3145730, 786433, 229376, 448, 7] 1048577 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1647 (by decide) (by decide) (by decide)) c2281

theorem c2283 : goal 29 536332623 7 10 5 3 3 [262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @pinRule 29 536332623 6 10 5 3 3 [262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 3 rfl c2282

theorem c2284 : goal 29 536856943 7 8 4 2 3 [33024, 4194312, 524320, 262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @splitRule 29 536856943 7 7 4 2 3 [33024, 4194312, 524320, 262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 5242880 (by decide +kernel) p1652 (expand (k' := 4) (z' := 2) (w' := 3) p1653 (by decide) (by decide) (by decide))

theorem c2285 : goal 29 536856943 7 9 4 2 3 [4194312, 524320, 262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @splitRule 29 536856943 7 8 4 2 3 [4194312, 524320, 262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 33024 (by decide +kernel) p1651 c2284

theorem c2286 : goal 29 536856943 7 10 5 3 3 [524320, 262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @splitRule 29 536856943 7 9 5 3 3 [524320, 262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 4194312 (by decide +kernel) p1650 (expand (k' := 5) (z' := 3) (w' := 3) c2285 (by decide) (by decide) (by decide))

theorem c2287 : goal 29 536856943 7 11 5 3 3 [262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @splitRule 29 536856943 7 10 5 3 3 [262148, 12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 524320 (by decide +kernel) c2283 c2286

theorem c2288 : goal 29 536856943 7 12 5 3 3 [12582976, 12, 3145730, 786433, 229376, 448, 56, 7] :=
  @splitRule 29 536856943 7 11 5 3 3 [12582976, 12, 3145730, 786433, 229376, 448, 56, 7] 262148 (by decide +kernel) c2280 c2287

theorem c2289 : goal 29 536865135 8 13 5 3 3 [12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 536865135 7 12 5 3 3 [12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 13 14 (by decide) rfl c2288

theorem c2290 : goal 29 536508478 5 9 6 3 3 [4112, 12, 3145730, 28672, 56, 7] :=
  @splitRule 29 536508478 5 8 6 3 3 [4112, 12, 3145730, 28672, 56, 7] 26624 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1654 (by decide) (by decide) (by decide)) p1655

theorem c2291 : goal 29 536574014 6 10 6 3 3 [4112, 12, 3145730, 229376, 28672, 56, 7] :=
  @pairRule 29 536574014 5 9 6 3 3 [4112, 12, 3145730, 229376, 28672, 56, 7] 16 17 (by decide) rfl c2290

theorem c2292 : goal 29 536574078 7 10 6 3 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 536574078 6 10 6 3 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] 6 rfl c2291

theorem c2293 : goal 29 531298686 7 9 4 3 3 [33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 531298686 7 8 4 3 3 [33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] 2064 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1656 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 3) p1657 (by decide) (by decide) (by decide))

theorem c2294 : goal 29 536607102 7 8 5 2 3 [73728, 5308416, 33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536607102 7 7 5 2 3 [73728, 5308416, 33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] 131088 (by decide +kernel) p1659 (expand (k' := 5) (z' := 2) (w' := 3) p1660 (by decide) (by decide) (by decide))

theorem c2295 : goal 29 536607102 7 9 5 2 3 [5308416, 33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536607102 7 8 5 2 3 [5308416, 33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] 73728 (by decide +kernel) p1658 c2294

theorem c2296 : goal 29 536607102 7 10 6 3 3 [33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536607102 7 9 6 3 3 [33024, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] 5308416 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2293 (by decide) (by decide) (by decide)) c2295

theorem c2297 : goal 29 536607102 7 11 6 3 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536607102 7 10 6 3 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56, 7] 33024 (by decide +kernel) c2292 c2296

theorem c2298 : goal 29 536869246 8 12 6 3 3 [4112, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 536869246 7 11 6 3 3 [4112, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 18 19 (by decide) rfl c2297

theorem c2299 : goal 29 536860702 6 9 7 4 3 [2064, 264194, 4112, 12, 3145730, 229376, 28672, 56] :=
  @splitRule 29 536860702 6 8 7 4 3 [2064, 264194, 4112, 12, 3145730, 229376, 28672, 56] 3407872 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1663 (by decide) (by decide) (by decide)) p1664

theorem c2300 : goal 29 536860702 6 10 7 4 3 [264194, 4112, 12, 3145730, 229376, 28672, 56] :=
  @splitRule 29 536860702 6 9 7 4 3 [264194, 4112, 12, 3145730, 229376, 28672, 56] 2064 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1662 (by decide) (by decide) (by decide)) c2299

theorem c2301 : goal 29 536860702 6 11 8 5 3 [4112, 12, 3145730, 229376, 28672, 56] :=
  @splitRule 29 536860702 6 10 8 5 3 [4112, 12, 3145730, 229376, 28672, 56] 264194 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) p1661 (by decide) (by decide) (by decide)) c2300

theorem c2302 : goal 29 536860766 7 11 8 5 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] :=
  @pinRule 29 536860766 6 11 8 5 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] 6 rfl c2301

theorem c2303 : goal 29 536856942 6 10 7 4 3 [8480, 12582976, 12, 3145730, 229376, 448, 56] :=
  @splitRule 29 536856942 6 9 7 4 3 [8480, 12582976, 12, 3145730, 229376, 448, 56] 51200 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1665 (by decide) (by decide) (by decide)) p1666

theorem c2304 : goal 29 536861038 7 10 7 4 3 [8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] :=
  @pinRule 29 536861038 6 10 7 4 3 [8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] 12 rfl c2303

theorem c2305 : goal 29 536869246 7 9 7 3 3 [16418, 8208, 8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] :=
  @splitRule 29 536869246 7 8 7 3 3 [16418, 8208, 8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] 6176 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1668 (by decide) (by decide) (by decide)) p1669

theorem c2306 : goal 29 536869246 7 10 8 4 3 [8208, 8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] :=
  @splitRule 29 536869246 7 9 8 4 3 [8208, 8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] 16418 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1667 (by decide) (by decide) (by decide)) c2305

theorem c2307 : goal 29 536869246 7 11 8 4 3 [8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] :=
  @splitRule 29 536869246 7 10 8 4 3 [8480, 4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] 8208 (by decide +kernel) (expand (k' := 8) (z' := 4) (w' := 3) c2304 (by decide) (by decide) (by decide)) c2306

theorem c2308 : goal 29 536869246 7 12 9 5 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] :=
  @splitRule 29 536869246 7 11 9 5 3 [4112, 12582976, 12, 3145730, 229376, 28672, 448, 56] 8480 (by decide +kernel) c2302 c2307

theorem c2309 : goal 29 536869247 8 12 9 5 3 [1, 4112, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 536869247 7 12 9 5 3 [1, 4112, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 0 rfl c2308

theorem c2310 : goal 29 536869247 8 13 9 5 3 [4112, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536869247 8 12 9 5 3 [4112, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 1 (by decide +kernel) (expand (k' := 9) (z' := 5) (w' := 3) c2298 (by decide) (by decide) (by decide)) c2309

theorem c2311 : goal 29 536869247 8 14 9 5 3 [12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536869247 8 13 9 5 3 [12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 4112 (by decide +kernel) (expand (k' := 9) (z' := 5) (w' := 3) c2289 (by decide) (by decide) (by decide)) c2310

theorem c2312 : goal 29 536870271 9 15 9 5 3 [12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 536870271 8 14 9 5 3 [12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl c2311

theorem c2313 : goal 29 531888130 5 10 2 2 3 [6144, 3145730, 229376, 28672] :=
  @splitRule 29 531888130 5 9 2 2 3 [6144, 3145730, 229376, 28672] 8421376 (by decide +kernel) p1671 (expand (k' := 2) (z' := 2) (w' := 3) p1672 (by decide) (by decide) (by decide))

theorem c2314 : goal 29 531888130 5 11 2 2 3 [3145730, 229376, 28672] :=
  @splitRule 29 531888130 5 10 2 2 3 [3145730, 229376, 28672] 6144 (by decide +kernel) p1670 c2313

theorem c2315 : goal 29 531888194 6 11 2 2 3 [12582976, 3145730, 229376, 28672, 448] :=
  @pinRule 29 531888194 5 11 2 2 3 [12582976, 3145730, 229376, 28672, 448] 6 rfl c2314

theorem c2316 : goal 29 531889506 6 11 5 3 3 [1312, 12582976, 3145730, 229376, 28672, 448] :=
  @splitRule 29 531889506 6 10 5 3 3 [1312, 12582976, 3145730, 229376, 28672, 448] 256 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) p1673 (by decide) (by decide) (by decide)) p1674

theorem c2317 : goal 29 531889506 6 12 6 4 3 [12582976, 3145730, 229376, 28672, 448] :=
  @splitRule 29 531889506 6 11 6 4 3 [12582976, 3145730, 229376, 28672, 448] 1312 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2315 (by decide) (by decide) (by decide)) c2316

theorem c2318 : goal 29 531890018 7 12 6 4 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448] :=
  @pinRule 29 531890018 6 12 6 4 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448] 9 rfl c2317

theorem c2319 : goal 29 531890162 7 9 4 2 3 [1026, 48, 18, 144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 531890162 7 8 4 2 3 [1026, 48, 18, 144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] 3149824 (by decide +kernel) p1678 p1679

theorem c2320 : goal 29 531890162 7 10 4 2 3 [48, 18, 144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 531890162 7 9 4 2 3 [48, 18, 144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] 1026 (by decide +kernel) p1677 c2319

theorem c2321 : goal 29 531890162 7 11 5 3 3 [18, 144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 531890162 7 10 5 3 3 [18, 144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] 48 (by decide +kernel) p1676 (expand (k' := 5) (z' := 3) (w' := 3) c2320 (by decide) (by decide) (by decide))

theorem c2322 : goal 29 531890162 7 12 5 3 3 [144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 531890162 7 11 5 3 3 [144, 640, 12582976, 3145730, 229376, 28672, 3584, 448] 18 (by decide +kernel) p1675 c2321

theorem c2323 : goal 29 531890162 7 13 6 4 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448] :=
  @splitRule 29 531890162 7 12 6 4 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448] 144 (by decide +kernel) c2318 (expand (k' := 6) (z' := 4) (w' := 3) c2322 (by decide) (by decide) (by decide))

theorem c2324 : goal 29 531890163 8 13 6 4 3 [640, 12582976, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 531890163 7 13 6 4 3 [640, 12582976, 3145730, 786433, 229376, 28672, 3584, 448, 7] 0 rfl c2323

theorem c2325 : goal 29 532413168 6 9 7 4 3 [144, 4144, 640, 12582976, 229376, 28672, 3584, 448] :=
  @splitRule 29 532413168 6 8 7 4 3 [144, 4144, 640, 12582976, 229376, 28672, 3584, 448] 24608 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 3) p1682 (by decide) (by decide) (by decide)) p1683

theorem c2326 : goal 29 532413168 6 10 7 4 3 [4144, 640, 12582976, 229376, 28672, 3584, 448] :=
  @splitRule 29 532413168 6 9 7 4 3 [4144, 640, 12582976, 229376, 28672, 3584, 448] 144 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1681 (by decide) (by decide) (by decide)) c2325

theorem c2327 : goal 29 532413168 6 11 8 5 3 [640, 12582976, 229376, 28672, 3584, 448] :=
  @splitRule 29 532413168 6 10 8 5 3 [640, 12582976, 229376, 28672, 3584, 448] 4144 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 3) p1680 (by decide) (by decide) (by decide)) c2326

theorem c2328 : goal 29 532413170 7 11 8 5 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 532413170 6 11 8 5 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] 1 rfl c2327

theorem c2329 : goal 29 532412787 6 9 5 2 3 [4144, 1281, 12582976, 3145730, 229376, 28672, 448, 7] :=
  @splitRule 29 532412787 6 8 5 2 3 [4144, 1281, 12582976, 3145730, 229376, 28672, 448, 7] 1081344 (by decide +kernel) (expand (k' := 5) (z' := 2) (w' := 3) p1685 (by decide) (by decide) (by decide)) p1686

theorem c2330 : goal 29 532412787 6 10 6 3 3 [1281, 12582976, 3145730, 229376, 28672, 448, 7] :=
  @splitRule 29 532412787 6 9 6 3 3 [1281, 12582976, 3145730, 229376, 28672, 448, 7] 4144 (by decide +kernel) p1684 c2329

theorem c2331 : goal 29 532413299 7 10 6 3 3 [1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] :=
  @pinRule 29 532413299 6 10 6 3 3 [1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] 9 rfl c2330

theorem c2332 : goal 29 532414451 7 9 7 3 3 [35072, 1152, 1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 532414451 7 8 7 3 3 [35072, 1152, 1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] 784 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1688 (by decide) (by decide) (by decide)) p1689

theorem c2333 : goal 29 532414451 7 10 8 4 3 [1152, 1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 532414451 7 9 8 4 3 [1152, 1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] 35072 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1687 (by decide) (by decide) (by decide)) c2332

theorem c2334 : goal 29 532414451 7 11 8 4 3 [1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 532414451 7 10 8 4 3 [1281, 640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] 1152 (by decide +kernel) (expand (k' := 8) (z' := 4) (w' := 3) c2331 (by decide) (by decide) (by decide)) c2333

theorem c2335 : goal 29 532414451 7 12 9 5 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 532414451 7 11 9 5 3 [640, 12582976, 3145730, 229376, 28672, 3584, 448, 7] 1281 (by decide +kernel) c2328 c2334

theorem c2336 : goal 29 532676595 8 13 9 5 3 [786432, 640, 12582976, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @pairRule 29 532676595 7 12 9 5 3 [786432, 640, 12582976, 3145730, 786433, 229376, 28672, 3584, 448, 7] 18 19 (by decide) rfl c2335

theorem c2337 : goal 29 532676595 8 14 9 5 3 [640, 12582976, 3145730, 786433, 229376, 28672, 3584, 448, 7] :=
  @splitRule 29 532676595 8 13 9 5 3 [640, 12582976, 3145730, 786433, 229376, 28672, 3584, 448, 7] 786432 (by decide +kernel) (expand (k' := 9) (z' := 5) (w' := 3) c2324 (by decide) (by decide) (by decide)) c2336

theorem c2338 : goal 29 532676603 9 14 9 5 3 [640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 532676603 8 14 9 5 3 [640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 3 rfl c2337

theorem c2339 : goal 29 527167549 6 10 3 2 3 [4194308, 12, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 527167549 6 9 3 2 3 [4194308, 12, 786433, 229376, 28672, 56, 7] 2097160 (by decide +kernel) p1690 p1691

theorem c2340 : goal 29 528216125 7 11 3 2 3 [4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] :=
  @pairRule 29 528216125 6 10 3 2 3 [4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] 20 21 (by decide) rfl c2339

theorem c2341 : goal 29 527694910 6 9 2 1 3 [1049616, 3074, 4194308, 12, 3145730, 229376, 28672, 56] :=
  @splitRule 29 527694910 6 8 2 1 3 [1049616, 3074, 4194308, 12, 3145730, 229376, 28672, 56] 1050656 (by decide +kernel) p1693 (expand (k' := 1) (z' := 0) (w' := 3) p1694 (by decide) (by decide) (by decide))

theorem c2342 : goal 29 527694910 6 10 3 2 3 [3074, 4194308, 12, 3145730, 229376, 28672, 56] :=
  @splitRule 29 527694910 6 9 3 2 3 [3074, 4194308, 12, 3145730, 229376, 28672, 56] 1049616 (by decide +kernel) p1692 c2341

theorem c2343 : goal 29 527694911 7 10 3 2 3 [3074, 4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] :=
  @pinRule 29 527694911 6 10 3 2 3 [3074, 4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] 0 rfl c2342

theorem c2344 : goal 29 527694911 6 10 5 3 3 [3074, 4194308, 12, 3145730, 229376, 28672, 56, 7] :=
  @splitRule 29 527694911 6 9 5 3 3 [3074, 4194308, 12, 3145730, 229376, 28672, 56, 7] 3088 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 3) p1695 (by decide) (by decide) (by decide)) p1696

theorem c2345 : goal 29 528219199 7 10 5 3 3 [524288, 3074, 4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] :=
  @pinRule 29 528219199 6 10 5 3 3 [524288, 3074, 4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] 19 rfl c2344

theorem c2346 : goal 29 528219199 7 11 5 3 3 [3074, 4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 528219199 7 10 5 3 3 [3074, 4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] 524288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 3) c2343 (by decide) (by decide) (by decide)) c2345

theorem c2347 : goal 29 528219199 7 12 6 4 3 [4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] :=
  @splitRule 29 528219199 7 11 6 4 3 [4194308, 12, 3145730, 786433, 229376, 28672, 56, 7] 3074 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 3) c2340 (by decide) (by decide) (by decide)) c2346

theorem c2348 : goal 29 528219263 8 12 6 4 3 [4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 528219263 7 12 6 4 3 [4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 6 rfl c2347

theorem c2349 : goal 29 524286983 5 10 6 3 3 [3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 524286983 5 9 6 3 3 [3145730, 786433, 229376, 28672, 7] 786432 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1697 (by decide) (by decide) (by decide)) p1698

theorem c2350 : goal 29 528481287 6 10 6 3 3 [4194308, 12582976, 3145730, 786433, 229376, 28672, 7] :=
  @pinRule 29 528481287 5 10 6 3 3 [4194308, 12582976, 3145730, 786433, 229376, 28672, 7] 22 rfl c2349

theorem c2351 : goal 29 528481543 7 10 6 3 3 [262400, 4194308, 12582976, 3145730, 786433, 229376, 28672, 448, 7] :=
  @pinRule 29 528481543 6 10 6 3 3 [262400, 4194308, 12582976, 3145730, 786433, 229376, 28672, 448, 7] 8 rfl c2350

theorem c2352 : goal 29 528481543 6 9 4 2 3 [4352, 262400, 4194308, 3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 528481543 6 8 4 2 3 [4352, 262400, 4194308, 3145730, 786433, 229376, 28672, 7] 32769 (by decide +kernel) p1700 p1701

theorem c2353 : goal 29 528481543 6 10 5 3 3 [262400, 4194308, 3145730, 786433, 229376, 28672, 7] :=
  @splitRule 29 528481543 6 9 5 3 3 [262400, 4194308, 3145730, 786433, 229376, 28672, 7] 4352 (by decide +kernel) p1699 (expand (k' := 5) (z' := 3) (w' := 3) c2352 (by decide) (by decide) (by decide))

theorem c2354 : goal 29 528481607 7 10 5 3 3 [64, 262400, 4194308, 12582976, 3145730, 786433, 229376, 28672, 448, 7] :=
  @pinRule 29 528481607 6 10 5 3 3 [64, 262400, 4194308, 12582976, 3145730, 786433, 229376, 28672, 448, 7] 6 rfl c2353

theorem c2355 : goal 29 528481607 7 11 6 3 3 [262400, 4194308, 12582976, 3145730, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 528481607 7 10 6 3 3 [262400, 4194308, 12582976, 3145730, 786433, 229376, 28672, 448, 7] 64 (by decide +kernel) c2351 (expand (k' := 6) (z' := 3) (w' := 3) c2354 (by decide) (by decide) (by decide))

theorem c2356 : goal 29 528481615 8 11 6 3 3 [262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @pinRule 29 528481615 7 11 6 3 3 [262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 3 rfl c2355

theorem c2357 : goal 29 528481647 7 9 7 3 3 [4129, 262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 528481647 7 8 7 3 3 [4129, 262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 7] 41 (by decide +kernel) p1703 (expand (k' := 6) (z' := 2) (w' := 3) p1704 (by decide) (by decide) (by decide))

theorem c2358 : goal 29 528481647 7 10 8 4 3 [262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 7] :=
  @splitRule 29 528481647 7 9 8 4 3 [262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 7] 4129 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1702 (by decide) (by decide) (by decide)) c2357

theorem c2359 : goal 29 528481663 8 11 8 4 3 [48, 262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @pairRule 29 528481663 7 10 8 4 3 [48, 262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 4 5 (by decide) rfl c2358

theorem c2360 : goal 29 528481663 8 12 8 4 3 [262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 528481663 8 11 8 4 3 [262400, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 48 (by decide +kernel) (expand (k' := 8) (z' := 4) (w' := 3) c2356 (by decide) (by decide) (by decide)) c2359

theorem c2361 : goal 29 528481663 8 13 8 4 3 [4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 528481663 8 12 8 4 3 [4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 262400 (by decide +kernel) (expand (k' := 8) (z' := 4) (w' := 3) c2348 (by decide) (by decide) (by decide)) c2360

theorem c2362 : goal 29 528482175 9 13 8 4 3 [4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 528482175 8 13 8 4 3 [4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 9 rfl c2361

theorem c2363 : goal 29 536580030 7 9 4 2 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536580030 7 8 4 2 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 229376, 3584, 448, 56, 7] 32784 (by decide +kernel) p1705 (expand (k' := 4) (z' := 2) (w' := 3) p1706 (by decide) (by decide) (by decide))

theorem c2364 : goal 29 536842174 8 10 4 2 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] :=
  @pairRule 29 536842174 7 9 4 2 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] 18 19 (by decide) rfl c2363

theorem c2365 : goal 29 536858559 8 9 7 3 3 [784, 16385, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536858559 8 8 7 3 3 [784, 16385, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] 262164 (by decide +kernel) p1708 (expand (k' := 6) (z' := 2) (w' := 3) p1709 (by decide) (by decide) (by decide))

theorem c2366 : goal 29 536858559 8 10 8 4 3 [16385, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536858559 8 9 8 4 3 [16385, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] 784 (by decide +kernel) (expand (k' := 7) (z' := 4) (w' := 3) p1707 (by decide) (by decide) (by decide)) c2365

theorem c2367 : goal 29 536858559 8 11 8 4 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536858559 8 10 8 4 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] 16385 (by decide +kernel) (expand (k' := 8) (z' := 4) (w' := 3) c2364 (by decide) (by decide) (by decide)) c2366

theorem c2368 : goal 29 536866751 9 12 8 4 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pairRule 29 536866751 8 11 8 4 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl c2367

theorem c2369 : goal 29 536595391 8 10 5 3 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] :=
  @splitRule 29 536595391 8 9 5 3 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 3584, 448, 56, 7] 260 (by decide +kernel) p1710 (expand (k' := 5) (z' := 3) (w' := 3) p1711 (by decide) (by decide) (by decide))

theorem c2370 : goal 29 536599487 9 10 5 3 3 [4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536599487 8 10 5 3 3 [4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 12 rfl c2369

theorem c2371 : goal 29 536591343 9 9 0 0 3 [8256, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536591343 9 8 0 0 3 [8256, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 9437184 (by decide +kernel) p1712 p1713

theorem c2372 : goal 29 536607743 9 9 0 0 3 [16400, 8256, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536607743 9 8 0 0 3 [16400, 8256, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 1 (by decide +kernel) p1714 p1715

theorem c2373 : goal 29 536607743 9 10 0 0 3 [8256, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536607743 9 9 0 0 3 [8256, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 16400 (by decide +kernel) c2371 c2372

theorem c2374 : goal 29 536607743 9 11 5 3 3 [4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536607743 9 10 5 3 3 [4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 8256 (by decide +kernel) c2370 (expand (k' := 5) (z' := 3) (w' := 3) c2373 (by decide) (by decide) (by decide))

theorem c2375 : goal 29 536866367 7 9 7 3 3 [17, 263168, 4194308, 12582976, 12, 3145730, 786433, 229376, 3584, 56, 7] :=
  @splitRule 29 536866367 7 8 7 3 3 [17, 263168, 4194308, 12582976, 12, 3145730, 786433, 229376, 3584, 56, 7] 557568 (by decide +kernel) (expand (k' := 6) (z' := 3) (w' := 3) p1717 (by decide) (by decide) (by decide)) p1718

theorem c2376 : goal 29 536866367 7 10 7 3 3 [263168, 4194308, 12582976, 12, 3145730, 786433, 229376, 3584, 56, 7] :=
  @splitRule 29 536866367 7 9 7 3 3 [263168, 4194308, 12582976, 12, 3145730, 786433, 229376, 3584, 56, 7] 17 (by decide +kernel) (expand (k' := 7) (z' := 3) (w' := 3) p1716 (by decide) (by decide) (by decide)) c2375

theorem c2377 : goal 29 536870463 8 10 7 3 3 [263168, 4160, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] :=
  @pinRule 29 536870463 7 10 7 3 3 [263168, 4160, 4194308, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 56, 7] 12 rfl c2376

theorem c2378 : goal 29 536870591 9 10 7 3 3 [263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536870591 8 10 7 3 3 [263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 7 rfl c2377

theorem c2379 : goal 29 536607743 8 9 1 1 3 [320, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536607743 8 8 1 1 3 [320, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 229376, 28672, 3584, 448, 56, 7] 8208 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 3) p1719 (by decide) (by decide) (by decide)) p1720

theorem c2380 : goal 29 536869887 9 9 1 1 3 [320, 263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536869887 8 9 1 1 3 [320, 263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 18 rfl c2379

theorem c2381 : goal 29 536869887 8 9 0 0 3 [320, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] :=
  @splitRule 29 536869887 8 8 0 0 3 [320, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 448, 56, 7] 8208 (by decide +kernel) p1721 p1722

theorem c2382 : goal 29 536870911 9 9 0 0 3 [1024, 320, 263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @pinRule 29 536870911 8 9 0 0 3 [1024, 320, 263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 10 rfl c2381

theorem c2383 : goal 29 536870911 9 10 1 1 3 [320, 263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 9 1 1 3 [320, 263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 1024 (by decide +kernel) c2380 (expand (k' := 1) (z' := 1) (w' := 3) c2382 (by decide) (by decide) (by decide))

theorem c2384 : goal 29 536870911 9 11 7 3 3 [263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 10 7 3 3 [263168, 4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 320 (by decide +kernel) c2378 (expand (k' := 7) (z' := 3) (w' := 3) c2383 (by decide) (by decide) (by decide))

theorem c2385 : goal 29 536870911 9 12 7 3 3 [4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 11 7 3 3 [4160, 8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 263168 (by decide +kernel) (expand (k' := 7) (z' := 3) (w' := 3) c2374 (by decide) (by decide) (by decide)) c2384

theorem c2386 : goal 29 536870911 9 13 8 4 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 12 8 4 3 [8388736, 4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 4160 (by decide +kernel) c2368 (expand (k' := 8) (z' := 4) (w' := 3) c2385 (by decide) (by decide) (by decide))

theorem c2387 : goal 29 536870911 9 14 8 4 3 [4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 13 8 4 3 [4194308, 640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 8388736 (by decide +kernel) c2362 c2386

theorem c2388 : goal 29 536870911 9 15 9 5 3 [640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 14 9 5 3 [640, 12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 4194308 (by decide +kernel) c2338 (expand (k' := 9) (z' := 5) (w' := 3) c2387 (by decide) (by decide) (by decide))

theorem c2389 : goal 29 536870911 9 16 9 5 3 [12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 15 9 5 3 [12582976, 12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 640 (by decide +kernel) c2312 c2388

theorem c2390 : goal 29 536870911 9 17 10 6 3 [12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 16 10 6 3 [12, 3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 12582976 (by decide +kernel) (expand (k' := 9) (z' := 6) (w' := 3) c2275 (by decide) (by decide) (by decide)) c2389

theorem c2391 : goal 29 536870911 9 18 12 8 3 [3145730, 786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 17 12 8 3 [3145730, 786433, 229376, 28672, 3584, 448, 56, 7] 12 (by decide +kernel) c2217 (expand (k' := 12) (z' := 8) (w' := 3) c2390 (by decide) (by decide) (by decide))

theorem c2392 : goal 29 536870911 9 19 13 9 3 [786433, 229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 18 13 9 3 [786433, 229376, 28672, 3584, 448, 56, 7] 3145730 (by decide +kernel) (expand (k' := 12) (z' := 9) (w' := 3) c2129 (by decide) (by decide) (by decide)) c2391

theorem c2393 : goal 29 536870911 9 20 14 10 3 [229376, 28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 19 14 10 3 [229376, 28672, 3584, 448, 56, 7] 786433 (by decide +kernel) (expand (k' := 13) (z' := 10) (w' := 3) c1919 (by decide) (by decide) (by decide)) c2392

theorem c2394 : goal 29 536870911 9 21 15 11 3 [28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 20 15 11 3 [28672, 3584, 448, 56, 7] 229376 (by decide +kernel) (expand (k' := 14) (z' := 11) (w' := 3) c1786 (by decide) (by decide) (by decide)) c2393

theorem c2395 : goal 29 536870911 9 22 16 12 3 [3584, 448, 56, 7] :=
  @splitRule 29 536870911 9 21 16 12 3 [3584, 448, 56, 7] 28672 (by decide +kernel) (expand (k' := 15) (z' := 12) (w' := 3) c1318 (by decide) (by decide) (by decide)) c2394

theorem c2396 : goal 29 536870911 9 23 17 13 3 [448, 56, 7] :=
  @splitRule 29 536870911 9 22 17 13 3 [448, 56, 7] 3584 (by decide +kernel) (expand (k' := 16) (z' := 13) (w' := 3) c791 (by decide) (by decide) (by decide)) c2395

theorem c2397 : goal 29 536870911 9 24 18 14 3 [56, 7] :=
  @splitRule 29 536870911 9 23 18 14 3 [56, 7] 448 (by decide +kernel) (expand (k' := 17) (z' := 14) (w' := 3) c182 (by decide) (by decide) (by decide)) c2396

theorem c2398 : goal 29 536870911 9 25 19 15 3 [7] :=
  @splitRule 29 536870911 9 24 19 15 3 [7] 56 (by decide +kernel) (expand (k' := 18) (z' := 15) (w' := 3) c74 (by decide) (by decide) (by decide)) c2397

theorem c2399 : goal 29 536870911 9 26 20 16 3 [] :=
  @splitRule 29 536870911 9 25 20 16 3 [] 7 (by decide +kernel) (expand (k' := 19) (z' := 16) (w' := 3) p0 (by decide) (by decide) (by decide)) c2398

end HHW.Budget.Joint.TripleProof

namespace HHW.Budget

/-- A single width-three strategy with both charge bounds. -/
theorem triple29 : Joint 3 20 16 29 9 26 := Joint.of_goal Joint.TripleProof.c2399

theorem triple30 : Joint 3 20 16 30 10 28 :=
  Joint.pair (n := 28) (d := 9) (by decide)
    (JointTree.pair_only (by decide) (individual 0 28 10)) triple29

#print axioms triple29
#print axioms triple30

end HHW.Budget
