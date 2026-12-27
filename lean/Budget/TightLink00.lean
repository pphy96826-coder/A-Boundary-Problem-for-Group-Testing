import Budget.TightChunk71

namespace HHW.Budget.Joint.TightProof

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c0 : goal 26 67104783 5 11 2 2 4 [57344, 4098, 9, 7] :=
  @splitRule 26 67104783 5 10 2 2 4 [57344, 4098, 9, 7] 8196 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p5 (by decide) (by decide) (by decide)) p6

theorem c1 : goal 26 67104783 5 12 3 3 4 [4098, 9, 7] :=
  @splitRule 26 67104783 5 11 3 3 4 [4098, 9, 7] 57344 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p4 (by decide) (by decide) (by decide)) c0

theorem c2 : goal 26 67104783 5 13 3 3 4 [9, 7] :=
  @splitRule 26 67104783 5 12 3 3 4 [9, 7] 4098 (by decide +kernel) p3 c1

theorem c3 : goal 26 67106831 6 14 3 3 4 [6144, 9, 7] :=
  @pairRule 26 67106831 5 13 3 3 4 [6144, 9, 7] 11 12 (by decide) rfl c2

theorem c4 : goal 26 67106831 6 15 4 3 4 [9, 7] :=
  @splitRule 26 67106831 6 14 4 3 4 [9, 7] 6144 (by decide +kernel) p2 (expand (k' := 4) (z' := 3) (w' := 4) c3 (by decide) (by decide) (by decide))

theorem c5 : goal 26 67107855 7 16 4 3 4 [3072, 9, 7] :=
  @pairRule 26 67107855 6 15 4 3 4 [3072, 9, 7] 10 11 (by decide) rfl c4

theorem c6 : goal 26 67107855 7 17 4 3 4 [9, 7] :=
  @splitRule 26 67107855 7 16 4 3 4 [9, 7] 3072 (by decide +kernel) p1 c5

theorem c7 : goal 26 67106829 5 11 5 3 4 [14336, 12, 9, 7] :=
  @splitRule 26 67106829 5 10 5 3 4 [14336, 12, 9, 7] 18432 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p10 (by decide) (by decide) (by decide)) p11

theorem c8 : goal 26 67106829 5 12 6 4 4 [12, 9, 7] :=
  @splitRule 26 67106829 5 11 6 4 4 [12, 9, 7] 14336 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p9 (by decide) (by decide) (by decide)) c7

theorem c9 : goal 26 67106829 5 13 6 4 4 [9, 7] :=
  @splitRule 26 67106829 5 12 6 4 4 [9, 7] 12 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p8 (by decide) (by decide) (by decide)) c8

theorem c10 : goal 26 67107853 6 14 6 4 4 [3072, 9, 7] :=
  @pairRule 26 67107853 5 13 6 4 4 [3072, 9, 7] 10 11 (by decide) rfl c9

theorem c11 : goal 26 67107853 6 15 6 4 4 [9, 7] :=
  @splitRule 26 67107853 6 14 6 4 4 [9, 7] 3072 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p7 (by decide) (by decide) (by decide)) c10

theorem c12 : goal 26 67108367 6 15 5 5 4 [514, 9, 7] :=
  @splitRule 26 67108367 6 14 5 5 4 [514, 9, 7] 8 (by decide +kernel) p12 (expand (k' := 5) (z' := 5) (w' := 4) p13 (by decide) (by decide) (by decide))

theorem c13 : goal 26 67108367 6 16 6 5 4 [9, 7] :=
  @splitRule 26 67108367 6 15 6 5 4 [9, 7] 514 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c11 (by decide) (by decide) (by decide)) (expand (k' := 6) (z' := 5) (w' := 4) c12 (by decide) (by decide) (by decide))

theorem c14 : goal 26 67108623 7 17 6 5 4 [768, 9, 7] :=
  @pairRule 26 67108623 6 16 6 5 4 [768, 9, 7] 8 9 (by decide) rfl c13

theorem c15 : goal 26 67108623 7 18 6 5 4 [9, 7] :=
  @splitRule 26 67108623 7 17 6 5 4 [9, 7] 768 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c6 (by decide) (by decide) (by decide)) c14

theorem c16 : goal 26 67108751 8 19 6 5 4 [384, 9, 7] :=
  @pairRule 26 67108751 7 18 6 5 4 [384, 9, 7] 7 8 (by decide) rfl c15

theorem c17 : goal 26 67108751 8 20 6 5 4 [9, 7] :=
  @splitRule 26 67108751 8 19 6 5 4 [9, 7] 384 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p0 (by decide) (by decide) (by decide)) c16

theorem c18 : goal 26 66846839 5 11 3 2 4 [112, 7] :=
  @splitRule 26 66846839 5 10 3 2 4 [112, 7] 262145 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p17 (by decide) (by decide) (by decide)) p18

theorem c19 : goal 26 66977911 6 12 3 2 4 [393216, 112, 7] :=
  @pairRule 26 66977911 5 11 3 2 4 [393216, 112, 7] 17 18 (by decide) rfl c18

theorem c20 : goal 26 66977911 6 13 3 2 4 [112, 7] :=
  @splitRule 26 66977911 6 12 3 2 4 [112, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p16 (by decide) (by decide) (by decide)) c19

theorem c21 : goal 26 67043447 5 12 3 2 4 [112, 7] :=
  @splitRule 26 67043447 5 11 3 2 4 [112, 7] 196608 (by decide +kernel) c18 (expand (k' := 3) (z' := 2) (w' := 4) p19 (by decide) (by decide) (by decide))

theorem c22 : goal 26 67076215 6 13 3 2 4 [98304, 112, 7] :=
  @pairRule 26 67076215 5 12 3 2 4 [98304, 112, 7] 15 16 (by decide) rfl c21

theorem c23 : goal 26 67076215 6 14 3 2 4 [112, 7] :=
  @splitRule 26 67076215 6 13 3 2 4 [112, 7] 98304 (by decide +kernel) c20 c22

theorem c24 : goal 26 67092599 7 15 3 2 4 [49152, 112, 7] :=
  @pairRule 26 67092599 6 14 3 2 4 [49152, 112, 7] 14 15 (by decide) rfl c23

theorem c25 : goal 26 67092599 7 16 3 2 4 [112, 7] :=
  @splitRule 26 67092599 7 15 3 2 4 [112, 7] 49152 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p15 (by decide) (by decide) (by decide)) c24

theorem c26 : goal 26 67092607 8 16 3 2 4 [8, 112, 9, 7] :=
  @pinRule 26 67092607 7 16 3 2 4 [8, 112, 9, 7] 3 rfl c25

theorem c27 : goal 26 67092607 8 17 3 2 4 [112, 9, 7] :=
  @splitRule 26 67092607 8 16 3 2 4 [112, 9, 7] 8 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p14 (by decide) (by decide) (by decide)) c26

theorem c28 : goal 26 66977919 7 13 3 2 4 [8, 112, 9, 7] :=
  @pinRule 26 66977919 6 13 3 2 4 [8, 112, 9, 7] 3 rfl c20

theorem c29 : goal 26 66977919 7 14 3 2 4 [112, 9, 7] :=
  @splitRule 26 66977919 7 13 3 2 4 [112, 9, 7] 8 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p20 (by decide) (by decide) (by decide)) c28

theorem c30 : goal 26 67043455 6 11 3 3 4 [131136, 65538, 112, 9, 7] :=
  @splitRule 26 67043455 6 10 3 3 4 [131136, 65538, 112, 9, 7] 20 (by decide +kernel) p23 (expand (k' := 3) (z' := 3) (w' := 4) p24 (by decide) (by decide) (by decide))

theorem c31 : goal 26 67043455 6 12 3 3 4 [65538, 112, 9, 7] :=
  @splitRule 26 67043455 6 11 3 3 4 [65538, 112, 9, 7] 131136 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p22 (by decide) (by decide) (by decide)) c30

theorem c32 : goal 26 67043455 6 13 3 3 4 [112, 9, 7] :=
  @splitRule 26 67043455 6 12 3 3 4 [112, 9, 7] 65538 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p21 (by decide) (by decide) (by decide)) c31

theorem c33 : goal 26 67076223 7 14 3 3 4 [98304, 112, 9, 7] :=
  @pairRule 26 67076223 6 13 3 3 4 [98304, 112, 9, 7] 15 16 (by decide) rfl c32

theorem c34 : goal 26 67076223 7 15 3 3 4 [112, 9, 7] :=
  @splitRule 26 67076223 7 14 3 3 4 [112, 9, 7] 98304 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c29 (by decide) (by decide) (by decide)) c33

theorem c35 : goal 26 67043453 5 11 5 4 4 [112, 9, 7] :=
  @splitRule 26 67043453 5 10 5 4 4 [112, 9, 7] 12 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p25 (by decide) (by decide) (by decide)) p26

theorem c36 : goal 26 67076221 6 12 5 4 4 [98304, 112, 9, 7] :=
  @pairRule 26 67076221 5 11 5 4 4 [98304, 112, 9, 7] 15 16 (by decide) rfl c35

theorem c37 : goal 26 67076221 6 13 5 4 4 [112, 9, 7] :=
  @splitRule 26 67076221 6 12 5 4 4 [112, 9, 7] 98304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p21 (by decide) (by decide) (by decide)) c36

theorem c38 : goal 26 67092607 6 13 4 3 4 [16386, 112, 9, 7] :=
  @splitRule 26 67092607 6 12 4 3 4 [16386, 112, 9, 7] 8 (by decide +kernel) p27 p28

theorem c39 : goal 26 67092607 6 14 5 4 4 [112, 9, 7] :=
  @splitRule 26 67092607 6 13 5 4 4 [112, 9, 7] 16386 (by decide +kernel) c37 (expand (k' := 5) (z' := 4) (w' := 4) c38 (by decide) (by decide) (by decide))

theorem c40 : goal 26 67100799 7 15 5 4 4 [24576, 112, 9, 7] :=
  @pairRule 26 67100799 6 14 5 4 4 [24576, 112, 9, 7] 13 14 (by decide) rfl c39

theorem c41 : goal 26 67100799 7 16 5 4 4 [112, 9, 7] :=
  @splitRule 26 67100799 7 15 5 4 4 [112, 9, 7] 24576 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c34 (by decide) (by decide) (by decide)) c40

theorem c42 : goal 26 67104895 8 17 5 4 4 [12288, 112, 9, 7] :=
  @pairRule 26 67104895 7 16 5 4 4 [12288, 112, 9, 7] 12 13 (by decide) rfl c41

theorem c43 : goal 26 67104895 8 18 5 4 4 [112, 9, 7] :=
  @splitRule 26 67104895 8 17 5 4 4 [112, 9, 7] 12288 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c27 (by decide) (by decide) (by decide)) c42

theorem c44 : goal 26 67092605 7 14 5 4 4 [49152, 112, 9, 7] :=
  @pairRule 26 67092605 6 13 5 4 4 [49152, 112, 9, 7] 14 15 (by decide) rfl c37

theorem c45 : goal 26 67092605 7 15 5 4 4 [112, 9, 7] :=
  @splitRule 26 67092605 7 14 5 4 4 [112, 9, 7] 49152 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p29 (by decide) (by decide) (by decide)) c44

theorem c46 : goal 26 67100797 6 13 4 3 4 [8196, 112, 9, 7] :=
  @splitRule 26 67100797 6 12 4 3 4 [8196, 112, 9, 7] 16448 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p31 (by decide) (by decide) (by decide)) p32

theorem c47 : goal 26 67100797 6 14 4 3 4 [112, 9, 7] :=
  @splitRule 26 67100797 6 13 4 3 4 [112, 9, 7] 8196 (by decide +kernel) p30 c46

theorem c48 : goal 26 67104893 7 15 4 3 4 [12288, 112, 9, 7] :=
  @pairRule 26 67104893 6 14 4 3 4 [12288, 112, 9, 7] 12 13 (by decide) rfl c47

theorem c49 : goal 26 67104893 7 16 5 4 4 [112, 9, 7] :=
  @splitRule 26 67104893 7 15 5 4 4 [112, 9, 7] 12288 (by decide +kernel) c45 (expand (k' := 5) (z' := 4) (w' := 4) c48 (by decide) (by decide) (by decide))

theorem c50 : goal 26 67104868 5 10 4 3 4 [36864, 28672, 68, 112] :=
  @splitRule 26 67104868 5 9 4 3 4 [36864, 28672, 68, 112] 8196 (by decide +kernel) p36 (expand (k' := 4) (z' := 3) (w' := 4) p37 (by decide) (by decide) (by decide))

theorem c51 : goal 26 67104868 5 11 4 3 4 [28672, 68, 112] :=
  @splitRule 26 67104868 5 10 4 3 4 [28672, 68, 112] 36864 (by decide +kernel) p35 c50

theorem c52 : goal 26 67104868 5 12 5 4 4 [68, 112] :=
  @splitRule 26 67104868 5 11 5 4 4 [68, 112] 28672 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p34 (by decide) (by decide) (by decide)) c51

theorem c53 : goal 26 67106932 5 11 4 3 4 [12320, 2064, 68, 112] :=
  @splitRule 26 67106932 5 10 4 3 4 [12320, 2064, 68, 112] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p39 (by decide) (by decide) (by decide)) p40

theorem c54 : goal 26 67106932 5 12 5 4 4 [2064, 68, 112] :=
  @splitRule 26 67106932 5 11 5 4 4 [2064, 68, 112] 12320 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p38 (by decide) (by decide) (by decide)) c53

theorem c55 : goal 26 67106932 5 13 5 4 4 [68, 112] :=
  @splitRule 26 67106932 5 12 5 4 4 [68, 112] 2064 (by decide +kernel) c52 c54

theorem c56 : goal 26 67106932 5 14 5 4 4 [112] :=
  @splitRule 26 67106932 5 13 5 4 4 [112] 68 (by decide +kernel) p33 c55

theorem c57 : goal 26 67106934 6 15 5 4 4 [2050, 112] :=
  @pairRule 26 67106934 5 14 5 4 4 [2050, 112] 1 11 (by decide) rfl c56

theorem c58 : goal 26 67106935 7 15 5 4 4 [2050, 112, 9, 7] :=
  @pinRule 26 67106935 6 15 5 4 4 [2050, 112, 9, 7] 0 rfl c57

theorem c59 : goal 26 67102838 6 13 4 3 4 [8196, 2050, 112, 7] :=
  @splitRule 26 67102838 6 12 4 3 4 [8196, 2050, 112, 7] 16448 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p42 (by decide) (by decide) (by decide)) p43

theorem c60 : goal 26 67102838 6 14 4 3 4 [2050, 112, 7] :=
  @splitRule 26 67102838 6 13 4 3 4 [2050, 112, 7] 8196 (by decide +kernel) p41 c59

theorem c61 : goal 26 67098663 5 11 2 2 4 [49184, 4097, 2050, 7] :=
  @splitRule 26 67098663 5 10 2 2 4 [49184, 4097, 2050, 7] 36 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p45 (by decide) (by decide) (by decide)) p46

theorem c62 : goal 26 67098663 5 12 3 3 4 [4097, 2050, 7] :=
  @splitRule 26 67098663 5 11 3 3 4 [4097, 2050, 7] 49184 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p44 (by decide) (by decide) (by decide)) c61

theorem c63 : goal 26 67098679 6 13 3 3 4 [4097, 2050, 112, 7] :=
  @pairRule 26 67098679 5 12 3 3 4 [4097, 2050, 112, 7] 4 5 (by decide) rfl c62

theorem c64 : goal 26 67098675 5 12 4 3 4 [4097, 2050, 7] :=
  @splitRule 26 67098675 5 11 4 3 4 [4097, 2050, 7] 16432 (by decide +kernel) p47 (expand (k' := 3) (z' := 2) (w' := 4) p48 (by decide) (by decide) (by decide))

theorem c65 : goal 26 67098739 6 12 4 3 4 [8256, 4097, 2050, 112, 7] :=
  @pinRule 26 67098739 5 12 4 3 4 [8256, 4097, 2050, 112, 7] 6 rfl c64

theorem c66 : goal 26 67106935 6 11 3 3 4 [16388, 8196, 8256, 4097, 2050, 112, 7] :=
  @splitRule 26 67106935 6 10 3 3 4 [16388, 8196, 8256, 4097, 2050, 112, 7] 2048 (by decide +kernel) p50 p51

theorem c67 : goal 26 67106935 6 12 3 3 4 [8196, 8256, 4097, 2050, 112, 7] :=
  @splitRule 26 67106935 6 11 3 3 4 [8196, 8256, 4097, 2050, 112, 7] 16388 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p49 (by decide) (by decide) (by decide)) c66

theorem c68 : goal 26 67106935 6 13 4 3 4 [8256, 4097, 2050, 112, 7] :=
  @splitRule 26 67106935 6 12 4 3 4 [8256, 4097, 2050, 112, 7] 8196 (by decide +kernel) c65 (expand (k' := 4) (z' := 3) (w' := 4) c67 (by decide) (by decide) (by decide))

theorem c69 : goal 26 67106935 6 14 4 3 4 [4097, 2050, 112, 7] :=
  @splitRule 26 67106935 6 13 4 3 4 [4097, 2050, 112, 7] 8256 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c63 (by decide) (by decide) (by decide)) c68

theorem c70 : goal 26 67106935 6 15 4 3 4 [2050, 112, 7] :=
  @splitRule 26 67106935 6 14 4 3 4 [2050, 112, 7] 4097 (by decide +kernel) c60 c69

theorem c71 : goal 26 67106943 7 15 4 3 4 [8, 2050, 112, 9, 7] :=
  @pinRule 26 67106943 6 15 4 3 4 [8, 2050, 112, 9, 7] 3 rfl c70

theorem c72 : goal 26 67106943 7 16 5 4 4 [2050, 112, 9, 7] :=
  @splitRule 26 67106943 7 15 5 4 4 [2050, 112, 9, 7] 8 (by decide +kernel) c58 (expand (k' := 5) (z' := 4) (w' := 4) c71 (by decide) (by decide) (by decide))

theorem c73 : goal 26 67106943 7 17 5 4 4 [112, 9, 7] :=
  @splitRule 26 67106943 7 16 5 4 4 [112, 9, 7] 2050 (by decide +kernel) c49 c72

theorem c74 : goal 26 67107967 8 18 5 4 4 [3072, 112, 9, 7] :=
  @pairRule 26 67107967 7 17 5 4 4 [3072, 112, 9, 7] 10 11 (by decide) rfl c73

theorem c75 : goal 26 67107967 8 19 5 4 4 [112, 9, 7] :=
  @splitRule 26 67107967 8 18 5 4 4 [112, 9, 7] 3072 (by decide +kernel) c43 c74

theorem c76 : goal 26 66847623 5 11 3 2 4 [896, 7] :=
  @splitRule 26 66847623 5 10 3 2 4 [896, 7] 262145 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p54 (by decide) (by decide) (by decide)) p55

theorem c77 : goal 26 66978695 6 12 3 2 4 [393216, 896, 7] :=
  @pairRule 26 66978695 5 11 3 2 4 [393216, 896, 7] 17 18 (by decide) rfl c76

theorem c78 : goal 26 66978695 6 13 3 2 4 [896, 7] :=
  @splitRule 26 66978695 6 12 3 2 4 [896, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p53 (by decide) (by decide) (by decide)) c77

theorem c79 : goal 26 66978703 7 13 3 2 4 [8, 896, 9, 7] :=
  @pinRule 26 66978703 6 13 3 2 4 [8, 896, 9, 7] 3 rfl c78

theorem c80 : goal 26 66978703 7 14 3 2 4 [896, 9, 7] :=
  @splitRule 26 66978703 7 13 3 2 4 [896, 9, 7] 8 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p52 (by decide) (by decide) (by decide)) c79

theorem c81 : goal 26 67044239 6 11 3 3 4 [131584, 65538, 896, 9, 7] :=
  @splitRule 26 67044239 6 10 3 3 4 [131584, 65538, 896, 9, 7] 132 (by decide +kernel) p58 (expand (k' := 3) (z' := 3) (w' := 4) p59 (by decide) (by decide) (by decide))

theorem c82 : goal 26 67044239 6 12 3 3 4 [65538, 896, 9, 7] :=
  @splitRule 26 67044239 6 11 3 3 4 [65538, 896, 9, 7] 131584 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p57 (by decide) (by decide) (by decide)) c81

theorem c83 : goal 26 67044239 6 13 3 3 4 [896, 9, 7] :=
  @splitRule 26 67044239 6 12 3 3 4 [896, 9, 7] 65538 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p56 (by decide) (by decide) (by decide)) c82

theorem c84 : goal 26 67077007 7 14 3 3 4 [98304, 896, 9, 7] :=
  @pairRule 26 67077007 6 13 3 3 4 [98304, 896, 9, 7] 15 16 (by decide) rfl c83

theorem c85 : goal 26 67077007 7 15 3 3 4 [896, 9, 7] :=
  @splitRule 26 67077007 7 14 3 3 4 [896, 9, 7] 98304 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c80 (by decide) (by decide) (by decide)) c84

theorem c86 : goal 26 67044237 5 11 5 4 4 [896, 9, 7] :=
  @splitRule 26 67044237 5 10 5 4 4 [896, 9, 7] 12 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p60 (by decide) (by decide) (by decide)) p61

theorem c87 : goal 26 67077005 6 12 5 4 4 [98304, 896, 9, 7] :=
  @pairRule 26 67077005 5 11 5 4 4 [98304, 896, 9, 7] 15 16 (by decide) rfl c86

theorem c88 : goal 26 67077005 6 13 5 4 4 [896, 9, 7] :=
  @splitRule 26 67077005 6 12 5 4 4 [896, 9, 7] 98304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p56 (by decide) (by decide) (by decide)) c87

theorem c89 : goal 26 67093391 6 13 4 3 4 [16386, 896, 9, 7] :=
  @splitRule 26 67093391 6 12 4 3 4 [16386, 896, 9, 7] 8 (by decide +kernel) p62 p63

theorem c90 : goal 26 67093391 6 14 5 4 4 [896, 9, 7] :=
  @splitRule 26 67093391 6 13 5 4 4 [896, 9, 7] 16386 (by decide +kernel) c88 (expand (k' := 5) (z' := 4) (w' := 4) c89 (by decide) (by decide) (by decide))

theorem c91 : goal 26 67093423 7 15 5 4 4 [16416, 896, 9, 7] :=
  @pairRule 26 67093423 6 14 5 4 4 [16416, 896, 9, 7] 5 14 (by decide) rfl c90

theorem c92 : goal 26 67093423 7 16 5 4 4 [896, 9, 7] :=
  @splitRule 26 67093423 7 15 5 4 4 [896, 9, 7] 16416 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c85 (by decide) (by decide) (by decide)) c91

theorem c93 : goal 26 67093439 8 17 5 4 4 [896, 112, 9, 7] :=
  @pairRule 26 67093439 7 16 5 4 4 [896, 112, 9, 7] 4 5 (by decide) rfl c92

theorem c94 : goal 26 67052512 5 11 5 4 4 [8256, 896, 112] :=
  @splitRule 26 67052512 5 10 5 4 4 [8256, 896, 112] 8224 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p66 (by decide) (by decide) (by decide)) p67

theorem c95 : goal 26 67085280 6 12 5 4 4 [98304, 8256, 896, 112] :=
  @pairRule 26 67085280 5 11 5 4 4 [98304, 8256, 896, 112] 15 16 (by decide) rfl c94

theorem c96 : goal 26 67085280 6 13 5 4 4 [8256, 896, 112] :=
  @splitRule 26 67085280 6 12 5 4 4 [8256, 896, 112] 98304 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p65 (by decide) (by decide) (by decide)) c95

theorem c97 : goal 26 67085288 7 14 5 4 4 [32776, 8256, 896, 112] :=
  @pairRule 26 67085288 6 13 5 4 4 [32776, 8256, 896, 112] 3 15 (by decide) rfl c96

theorem c98 : goal 26 67085288 7 15 5 4 4 [8256, 896, 112] :=
  @splitRule 26 67085288 7 14 5 4 4 [8256, 896, 112] 32776 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p64 (by decide) (by decide) (by decide)) c97

theorem c99 : goal 26 67085289 8 15 5 4 4 [8256, 896, 112, 9, 7] :=
  @pinRule 26 67085289 7 15 5 4 4 [8256, 896, 112, 9, 7] 0 rfl c98

theorem c100 : goal 26 67068269 7 10 3 3 4 [139264, 65792, 288, 16388, 8256, 112, 9, 7] :=
  @splitRule 26 67068269 7 9 3 3 4 [139264, 65792, 288, 16388, 8256, 112, 9, 7] 327680 (by decide +kernel) p71 (expand (k' := 3) (z' := 3) (w' := 4) p72 (by decide) (by decide) (by decide))

theorem c101 : goal 26 67068269 7 11 3 3 4 [65792, 288, 16388, 8256, 112, 9, 7] :=
  @splitRule 26 67068269 7 10 3 3 4 [65792, 288, 16388, 8256, 112, 9, 7] 139264 (by decide +kernel) p70 c100

theorem c102 : goal 26 67068269 7 12 3 3 4 [288, 16388, 8256, 112, 9, 7] :=
  @splitRule 26 67068269 7 11 3 3 4 [288, 16388, 8256, 112, 9, 7] 65792 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p69 (by decide) (by decide) (by decide)) c101

theorem c103 : goal 26 67068269 7 13 3 3 4 [16388, 8256, 112, 9, 7] :=
  @splitRule 26 67068269 7 12 3 3 4 [16388, 8256, 112, 9, 7] 288 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p68 (by decide) (by decide) (by decide)) c102

theorem c104 : goal 26 67068397 8 14 3 3 4 [16388, 8256, 896, 112, 9, 7] :=
  @pairRule 26 67068397 7 13 3 3 4 [16388, 8256, 896, 112, 9, 7] 7 8 (by decide) rfl c103

theorem c105 : goal 26 67101453 7 10 3 3 4 [147456, 65544, 8448, 33280, 16388, 896, 9, 7] :=
  @splitRule 26 67101453 7 9 3 3 4 [147456, 65544, 8448, 33280, 16388, 896, 9, 7] 327680 (by decide +kernel) p76 (expand (k' := 3) (z' := 3) (w' := 4) p77 (by decide) (by decide) (by decide))

theorem c106 : goal 26 67101453 7 11 3 3 4 [65544, 8448, 33280, 16388, 896, 9, 7] :=
  @splitRule 26 67101453 7 10 3 3 4 [65544, 8448, 33280, 16388, 896, 9, 7] 147456 (by decide +kernel) p75 c105

theorem c107 : goal 26 67101453 7 12 3 3 4 [8448, 33280, 16388, 896, 9, 7] :=
  @splitRule 26 67101453 7 11 3 3 4 [8448, 33280, 16388, 896, 9, 7] 65544 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p74 (by decide) (by decide) (by decide)) c106

theorem c108 : goal 26 67101453 7 13 3 3 4 [33280, 16388, 896, 9, 7] :=
  @splitRule 26 67101453 7 12 3 3 4 [33280, 16388, 896, 9, 7] 8448 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p73 (by decide) (by decide) (by decide)) c107

theorem c109 : goal 26 67101517 8 13 3 3 4 [33280, 16388, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101517 7 13 3 3 4 [33280, 16388, 8256, 896, 112, 9, 7] 6 rfl c108

theorem c110 : goal 26 67027885 7 10 3 3 4 [131328, 917504, 160, 33280, 16388, 896, 9, 7] :=
  @splitRule 26 67027885 7 9 3 3 4 [131328, 917504, 160, 33280, 16388, 896, 9, 7] 262400 (by decide +kernel) p80 (expand (k' := 3) (z' := 3) (w' := 4) p81 (by decide) (by decide) (by decide))

theorem c111 : goal 26 67027885 7 11 3 3 4 [917504, 160, 33280, 16388, 896, 9, 7] :=
  @splitRule 26 67027885 7 10 3 3 4 [917504, 160, 33280, 16388, 896, 9, 7] 131328 (by decide +kernel) p79 c110

theorem c112 : goal 26 67027885 7 12 4 4 4 [160, 33280, 16388, 896, 9, 7] :=
  @splitRule 26 67027885 7 11 4 4 4 [160, 33280, 16388, 896, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p78 (by decide) (by decide) (by decide)) c111

theorem c113 : goal 26 67027949 8 12 4 4 4 [160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67027949 7 12 4 4 4 [160, 33280, 16388, 8256, 896, 112, 9, 7] 6 rfl c112

theorem c114 : goal 26 67068141 7 10 3 3 4 [131200, 73728, 160, 16388, 8256, 112, 9, 7] :=
  @splitRule 26 67068141 7 9 3 3 4 [131200, 73728, 160, 16388, 8256, 112, 9, 7] 327680 (by decide +kernel) p83 (expand (k' := 3) (z' := 3) (w' := 4) p84 (by decide) (by decide) (by decide))

theorem c115 : goal 26 67068141 7 11 3 3 4 [73728, 160, 16388, 8256, 112, 9, 7] :=
  @splitRule 26 67068141 7 10 3 3 4 [73728, 160, 16388, 8256, 112, 9, 7] 131200 (by decide +kernel) p82 c114

theorem c116 : goal 26 67068653 8 11 3 3 4 [73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67068653 7 11 3 3 4 [73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 9 rfl c115

theorem c117 : goal 26 66937325 7 10 3 3 4 [73728, 160, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 66937325 7 9 3 3 4 [73728, 160, 16388, 8256, 896, 112, 9, 7] 262400 (by decide +kernel) p85 (expand (k' := 3) (z' := 3) (w' := 4) p86 (by decide) (by decide) (by decide))

theorem c118 : goal 26 66970093 8 10 3 3 4 [33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @pinRule 26 66970093 7 10 3 3 4 [33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 15 rfl c117

theorem c119 : goal 26 67068653 7 9 4 3 4 [131584, 73728, 160, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67068653 7 8 4 3 4 [131584, 73728, 160, 16388, 8256, 896, 112, 9, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p87 (by decide) (by decide) (by decide)) p88

theorem c120 : goal 26 67101421 8 9 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101421 7 9 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 15 rfl c119

theorem c121 : goal 26 67101421 7 9 4 3 4 [131584, 73728, 160, 33280, 16388, 8256, 112, 9, 7] :=
  @splitRule 26 67101421 7 8 4 3 4 [131584, 73728, 160, 33280, 16388, 8256, 112, 9, 7] 32832 (by decide +kernel) p89 (expand (k' := 4) (z' := 3) (w' := 4) p90 (by decide) (by decide) (by decide))

theorem c122 : goal 26 67101677 8 9 4 3 4 [256, 131584, 33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101677 7 9 4 3 4 [256, 131584, 33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 8 rfl c121

theorem c123 : goal 26 67101677 8 10 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 9 4 3 4 [131584, 33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 256 (by decide +kernel) c120 c122

theorem c124 : goal 26 67101677 8 11 4 3 4 [33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 10 4 3 4 [33024, 73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c118 (by decide) (by decide) (by decide)) c123

theorem c125 : goal 26 67101677 8 12 4 3 4 [73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 11 4 3 4 [73728, 160, 33280, 16388, 8256, 896, 112, 9, 7] 33024 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c116 (by decide) (by decide) (by decide)) c124

theorem c126 : goal 26 67101677 8 13 4 4 4 [160, 33280, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 12 4 4 4 [160, 33280, 16388, 8256, 896, 112, 9, 7] 73728 (by decide +kernel) c113 (expand (k' := 4) (z' := 4) (w' := 4) c125 (by decide) (by decide) (by decide))

theorem c127 : goal 26 67101677 8 14 4 4 4 [33280, 16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 13 4 4 4 [33280, 16388, 8256, 896, 112, 9, 7] 160 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c109 (by decide) (by decide) (by decide)) c126

theorem c128 : goal 26 67101677 8 15 4 4 4 [16388, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 14 4 4 4 [16388, 8256, 896, 112, 9, 7] 33280 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c104 (by decide) (by decide) (by decide)) c127

theorem c129 : goal 26 67101677 8 16 5 4 4 [8256, 896, 112, 9, 7] :=
  @splitRule 26 67101677 8 15 5 4 4 [8256, 896, 112, 9, 7] 16388 (by decide +kernel) c99 (expand (k' := 5) (z' := 4) (w' := 4) c128 (by decide) (by decide) (by decide))

theorem c130 : goal 26 66855039 6 11 3 3 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 66855039 6 10 3 3 4 [18, 8256, 112, 9, 7] 8 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p92 (by decide) (by decide) (by decide)) p93

theorem c131 : goal 26 66986111 7 12 3 3 4 [393216, 18, 8256, 112, 9, 7] :=
  @pairRule 26 66986111 6 11 3 3 4 [393216, 18, 8256, 112, 9, 7] 17 18 (by decide) rfl c130

theorem c132 : goal 26 66986111 7 13 3 3 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 66986111 7 12 3 3 4 [18, 8256, 112, 9, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p91 (by decide) (by decide) (by decide)) c131

theorem c133 : goal 26 66920575 6 9 3 2 4 [65540, 851968, 18, 8256, 112, 9, 7] :=
  @splitRule 26 66920575 6 8 3 2 4 [65540, 851968, 18, 8256, 112, 9, 7] 8224 (by decide +kernel) p96 (expand (k' := 3) (z' := 2) (w' := 4) p97 (by decide) (by decide) (by decide))

theorem c134 : goal 26 66920575 6 10 3 2 4 [851968, 18, 8256, 112, 9, 7] :=
  @splitRule 26 66920575 6 9 3 2 4 [851968, 18, 8256, 112, 9, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p95 (by decide) (by decide) (by decide)) c133

theorem c135 : goal 26 66920575 6 11 4 3 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 66920575 6 10 4 3 4 [18, 8256, 112, 9, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p94 (by decide) (by decide) (by decide)) c134

theorem c136 : goal 26 66953343 7 12 4 3 4 [98560, 18, 8256, 112, 9, 7] :=
  @pairRule 26 66953343 6 11 4 3 4 [98560, 18, 8256, 112, 9, 7] 15 16 (by decide) rfl c135

theorem c137 : goal 26 66986111 6 9 3 2 4 [131076, 917504, 18, 8256, 112, 9, 7] :=
  @splitRule 26 66986111 6 8 3 2 4 [131076, 917504, 18, 8256, 112, 9, 7] 8224 (by decide +kernel) p99 (expand (k' := 3) (z' := 2) (w' := 4) p100 (by decide) (by decide) (by decide))

theorem c138 : goal 26 66986111 6 10 3 2 4 [917504, 18, 8256, 112, 9, 7] :=
  @splitRule 26 66986111 6 9 3 2 4 [917504, 18, 8256, 112, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p98 (by decide) (by decide) (by decide)) c137

theorem c139 : goal 26 66986111 6 11 4 3 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 66986111 6 10 4 3 4 [18, 8256, 112, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p94 (by decide) (by decide) (by decide)) c138

theorem c140 : goal 26 66986367 7 11 4 3 4 [131328, 98560, 18, 8256, 112, 9, 7] :=
  @pinRule 26 66986367 6 11 4 3 4 [131328, 98560, 18, 8256, 112, 9, 7] 8 rfl c139

theorem c141 : goal 26 67051647 5 9 4 3 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 67051647 5 8 4 3 4 [18, 8256, 112, 9, 7] 40 (by decide +kernel) p101 (expand (k' := 4) (z' := 3) (w' := 4) p102 (by decide) (by decide) (by decide))

theorem c142 : goal 26 67051903 6 10 4 3 4 [131328, 18, 8256, 112, 9, 7] :=
  @pairRule 26 67051903 5 9 4 3 4 [131328, 18, 8256, 112, 9, 7] 8 17 (by decide) rfl c141

theorem c143 : goal 26 67084671 7 11 4 3 4 [98304, 131328, 98560, 18, 8256, 112, 9, 7] :=
  @pairRule 26 67084671 6 10 4 3 4 [98304, 131328, 98560, 18, 8256, 112, 9, 7] 15 16 (by decide) rfl c142

theorem c144 : goal 26 67084671 7 12 4 3 4 [131328, 98560, 18, 8256, 112, 9, 7] :=
  @splitRule 26 67084671 7 11 4 3 4 [131328, 98560, 18, 8256, 112, 9, 7] 98304 (by decide +kernel) c140 c143

theorem c145 : goal 26 67084671 7 13 4 3 4 [98560, 18, 8256, 112, 9, 7] :=
  @splitRule 26 67084671 7 12 4 3 4 [98560, 18, 8256, 112, 9, 7] 131328 (by decide +kernel) c136 c144

theorem c146 : goal 26 67084671 7 14 5 4 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 67084671 7 13 5 4 4 [18, 8256, 112, 9, 7] 98560 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c132 (by decide) (by decide) (by decide)) c145

theorem c147 : goal 26 67084799 8 15 5 4 4 [18, 8256, 896, 112, 9, 7] :=
  @pairRule 26 67084799 7 14 5 4 4 [18, 8256, 896, 112, 9, 7] 7 8 (by decide) rfl c146

theorem c148 : goal 26 66920831 7 12 4 3 4 [65920, 18, 8256, 112, 9, 7] :=
  @pairRule 26 66920831 6 11 4 3 4 [65920, 18, 8256, 112, 9, 7] 8 16 (by decide) rfl c135

theorem c149 : goal 26 66986239 7 11 4 3 4 [131200, 65920, 18, 8256, 112, 9, 7] :=
  @pinRule 26 66986239 6 11 4 3 4 [131200, 65920, 18, 8256, 112, 9, 7] 7 rfl c139

theorem c150 : goal 26 67051775 6 10 4 3 4 [131200, 18, 8256, 112, 9, 7] :=
  @pairRule 26 67051775 5 9 4 3 4 [131200, 18, 8256, 112, 9, 7] 7 17 (by decide) rfl c141

theorem c151 : goal 26 67052031 7 11 4 3 4 [65792, 131200, 65920, 18, 8256, 112, 9, 7] :=
  @pairRule 26 67052031 6 10 4 3 4 [65792, 131200, 65920, 18, 8256, 112, 9, 7] 8 16 (by decide) rfl c150

theorem c152 : goal 26 67052031 7 12 4 3 4 [131200, 65920, 18, 8256, 112, 9, 7] :=
  @splitRule 26 67052031 7 11 4 3 4 [131200, 65920, 18, 8256, 112, 9, 7] 65792 (by decide +kernel) c149 c151

theorem c153 : goal 26 67052031 7 13 4 3 4 [65920, 18, 8256, 112, 9, 7] :=
  @splitRule 26 67052031 7 12 4 3 4 [65920, 18, 8256, 112, 9, 7] 131200 (by decide +kernel) c148 c152

theorem c154 : goal 26 67052031 7 14 5 4 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 67052031 7 13 5 4 4 [18, 8256, 112, 9, 7] 65920 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c132 (by decide) (by decide) (by decide)) c153

theorem c155 : goal 26 67052543 8 14 5 4 4 [16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67052543 7 14 5 4 4 [16896, 18, 8256, 896, 112, 9, 7] 9 rfl c154

theorem c156 : goal 26 67036018 7 10 3 3 4 [131104, 917504, 49152, 16896, 18, 8256, 896, 112] :=
  @splitRule 26 67036018 7 9 3 3 4 [131104, 917504, 49152, 16896, 18, 8256, 896, 112] 262176 (by decide +kernel) p105 (expand (k' := 3) (z' := 3) (w' := 4) p106 (by decide) (by decide) (by decide))

theorem c157 : goal 26 67036018 7 11 3 3 4 [917504, 49152, 16896, 18, 8256, 896, 112] :=
  @splitRule 26 67036018 7 10 3 3 4 [917504, 49152, 16896, 18, 8256, 896, 112] 131104 (by decide +kernel) p104 c156

theorem c158 : goal 26 67036018 7 12 4 4 4 [49152, 16896, 18, 8256, 896, 112] :=
  @splitRule 26 67036018 7 11 4 4 4 [49152, 16896, 18, 8256, 896, 112] 917504 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p103 (by decide) (by decide) (by decide)) c157

theorem c159 : goal 26 67036019 8 12 4 4 4 [49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67036019 7 12 4 4 4 [49152, 16896, 18, 8256, 896, 112, 9, 7] 0 rfl c158

theorem c160 : goal 26 67093275 7 10 3 3 4 [131088, 65544, 49152, 16896, 18, 896, 9, 7] :=
  @splitRule 26 67093275 7 9 3 3 4 [131088, 65544, 49152, 16896, 18, 896, 9, 7] 327680 (by decide +kernel) p108 (expand (k' := 3) (z' := 3) (w' := 4) p109 (by decide) (by decide) (by decide))

theorem c161 : goal 26 67093275 7 11 3 3 4 [65544, 49152, 16896, 18, 896, 9, 7] :=
  @splitRule 26 67093275 7 10 3 3 4 [65544, 49152, 16896, 18, 896, 9, 7] 131088 (by decide +kernel) p107 c160

theorem c162 : goal 26 67093339 8 11 3 3 4 [65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67093339 7 11 3 3 4 [65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 6 rfl c161

theorem c163 : goal 26 66962235 7 10 3 3 4 [65544, 49152, 16896, 18, 896, 112, 9, 7] :=
  @splitRule 26 66962235 7 9 3 3 4 [65544, 49152, 16896, 18, 896, 112, 9, 7] 262176 (by decide +kernel) p110 (expand (k' := 3) (z' := 3) (w' := 4) p111 (by decide) (by decide) (by decide))

theorem c164 : goal 26 66970427 8 10 3 3 4 [8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 66970427 7 10 3 3 4 [8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 13 rfl c163

theorem c165 : goal 26 67093339 7 9 4 3 4 [131136, 65544, 49152, 16896, 18, 896, 112, 9, 7] :=
  @splitRule 26 67093339 7 8 4 3 4 [131136, 65544, 49152, 16896, 18, 896, 112, 9, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p112 (by decide) (by decide) (by decide)) p113

theorem c166 : goal 26 67101531 8 9 4 3 4 [131136, 8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101531 7 9 4 3 4 [131136, 8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 13 rfl c165

theorem c167 : goal 26 67101531 7 9 4 3 4 [131136, 65544, 49152, 16896, 18, 8256, 896, 9, 7] :=
  @splitRule 26 67101531 7 8 4 3 4 [131136, 65544, 49152, 16896, 18, 8256, 896, 9, 7] 8193 (by decide +kernel) p114 (expand (k' := 4) (z' := 3) (w' := 4) p115 (by decide) (by decide) (by decide))

theorem c168 : goal 26 67101563 8 9 4 3 4 [32, 131136, 8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101563 7 9 4 3 4 [32, 131136, 8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 5 rfl c167

theorem c169 : goal 26 67101563 8 10 4 3 4 [131136, 8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101563 8 9 4 3 4 [131136, 8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 32 (by decide +kernel) c166 c168

theorem c170 : goal 26 67101563 8 11 4 3 4 [8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101563 8 10 4 3 4 [8224, 65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 131136 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c164 (by decide) (by decide) (by decide)) c169

theorem c171 : goal 26 67101563 8 12 4 3 4 [65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101563 8 11 4 3 4 [65544, 49152, 16896, 18, 8256, 896, 112, 9, 7] 8224 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c162 (by decide) (by decide) (by decide)) c170

theorem c172 : goal 26 67101563 8 13 4 4 4 [49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101563 8 12 4 4 4 [49152, 16896, 18, 8256, 896, 112, 9, 7] 65544 (by decide +kernel) c159 (expand (k' := 4) (z' := 4) (w' := 4) c171 (by decide) (by decide) (by decide))

theorem c173 : goal 26 67051615 6 10 2 2 4 [73728, 18, 8256, 112, 9, 7] :=
  @splitRule 26 67051615 6 9 2 2 4 [73728, 18, 8256, 112, 9, 7] 196608 (by decide +kernel) p117 p118

theorem c174 : goal 26 67051615 6 11 2 2 4 [18, 8256, 112, 9, 7] :=
  @splitRule 26 67051615 6 10 2 2 4 [18, 8256, 112, 9, 7] 73728 (by decide +kernel) p116 c173

theorem c175 : goal 26 67051743 7 11 2 2 4 [132, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67051743 6 11 2 2 4 [132, 18, 8256, 896, 112, 9, 7] 7 rfl c174

theorem c176 : goal 26 67052287 7 11 4 3 4 [544, 132, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67052287 7 10 4 3 4 [544, 132, 18, 8256, 896, 112, 9, 7] 4 (by decide +kernel) p119 (expand (k' := 4) (z' := 3) (w' := 4) p120 (by decide) (by decide) (by decide))

theorem c177 : goal 26 67052287 7 12 4 3 4 [132, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67052287 7 11 4 3 4 [132, 18, 8256, 896, 112, 9, 7] 544 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c175 (by decide) (by decide) (by decide)) c176

theorem c178 : goal 26 67068671 8 12 4 3 4 [132, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67068671 7 12 4 3 4 [132, 49152, 16896, 18, 8256, 896, 112, 9, 7] 14 rfl c177

theorem c179 : goal 26 67084717 5 9 4 3 4 [33024, 132, 896, 9, 7] :=
  @splitRule 26 67084717 5 8 4 3 4 [33024, 132, 896, 9, 7] 204832 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p121 (by decide) (by decide) (by decide)) p122

theorem c180 : goal 26 67101101 6 9 4 3 4 [33024, 132, 49152, 16896, 896, 9, 7] :=
  @pinRule 26 67101101 5 9 4 3 4 [33024, 132, 49152, 16896, 896, 9, 7] 14 rfl c179

theorem c181 : goal 26 67101613 6 10 4 3 4 [33024, 132, 49152, 16896, 896, 9, 7] :=
  @splitRule 26 67101613 6 9 4 3 4 [33024, 132, 49152, 16896, 896, 9, 7] 512 (by decide +kernel) c180 p123

theorem c182 : goal 26 67101677 7 11 4 3 4 [33024, 132, 49152, 16896, 8256, 896, 9, 7] :=
  @pairRule 26 67101677 6 10 4 3 4 [33024, 132, 49152, 16896, 8256, 896, 9, 7] 6 13 (by decide) rfl c181

theorem c183 : goal 26 67101693 8 11 4 3 4 [33024, 132, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101693 7 11 4 3 4 [33024, 132, 49152, 16896, 18, 8256, 896, 112, 9, 7] 4 rfl c182

theorem c184 : goal 26 67101692 6 9 5 3 4 [12, 33024, 132, 49152, 16896, 8256, 896, 112] :=
  @splitRule 26 67101692 6 8 5 3 4 [12, 33024, 132, 49152, 16896, 8256, 896, 112] 512 (by decide +kernel) p125 p126

theorem c185 : goal 26 67101692 6 10 5 3 4 [33024, 132, 49152, 16896, 8256, 896, 112] :=
  @splitRule 26 67101692 6 9 5 3 4 [33024, 132, 49152, 16896, 8256, 896, 112] 12 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p124 (by decide) (by decide) (by decide)) c184

theorem c186 : goal 26 67101693 7 11 5 3 4 [33024, 132, 49152, 16896, 8256, 896, 112, 9] :=
  @pairRule 26 67101693 6 10 5 3 4 [33024, 132, 49152, 16896, 8256, 896, 112, 9] 0 3 (by decide) rfl c185

theorem c187 : goal 26 67101695 8 11 5 3 4 [2, 33024, 132, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @pinRule 26 67101695 7 11 5 3 4 [2, 33024, 132, 49152, 16896, 18, 8256, 896, 112, 9, 7] 1 rfl c186

theorem c188 : goal 26 67101695 8 12 5 3 4 [33024, 132, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101695 8 11 5 3 4 [33024, 132, 49152, 16896, 18, 8256, 896, 112, 9, 7] 2 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c183 (by decide) (by decide) (by decide)) c187

theorem c189 : goal 26 67101695 8 13 5 3 4 [132, 49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101695 8 12 5 3 4 [132, 49152, 16896, 18, 8256, 896, 112, 9, 7] 33024 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c178 (by decide) (by decide) (by decide)) c188

theorem c190 : goal 26 67101695 8 14 5 4 4 [49152, 16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101695 8 13 5 4 4 [49152, 16896, 18, 8256, 896, 112, 9, 7] 132 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c172 (by decide) (by decide) (by decide)) (expand (k' := 5) (z' := 4) (w' := 4) c189 (by decide) (by decide) (by decide))

theorem c191 : goal 26 67101695 8 15 5 4 4 [16896, 18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101695 8 14 5 4 4 [16896, 18, 8256, 896, 112, 9, 7] 49152 (by decide +kernel) c155 c190

theorem c192 : goal 26 67101695 8 16 5 4 4 [18, 8256, 896, 112, 9, 7] :=
  @splitRule 26 67101695 8 15 5 4 4 [18, 8256, 896, 112, 9, 7] 16896 (by decide +kernel) c147 c191

theorem c193 : goal 26 67101695 8 17 5 4 4 [8256, 896, 112, 9, 7] :=
  @splitRule 26 67101695 8 16 5 4 4 [8256, 896, 112, 9, 7] 18 (by decide +kernel) c129 c192

theorem c194 : goal 26 67101695 8 18 5 4 4 [896, 112, 9, 7] :=
  @splitRule 26 67101695 8 17 5 4 4 [896, 112, 9, 7] 8256 (by decide +kernel) c93 c193

theorem c195 : goal 26 66985231 6 10 3 2 4 [1028, 135168, 258, 7168, 9, 7] :=
  @splitRule 26 66985231 6 9 3 2 4 [1028, 135168, 258, 7168, 9, 7] 256 (by decide +kernel) p130 (expand (k' := 3) (z' := 2) (w' := 4) p131 (by decide) (by decide) (by decide))

theorem c196 : goal 26 66985231 6 11 3 3 4 [135168, 258, 7168, 9, 7] :=
  @splitRule 26 66985231 6 10 3 3 4 [135168, 258, 7168, 9, 7] 1028 (by decide +kernel) p129 (expand (k' := 3) (z' := 3) (w' := 4) c195 (by decide) (by decide) (by decide))

theorem c197 : goal 26 66985231 6 12 3 3 4 [258, 7168, 9, 7] :=
  @splitRule 26 66985231 6 11 3 3 4 [258, 7168, 9, 7] 135168 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p128 (by decide) (by decide) (by decide)) c196

theorem c198 : goal 26 66985231 6 13 3 3 4 [7168, 9, 7] :=
  @splitRule 26 66985231 6 12 3 3 4 [7168, 9, 7] 258 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p127 (by decide) (by decide) (by decide)) c197

theorem c199 : goal 26 66985359 7 14 3 3 4 [7168, 896, 9, 7] :=
  @pairRule 26 66985359 6 13 3 3 4 [7168, 896, 9, 7] 7 8 (by decide) rfl c198

theorem c200 : goal 26 66985773 7 9 2 1 4 [524296, 1056, 266240, 131076, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66985773 7 8 2 1 4 [524296, 1056, 266240, 131076, 544, 7168, 896, 9, 7] 2304 (by decide +kernel) p136 p137

theorem c201 : goal 26 66985773 7 10 2 2 4 [1056, 266240, 131076, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66985773 7 9 2 2 4 [1056, 266240, 131076, 544, 7168, 896, 9, 7] 524296 (by decide +kernel) p135 (expand (k' := 2) (z' := 2) (w' := 4) c200 (by decide) (by decide) (by decide))

theorem c202 : goal 26 66985773 7 11 3 3 4 [266240, 131076, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66985773 7 10 3 3 4 [266240, 131076, 544, 7168, 896, 9, 7] 1056 (by decide +kernel) p134 (expand (k' := 3) (z' := 3) (w' := 4) c201 (by decide) (by decide) (by decide))

theorem c203 : goal 26 66985773 7 12 3 3 4 [131076, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66985773 7 11 3 3 4 [131076, 544, 7168, 896, 9, 7] 266240 (by decide +kernel) p133 c202

theorem c204 : goal 26 66985773 7 13 3 3 4 [544, 7168, 896, 9, 7] :=
  @splitRule 26 66985773 7 12 3 3 4 [544, 7168, 896, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p132 (by decide) (by decide) (by decide)) c203

theorem c205 : goal 26 66849711 6 9 3 2 4 [2052, 788480, 130, 544, 896, 9, 7] :=
  @splitRule 26 66849711 6 8 3 2 4 [2052, 788480, 130, 544, 896, 9, 7] 288 (by decide +kernel) p140 (expand (k' := 3) (z' := 2) (w' := 4) p141 (by decide) (by decide) (by decide))

theorem c206 : goal 26 66849711 6 10 3 2 4 [788480, 130, 544, 896, 9, 7] :=
  @splitRule 26 66849711 6 9 3 2 4 [788480, 130, 544, 896, 9, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p139 (by decide) (by decide) (by decide)) c205

theorem c207 : goal 26 66849711 6 11 4 3 4 [130, 544, 896, 9, 7] :=
  @splitRule 26 66849711 6 10 4 3 4 [130, 544, 896, 9, 7] 788480 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p138 (by decide) (by decide) (by decide)) c206

theorem c208 : goal 26 66850735 7 12 4 3 4 [130, 544, 7168, 896, 9, 7] :=
  @pairRule 26 66850735 6 11 4 3 4 [130, 544, 7168, 896, 9, 7] 10 11 (by decide) rfl c207

theorem c209 : goal 26 66978735 6 9 3 2 4 [131076, 917504, 130, 544, 896, 9, 7] :=
  @splitRule 26 66978735 6 8 3 2 4 [131076, 917504, 130, 544, 896, 9, 7] 288 (by decide +kernel) p143 (expand (k' := 3) (z' := 2) (w' := 4) p144 (by decide) (by decide) (by decide))

theorem c210 : goal 26 66978735 6 10 3 2 4 [917504, 130, 544, 896, 9, 7] :=
  @splitRule 26 66978735 6 9 3 2 4 [917504, 130, 544, 896, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p142 (by decide) (by decide) (by decide)) c209

theorem c211 : goal 26 66978735 6 11 4 3 4 [130, 544, 896, 9, 7] :=
  @splitRule 26 66978735 6 10 4 3 4 [130, 544, 896, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p138 (by decide) (by decide) (by decide)) c210

theorem c212 : goal 26 66982831 7 11 4 3 4 [135168, 130, 544, 7168, 896, 9, 7] :=
  @pinRule 26 66982831 6 11 4 3 4 [135168, 130, 544, 7168, 896, 9, 7] 12 rfl c211

theorem c213 : goal 26 66980783 5 9 4 3 4 [130, 544, 896, 9, 7] :=
  @splitRule 26 66980783 5 8 4 3 4 [130, 544, 896, 9, 7] 36 (by decide +kernel) p145 (expand (k' := 4) (z' := 3) (w' := 4) p146 (by decide) (by decide) (by decide))

theorem c214 : goal 26 66984879 6 10 4 3 4 [135168, 130, 544, 896, 9, 7] :=
  @pairRule 26 66984879 5 9 4 3 4 [135168, 130, 544, 896, 9, 7] 12 17 (by decide) rfl c213

theorem c215 : goal 26 66985903 7 11 4 3 4 [3072, 135168, 130, 544, 7168, 896, 9, 7] :=
  @pairRule 26 66985903 6 10 4 3 4 [3072, 135168, 130, 544, 7168, 896, 9, 7] 10 11 (by decide) rfl c214

theorem c216 : goal 26 66985903 7 12 4 3 4 [135168, 130, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66985903 7 11 4 3 4 [135168, 130, 544, 7168, 896, 9, 7] 3072 (by decide +kernel) c212 c215

theorem c217 : goal 26 66985903 7 13 4 3 4 [130, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66985903 7 12 4 3 4 [130, 544, 7168, 896, 9, 7] 135168 (by decide +kernel) c208 c216

theorem c218 : goal 26 66985903 7 14 4 3 4 [544, 7168, 896, 9, 7] :=
  @splitRule 26 66985903 7 13 4 3 4 [544, 7168, 896, 9, 7] 130 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c204 (by decide) (by decide) (by decide)) c217

theorem c219 : goal 26 66985903 7 15 4 3 4 [7168, 896, 9, 7] :=
  @splitRule 26 66985903 7 14 4 3 4 [7168, 896, 9, 7] 544 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c199 (by decide) (by decide) (by decide)) c218

theorem c220 : goal 26 66985919 8 16 4 3 4 [7168, 896, 112, 9, 7] :=
  @pairRule 26 66985919 7 15 4 3 4 [7168, 896, 112, 9, 7] 4 5 (by decide) rfl c219

theorem c221 : goal 26 66919789 7 9 2 1 4 [524544, 1056, 266240, 260, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919789 7 8 2 1 4 [524544, 1056, 266240, 260, 65600, 7168, 112, 9, 7] 67584 (by decide +kernel) p151 p152

theorem c222 : goal 26 66919789 7 10 2 2 4 [1056, 266240, 260, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919789 7 9 2 2 4 [1056, 266240, 260, 65600, 7168, 112, 9, 7] 524544 (by decide +kernel) p150 (expand (k' := 2) (z' := 2) (w' := 4) c221 (by decide) (by decide) (by decide))

theorem c223 : goal 26 66919789 7 11 3 3 4 [266240, 260, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919789 7 10 3 3 4 [266240, 260, 65600, 7168, 112, 9, 7] 1056 (by decide +kernel) p149 (expand (k' := 3) (z' := 3) (w' := 4) c222 (by decide) (by decide) (by decide))

theorem c224 : goal 26 66919789 7 12 3 3 4 [260, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919789 7 11 3 3 4 [260, 65600, 7168, 112, 9, 7] 266240 (by decide +kernel) p148 c223

theorem c225 : goal 26 66919789 7 13 3 3 4 [65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919789 7 12 3 3 4 [65600, 7168, 112, 9, 7] 260 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p147 (by decide) (by decide) (by decide)) c224

theorem c226 : goal 26 66914431 6 9 3 2 4 [2052, 788480, 18, 65600, 112, 9, 7] :=
  @splitRule 26 66914431 6 8 3 2 4 [2052, 788480, 18, 65600, 112, 9, 7] 65568 (by decide +kernel) p155 (expand (k' := 3) (z' := 2) (w' := 4) p156 (by decide) (by decide) (by decide))

theorem c227 : goal 26 66914431 6 10 3 2 4 [788480, 18, 65600, 112, 9, 7] :=
  @splitRule 26 66914431 6 9 3 2 4 [788480, 18, 65600, 112, 9, 7] 2052 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p154 (by decide) (by decide) (by decide)) c226

theorem c228 : goal 26 66914431 6 11 4 3 4 [18, 65600, 112, 9, 7] :=
  @splitRule 26 66914431 6 10 4 3 4 [18, 65600, 112, 9, 7] 788480 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p153 (by decide) (by decide) (by decide)) c227

theorem c229 : goal 26 66915455 7 12 4 3 4 [18, 65600, 7168, 112, 9, 7] :=
  @pairRule 26 66915455 6 11 4 3 4 [18, 65600, 7168, 112, 9, 7] 10 11 (by decide) rfl c228

theorem c230 : goal 26 66918527 7 11 4 3 4 [4352, 18, 65600, 7168, 112, 9, 7] :=
  @pinRule 26 66918527 6 11 4 3 4 [4352, 18, 65600, 7168, 112, 9, 7] 12 rfl c228

theorem c231 : goal 26 66919807 7 10 4 2 4 [40, 1280, 4352, 18, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919807 7 9 4 2 4 [40, 1280, 4352, 18, 65600, 7168, 112, 9, 7] 4096 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p158 (by decide) (by decide) (by decide)) p159

theorem c232 : goal 26 66919807 7 11 4 3 4 [1280, 4352, 18, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919807 7 10 4 3 4 [1280, 4352, 18, 65600, 7168, 112, 9, 7] 40 (by decide +kernel) p157 (expand (k' := 4) (z' := 3) (w' := 4) c231 (by decide) (by decide) (by decide))

theorem c233 : goal 26 66919807 7 12 4 3 4 [4352, 18, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919807 7 11 4 3 4 [4352, 18, 65600, 7168, 112, 9, 7] 1280 (by decide +kernel) c230 c232

theorem c234 : goal 26 66919807 7 13 4 3 4 [18, 65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919807 7 12 4 3 4 [18, 65600, 7168, 112, 9, 7] 4352 (by decide +kernel) c229 c233

theorem c235 : goal 26 66919807 7 14 4 3 4 [65600, 7168, 112, 9, 7] :=
  @splitRule 26 66919807 7 13 4 3 4 [65600, 7168, 112, 9, 7] 18 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c225 (by decide) (by decide) (by decide)) c234

theorem c236 : goal 26 66919935 8 15 4 3 4 [65600, 7168, 896, 112, 9, 7] :=
  @pairRule 26 66919935 7 14 4 3 4 [65600, 7168, 896, 112, 9, 7] 7 8 (by decide) rfl c235

theorem c237 : goal 26 66782198 6 9 2 2 4 [34, 524294, 144, 131584, 65600, 896, 112] :=
  @splitRule 26 66782198 6 8 2 2 4 [34, 524294, 144, 131584, 65600, 896, 112] 36 (by decide +kernel) p163 p164

theorem c238 : goal 26 66782198 6 10 2 2 4 [524294, 144, 131584, 65600, 896, 112] :=
  @splitRule 26 66782198 6 9 2 2 4 [524294, 144, 131584, 65600, 896, 112] 34 (by decide +kernel) p162 c237

theorem c239 : goal 26 66782198 6 11 3 3 4 [144, 131584, 65600, 896, 112] :=
  @splitRule 26 66782198 6 10 3 3 4 [144, 131584, 65600, 896, 112] 524294 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p161 (by decide) (by decide) (by decide)) c238

theorem c240 : goal 26 66782198 6 12 3 3 4 [131584, 65600, 896, 112] :=
  @splitRule 26 66782198 6 11 3 3 4 [131584, 65600, 896, 112] 144 (by decide +kernel) p160 c239

theorem c241 : goal 26 66782199 7 12 3 3 4 [131584, 65600, 896, 112, 9, 7] :=
  @pinRule 26 66782199 6 12 3 3 4 [131584, 65600, 896, 112, 9, 7] 0 rfl c240

theorem c242 : goal 26 66784237 7 9 2 1 4 [524292, 160, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784237 7 8 2 1 4 [524292, 160, 2056, 131584, 65600, 896, 112, 9, 7] 65792 (by decide +kernel) p167 p168

theorem c243 : goal 26 66784237 7 10 2 2 4 [160, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784237 7 9 2 2 4 [160, 2056, 131584, 65600, 896, 112, 9, 7] 524292 (by decide +kernel) p166 (expand (k' := 2) (z' := 2) (w' := 4) c242 (by decide) (by decide) (by decide))

theorem c244 : goal 26 66784237 7 11 3 3 4 [2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784237 7 10 3 3 4 [2056, 131584, 65600, 896, 112, 9, 7] 160 (by decide +kernel) p165 (expand (k' := 3) (z' := 3) (w' := 4) c243 (by decide) (by decide) (by decide))

theorem c245 : goal 26 66782071 6 9 3 2 4 [257, 18, 131584, 65600, 896, 112, 7] :=
  @splitRule 26 66782071 6 8 3 2 4 [257, 18, 131584, 65600, 896, 112, 7] 65568 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p170 (by decide) (by decide) (by decide)) p171

theorem c246 : goal 26 66782071 6 10 3 2 4 [18, 131584, 65600, 896, 112, 7] :=
  @splitRule 26 66782071 6 9 3 2 4 [18, 131584, 65600, 896, 112, 7] 257 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p169 (by decide) (by decide) (by decide)) c245

theorem c247 : goal 26 66782079 7 10 3 2 4 [18, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @pinRule 26 66782079 6 10 3 2 4 [18, 2056, 131584, 65600, 896, 112, 9, 7] 3 rfl c246

theorem c248 : goal 26 66652639 6 9 3 2 4 [2176, 18, 2056, 65600, 112, 9, 7] :=
  @splitRule 26 66652639 6 8 3 2 4 [2176, 18, 2056, 65600, 112, 9, 7] 384 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p172 (by decide) (by decide) (by decide)) p173

theorem c249 : goal 26 66653151 7 9 3 2 4 [2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @pinRule 26 66653151 6 9 3 2 4 [2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] 9 rfl c248

theorem c250 : goal 26 66784255 7 8 3 2 4 [65540, 131104, 2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784255 7 7 3 2 4 [65540, 131104, 2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] 524289 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p175 (by decide) (by decide) (by decide)) p176

theorem c251 : goal 26 66784255 7 9 3 2 4 [131104, 2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784255 7 8 3 2 4 [131104, 2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p174 (by decide) (by decide) (by decide)) c250

theorem c252 : goal 26 66784255 7 10 3 2 4 [2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784255 7 9 3 2 4 [2176, 18, 2056, 131584, 65600, 896, 112, 9, 7] 131104 (by decide +kernel) c249 c251

theorem c253 : goal 26 66784255 7 11 3 2 4 [18, 2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784255 7 10 3 2 4 [18, 2056, 131584, 65600, 896, 112, 9, 7] 2176 (by decide +kernel) c247 c252

theorem c254 : goal 26 66784255 7 12 3 3 4 [2056, 131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784255 7 11 3 3 4 [2056, 131584, 65600, 896, 112, 9, 7] 18 (by decide +kernel) c244 (expand (k' := 3) (z' := 3) (w' := 4) c253 (by decide) (by decide) (by decide))

theorem c255 : goal 26 66784255 7 13 3 3 4 [131584, 65600, 896, 112, 9, 7] :=
  @splitRule 26 66784255 7 12 3 3 4 [131584, 65600, 896, 112, 9, 7] 2056 (by decide +kernel) c241 c254

theorem c256 : goal 26 66785279 8 14 3 3 4 [131584, 65600, 7168, 896, 112, 9, 7] :=
  @pairRule 26 66785279 7 13 3 3 4 [131584, 65600, 7168, 896, 112, 9, 7] 10 11 (by decide) rfl c255

theorem c257 : goal 26 66985904 6 9 2 2 4 [272, 524336, 1152, 266240, 131584, 7168, 896] :=
  @splitRule 26 66985904 6 8 2 2 4 [272, 524336, 1152, 266240, 131584, 7168, 896] 288 (by decide +kernel) p180 p181

theorem c258 : goal 26 66985904 6 10 2 2 4 [524336, 1152, 266240, 131584, 7168, 896] :=
  @splitRule 26 66985904 6 9 2 2 4 [524336, 1152, 266240, 131584, 7168, 896] 272 (by decide +kernel) p179 c257

theorem c259 : goal 26 66985904 6 11 3 3 4 [1152, 266240, 131584, 7168, 896] :=
  @splitRule 26 66985904 6 10 3 3 4 [1152, 266240, 131584, 7168, 896] 524336 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p178 (by decide) (by decide) (by decide)) c258

theorem c260 : goal 26 66985904 6 12 3 3 4 [266240, 131584, 7168, 896] :=
  @splitRule 26 66985904 6 11 3 3 4 [266240, 131584, 7168, 896] 1152 (by decide +kernel) p177 c259

theorem c261 : goal 26 66985968 7 12 3 3 4 [266240, 131584, 65600, 7168, 896, 112] :=
  @pinRule 26 66985968 6 12 3 3 4 [266240, 131584, 65600, 7168, 896, 112] 6 rfl c260

theorem c262 : goal 26 67051368 7 9 2 1 4 [524320, 1280, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051368 7 8 2 1 4 [524320, 1280, 65544, 266240, 131584, 65600, 7168, 896, 112] 133120 (by decide +kernel) p184 p185

theorem c263 : goal 26 67051368 7 10 2 2 4 [1280, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051368 7 9 2 2 4 [1280, 65544, 266240, 131584, 65600, 7168, 896, 112] 524320 (by decide +kernel) p183 (expand (k' := 2) (z' := 2) (w' := 4) c262 (by decide) (by decide) (by decide))

theorem c264 : goal 26 67051368 7 11 3 3 4 [65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051368 7 10 3 3 4 [65544, 266240, 131584, 65600, 7168, 896, 112] 1280 (by decide +kernel) p182 (expand (k' := 3) (z' := 3) (w' := 4) c263 (by decide) (by decide) (by decide))

theorem c265 : goal 26 66984944 6 9 3 2 4 [2112, 144, 266240, 131584, 7168, 896, 112] :=
  @splitRule 26 66984944 6 8 3 2 4 [2112, 144, 266240, 131584, 7168, 896, 112] 131328 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p187 (by decide) (by decide) (by decide)) p188

theorem c266 : goal 26 66984944 6 10 3 2 4 [144, 266240, 131584, 7168, 896, 112] :=
  @splitRule 26 66984944 6 9 3 2 4 [144, 266240, 131584, 7168, 896, 112] 2112 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p186 (by decide) (by decide) (by decide)) c265

theorem c267 : goal 26 67050480 7 10 3 2 4 [144, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @pinRule 26 67050480 6 10 3 2 4 [144, 65544, 266240, 131584, 65600, 7168, 896, 112] 16 rfl c266

theorem c268 : goal 26 66785016 6 9 3 2 4 [1032, 144, 65544, 131584, 65600, 896, 112] :=
  @splitRule 26 66785016 6 8 3 2 4 [1032, 144, 65544, 131584, 65600, 896, 112] 3072 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p189 (by decide) (by decide) (by decide)) p190

theorem c269 : goal 26 66789112 7 9 3 2 4 [1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @pinRule 26 66789112 6 9 3 2 4 [1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] 12 rfl c268

theorem c270 : goal 26 67051512 7 8 3 2 4 [131104, 262400, 1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051512 7 7 3 2 4 [131104, 262400, 1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] 524352 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p192 (by decide) (by decide) (by decide)) p193

theorem c271 : goal 26 67051512 7 9 3 2 4 [262400, 1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051512 7 8 3 2 4 [262400, 1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] 131104 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p191 (by decide) (by decide) (by decide)) c270

theorem c272 : goal 26 67051512 7 10 3 2 4 [1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051512 7 9 3 2 4 [1032, 144, 65544, 266240, 131584, 65600, 7168, 896, 112] 262400 (by decide +kernel) c269 c271

theorem c273 : goal 26 67051512 7 11 3 2 4 [144, 65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051512 7 10 3 2 4 [144, 65544, 266240, 131584, 65600, 7168, 896, 112] 1032 (by decide +kernel) c267 c272

theorem c274 : goal 26 67051512 7 12 3 3 4 [65544, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051512 7 11 3 3 4 [65544, 266240, 131584, 65600, 7168, 896, 112] 144 (by decide +kernel) c264 (expand (k' := 3) (z' := 3) (w' := 4) c273 (by decide) (by decide) (by decide))

theorem c275 : goal 26 67051512 7 13 3 3 4 [266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051512 7 12 3 3 4 [266240, 131584, 65600, 7168, 896, 112] 65544 (by decide +kernel) c261 c274

theorem c276 : goal 26 67051513 8 13 3 3 4 [266240, 131584, 65600, 7168, 896, 112, 9, 7] :=
  @pinRule 26 67051513 7 13 3 3 4 [266240, 131584, 65600, 7168, 896, 112, 9, 7] 0 rfl c275

theorem c277 : goal 26 66785264 5 9 2 2 4 [3088, 131584, 65600, 896, 112] :=
  @splitRule 26 66785264 5 8 2 2 4 [3088, 131584, 65600, 896, 112] 7864320 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 4) p195 (by decide) (by decide) (by decide)) p196

theorem c278 : goal 26 66785264 5 10 3 3 4 [131584, 65600, 896, 112] :=
  @splitRule 26 66785264 5 9 3 3 4 [131584, 65600, 896, 112] 3088 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p194 (by decide) (by decide) (by decide)) c277

theorem c279 : goal 26 66789360 6 10 3 3 4 [266240, 131584, 65600, 7168, 896, 112] :=
  @pinRule 26 66789360 5 10 3 3 4 [266240, 131584, 65600, 7168, 896, 112] 12 rfl c278

theorem c280 : goal 26 66985912 5 9 3 3 4 [262156, 266240, 131584, 7168, 896] :=
  @splitRule 26 66985912 5 8 3 3 4 [262156, 266240, 131584, 7168, 896] 524464 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p197 (by decide) (by decide) (by decide)) p198

theorem c281 : goal 26 66985976 6 9 3 3 4 [262156, 266240, 131584, 65600, 7168, 896, 112] :=
  @pinRule 26 66985976 5 9 3 3 4 [262156, 266240, 131584, 65600, 7168, 896, 112] 6 rfl c280

theorem c282 : goal 26 67051516 6 9 3 3 4 [65540, 262156, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051516 6 8 3 3 4 [65540, 262156, 266240, 131584, 65600, 7168, 896, 112] 263168 (by decide +kernel) p199 (expand (k' := 3) (z' := 3) (w' := 4) p200 (by decide) (by decide) (by decide))

theorem c283 : goal 26 67051516 6 10 3 3 4 [262156, 266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051516 6 9 3 3 4 [262156, 266240, 131584, 65600, 7168, 896, 112] 65540 (by decide +kernel) c281 c282

theorem c284 : goal 26 67051516 6 11 4 4 4 [266240, 131584, 65600, 7168, 896, 112] :=
  @splitRule 26 67051516 6 10 4 4 4 [266240, 131584, 65600, 7168, 896, 112] 262156 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c279 (by decide) (by decide) (by decide)) c283

theorem c285 : goal 26 67051517 7 12 4 4 4 [266240, 131584, 65600, 7168, 896, 112, 9] :=
  @pairRule 26 67051517 6 11 4 4 4 [266240, 131584, 65600, 7168, 896, 112, 9] 0 3 (by decide) rfl c284

theorem c286 : goal 26 67051519 8 13 4 4 4 [6, 266240, 131584, 65600, 7168, 896, 112, 9, 7] :=
  @pairRule 26 67051519 7 12 4 4 4 [6, 266240, 131584, 65600, 7168, 896, 112, 9, 7] 1 2 (by decide) rfl c285

theorem c287 : goal 26 67051519 8 14 4 4 4 [266240, 131584, 65600, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67051519 8 13 4 4 4 [266240, 131584, 65600, 7168, 896, 112, 9, 7] 6 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c276 (by decide) (by decide) (by decide)) c286

theorem c288 : goal 26 67051519 8 15 4 4 4 [131584, 65600, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67051519 8 14 4 4 4 [131584, 65600, 7168, 896, 112, 9, 7] 266240 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c256 (by decide) (by decide) (by decide)) c287

theorem c289 : goal 26 67051519 8 16 4 4 4 [65600, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67051519 8 15 4 4 4 [65600, 7168, 896, 112, 9, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c236 (by decide) (by decide) (by decide)) c288

theorem c290 : goal 26 67051519 8 17 4 4 4 [7168, 896, 112, 9, 7] :=
  @splitRule 26 67051519 8 16 4 4 4 [7168, 896, 112, 9, 7] 65600 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c220 (by decide) (by decide) (by decide)) c289

theorem c291 : goal 26 67037199 5 11 4 4 4 [57344, 9, 7] :=
  @splitRule 26 67037199 5 10 4 4 4 [57344, 9, 7] 10240 (by decide +kernel) p201 p202

theorem c292 : goal 26 67038223 6 12 4 4 4 [57344, 7168, 9, 7] :=
  @pairRule 26 67038223 5 11 4 4 4 [57344, 7168, 9, 7] 10 11 (by decide) rfl c291

theorem c293 : goal 26 67038221 5 10 4 3 4 [139264, 57344, 9, 7] :=
  @splitRule 26 67038221 5 9 4 3 4 [139264, 57344, 9, 7] 16388 (by decide +kernel) p204 (expand (k' := 4) (z' := 3) (w' := 4) p205 (by decide) (by decide) (by decide))

theorem c294 : goal 26 67042317 6 10 4 3 4 [139264, 4352, 57344, 7168, 9, 7] :=
  @pinRule 26 67042317 5 10 4 3 4 [139264, 4352, 57344, 7168, 9, 7] 12 rfl c293

theorem c295 : goal 26 67042575 6 9 4 3 4 [16392, 258, 139264, 4352, 57344, 7168, 9, 7] :=
  @splitRule 26 67042575 6 8 4 3 4 [16392, 258, 139264, 4352, 57344, 7168, 9, 7] 132096 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p207 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p208 (by decide) (by decide) (by decide))

theorem c296 : goal 26 67042575 6 10 4 3 4 [258, 139264, 4352, 57344, 7168, 9, 7] :=
  @splitRule 26 67042575 6 9 4 3 4 [258, 139264, 4352, 57344, 7168, 9, 7] 16392 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p206 (by decide) (by decide) (by decide)) c295

theorem c297 : goal 26 67042575 6 11 4 3 4 [139264, 4352, 57344, 7168, 9, 7] :=
  @splitRule 26 67042575 6 10 4 3 4 [139264, 4352, 57344, 7168, 9, 7] 258 (by decide +kernel) c294 c296

theorem c298 : goal 26 67042575 6 12 4 4 4 [4352, 57344, 7168, 9, 7] :=
  @splitRule 26 67042575 6 11 4 4 4 [4352, 57344, 7168, 9, 7] 139264 (by decide +kernel) p203 (expand (k' := 4) (z' := 4) (w' := 4) c297 (by decide) (by decide) (by decide))

theorem c299 : goal 26 67042575 6 13 4 4 4 [57344, 7168, 9, 7] :=
  @splitRule 26 67042575 6 12 4 4 4 [57344, 7168, 9, 7] 4352 (by decide +kernel) c292 c298

theorem c300 : goal 26 67042703 7 14 4 4 4 [57344, 7168, 896, 9, 7] :=
  @pairRule 26 67042703 6 13 4 4 4 [57344, 7168, 896, 9, 7] 7 8 (by decide) rfl c299

theorem c301 : goal 26 66906509 5 10 4 3 4 [10240, 57344, 9, 7] :=
  @splitRule 26 66906509 5 9 4 3 4 [10240, 57344, 9, 7] 16388 (by decide +kernel) p210 (expand (k' := 4) (z' := 3) (w' := 4) p211 (by decide) (by decide) (by decide))

theorem c302 : goal 26 66907021 6 10 4 3 4 [10240, 544, 57344, 896, 9, 7] :=
  @pinRule 26 66907021 5 10 4 3 4 [10240, 544, 57344, 896, 9, 7] 9 rfl c301

theorem c303 : goal 26 66907055 6 9 4 3 4 [16392, 34, 10240, 544, 57344, 896, 9, 7] :=
  @splitRule 26 66907055 6 8 4 3 4 [16392, 34, 10240, 544, 57344, 896, 9, 7] 2176 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p213 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p214 (by decide) (by decide) (by decide))

theorem c304 : goal 26 66907055 6 10 4 3 4 [34, 10240, 544, 57344, 896, 9, 7] :=
  @splitRule 26 66907055 6 9 4 3 4 [34, 10240, 544, 57344, 896, 9, 7] 16392 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p212 (by decide) (by decide) (by decide)) c303

theorem c305 : goal 26 66907055 6 11 4 3 4 [10240, 544, 57344, 896, 9, 7] :=
  @splitRule 26 66907055 6 10 4 3 4 [10240, 544, 57344, 896, 9, 7] 34 (by decide +kernel) c302 c304

theorem c306 : goal 26 66907055 6 12 4 4 4 [544, 57344, 896, 9, 7] :=
  @splitRule 26 66907055 6 11 4 4 4 [544, 57344, 896, 9, 7] 10240 (by decide +kernel) p209 (expand (k' := 4) (z' := 4) (w' := 4) c305 (by decide) (by decide) (by decide))

theorem c307 : goal 26 66908079 7 13 4 4 4 [544, 57344, 7168, 896, 9, 7] :=
  @pairRule 26 66908079 6 12 4 4 4 [544, 57344, 7168, 896, 9, 7] 10 11 (by decide) rfl c306

theorem c308 : goal 26 67017997 5 10 4 3 4 [135168, 7168, 9, 7] :=
  @splitRule 26 67017997 5 9 4 3 4 [135168, 7168, 9, 7] 1028 (by decide +kernel) p215 (expand (k' := 4) (z' := 3) (w' := 4) p216 (by decide) (by decide) (by decide))

theorem c309 : goal 26 67034381 6 11 4 3 4 [135168, 57344, 7168, 9, 7] :=
  @pairRule 26 67034381 5 10 4 3 4 [135168, 57344, 7168, 9, 7] 14 15 (by decide) rfl c308

theorem c310 : goal 26 67033357 5 10 4 4 4 [135168, 7168, 9, 7] :=
  @splitRule 26 67033357 5 9 4 4 4 [135168, 7168, 9, 7] 49408 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p217 (by decide) (by decide) (by decide)) p218

theorem c311 : goal 26 67041549 6 10 4 4 4 [8320, 135168, 57344, 7168, 9, 7] :=
  @pinRule 26 67041549 5 10 4 4 4 [8320, 135168, 57344, 7168, 9, 7] 13 rfl c310

theorem c312 : goal 26 67024013 6 9 2 2 4 [1152, 8320, 135168, 57344, 7168, 9, 7] :=
  @splitRule 26 67024013 6 8 2 2 4 [1152, 8320, 135168, 57344, 7168, 9, 7] 294912 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p219 (by decide) (by decide) (by decide)) p220

theorem c313 : goal 26 67042701 6 9 3 2 4 [18688, 1152, 8320, 135168, 57344, 7168, 9, 7] :=
  @splitRule 26 67042701 6 8 3 2 4 [18688, 1152, 8320, 135168, 57344, 7168, 9, 7] 1280 (by decide +kernel) p221 (expand (k' := 3) (z' := 2) (w' := 4) p222 (by decide) (by decide) (by decide))

theorem c314 : goal 26 67042701 6 10 4 3 4 [1152, 8320, 135168, 57344, 7168, 9, 7] :=
  @splitRule 26 67042701 6 9 4 3 4 [1152, 8320, 135168, 57344, 7168, 9, 7] 18688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c312 (by decide) (by decide) (by decide)) c313

theorem c315 : goal 26 67042701 6 11 4 4 4 [8320, 135168, 57344, 7168, 9, 7] :=
  @splitRule 26 67042701 6 10 4 4 4 [8320, 135168, 57344, 7168, 9, 7] 1152 (by decide +kernel) c311 (expand (k' := 4) (z' := 4) (w' := 4) c314 (by decide) (by decide) (by decide))

theorem c316 : goal 26 67042701 6 12 4 4 4 [135168, 57344, 7168, 9, 7] :=
  @splitRule 26 67042701 6 11 4 4 4 [135168, 57344, 7168, 9, 7] 8320 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c309 (by decide) (by decide) (by decide)) c315

theorem c317 : goal 26 67043213 7 12 4 4 4 [135168, 544, 57344, 7168, 896, 9, 7] :=
  @pinRule 26 67043213 6 12 4 4 4 [135168, 544, 57344, 7168, 896, 9, 7] 9 rfl c316

theorem c318 : goal 26 66984747 6 9 2 2 4 [34, 135168, 544, 7168, 896, 9, 7] :=
  @splitRule 26 66984747 6 8 2 2 4 [34, 135168, 544, 7168, 896, 9, 7] 262400 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p223 (by decide) (by decide) (by decide)) p224

theorem c319 : goal 26 67017647 6 9 3 2 4 [32900, 34, 135168, 544, 7168, 896, 9, 7] :=
  @splitRule 26 67017647 6 8 3 2 4 [32900, 34, 135168, 544, 7168, 896, 9, 7] 32770 (by decide +kernel) p225 (expand (k' := 3) (z' := 2) (w' := 4) p226 (by decide) (by decide) (by decide))

theorem c320 : goal 26 67017647 6 10 4 3 4 [34, 135168, 544, 7168, 896, 9, 7] :=
  @splitRule 26 67017647 6 9 4 3 4 [34, 135168, 544, 7168, 896, 9, 7] 32900 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c318 (by decide) (by decide) (by decide)) c319

theorem c321 : goal 26 67034031 7 11 4 3 4 [34, 135168, 544, 57344, 7168, 896, 9, 7] :=
  @pairRule 26 67034031 6 10 4 3 4 [34, 135168, 544, 57344, 7168, 896, 9, 7] 14 15 (by decide) rfl c320

theorem c322 : goal 26 66781069 6 10 3 2 4 [9216, 135168, 57344, 7168, 896, 9, 7] :=
  @splitRule 26 66781069 6 9 3 2 4 [9216, 135168, 57344, 7168, 896, 9, 7] 516 (by decide +kernel) p227 p228

theorem c323 : goal 26 66781101 7 10 3 2 4 [9216, 34, 135168, 544, 57344, 7168, 896, 9, 7] :=
  @pinRule 26 66781101 6 10 3 2 4 [9216, 34, 135168, 544, 57344, 7168, 896, 9, 7] 5 rfl c322

theorem c324 : goal 26 67043247 7 11 4 3 4 [9216, 34, 135168, 544, 57344, 7168, 896, 9, 7] :=
  @splitRule 26 67043247 7 10 4 3 4 [9216, 34, 135168, 544, 57344, 7168, 896, 9, 7] 262146 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c323 (by decide) (by decide) (by decide)) p229

theorem c325 : goal 26 67043247 7 12 4 3 4 [34, 135168, 544, 57344, 7168, 896, 9, 7] :=
  @splitRule 26 67043247 7 11 4 3 4 [34, 135168, 544, 57344, 7168, 896, 9, 7] 9216 (by decide +kernel) c321 c324

theorem c326 : goal 26 67043247 7 13 4 4 4 [135168, 544, 57344, 7168, 896, 9, 7] :=
  @splitRule 26 67043247 7 12 4 4 4 [135168, 544, 57344, 7168, 896, 9, 7] 34 (by decide +kernel) c317 (expand (k' := 4) (z' := 4) (w' := 4) c325 (by decide) (by decide) (by decide))

theorem c327 : goal 26 67043247 7 14 4 4 4 [544, 57344, 7168, 896, 9, 7] :=
  @splitRule 26 67043247 7 13 4 4 4 [544, 57344, 7168, 896, 9, 7] 135168 (by decide +kernel) c307 c326

theorem c328 : goal 26 67043247 7 15 4 4 4 [57344, 7168, 896, 9, 7] :=
  @splitRule 26 67043247 7 14 4 4 4 [57344, 7168, 896, 9, 7] 544 (by decide +kernel) c300 c327

theorem c329 : goal 26 67043263 8 16 4 4 4 [57344, 7168, 896, 112, 9, 7] :=
  @pairRule 26 67043263 7 15 4 4 4 [57344, 7168, 896, 112, 9, 7] 4 5 (by decide) rfl c328

theorem c330 : goal 26 66976864 6 9 2 1 4 [1056768, 528384, 262176, 65600, 57344, 7168, 112] :=
  @splitRule 26 66976864 6 8 2 1 4 [1056768, 528384, 262176, 65600, 57344, 7168, 112] 540672 (by decide +kernel) p233 (expand (k' := 2) (z' := 1) (w' := 4) p234 (by decide) (by decide) (by decide))

theorem c331 : goal 26 66976864 6 10 2 1 4 [528384, 262176, 65600, 57344, 7168, 112] :=
  @splitRule 26 66976864 6 9 2 1 4 [528384, 262176, 65600, 57344, 7168, 112] 1056768 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p232 (by decide) (by decide) (by decide)) c330

theorem c332 : goal 26 66976864 6 11 2 1 4 [262176, 65600, 57344, 7168, 112] :=
  @splitRule 26 66976864 6 10 2 1 4 [262176, 65600, 57344, 7168, 112] 528384 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p231 (by decide) (by decide) (by decide)) c331

theorem c333 : goal 26 66976864 6 12 2 2 4 [65600, 57344, 7168, 112] :=
  @splitRule 26 66976864 6 11 2 2 4 [65600, 57344, 7168, 112] 262176 (by decide +kernel) p230 (expand (k' := 2) (z' := 2) (w' := 4) c332 (by decide) (by decide) (by decide))

theorem c334 : goal 26 66845792 5 10 3 2 4 [65600, 57344, 7168, 112] :=
  @splitRule 26 66845792 5 9 3 2 4 [65600, 57344, 7168, 112] 135168 (by decide +kernel) p235 p236

theorem c335 : goal 26 66846048 6 11 3 2 4 [131332, 65600, 57344, 7168, 112] :=
  @pairRule 26 66846048 5 10 3 2 4 [131332, 65600, 57344, 7168, 112] 8 17 (by decide) rfl c334

theorem c336 : goal 26 67108196 6 10 3 2 4 [4352, 262148, 131332, 65600, 57344, 7168, 112] :=
  @splitRule 26 67108196 6 9 3 2 4 [4352, 262148, 131332, 65600, 57344, 7168, 112] 8224 (by decide +kernel) p238 p239

theorem c337 : goal 26 67108196 6 11 3 3 4 [262148, 131332, 65600, 57344, 7168, 112] :=
  @splitRule 26 67108196 6 10 3 3 4 [262148, 131332, 65600, 57344, 7168, 112] 4352 (by decide +kernel) p237 (expand (k' := 3) (z' := 3) (w' := 4) c336 (by decide) (by decide) (by decide))

theorem c338 : goal 26 67108196 6 12 3 3 4 [131332, 65600, 57344, 7168, 112] :=
  @splitRule 26 67108196 6 11 3 3 4 [131332, 65600, 57344, 7168, 112] 262148 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c335 (by decide) (by decide) (by decide)) c337

theorem c339 : goal 26 67108196 6 13 4 4 4 [65600, 57344, 7168, 112] :=
  @splitRule 26 67108196 6 12 4 4 4 [65600, 57344, 7168, 112] 131332 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c333 (by decide) (by decide) (by decide)) c338

theorem c340 : goal 26 67108324 7 14 4 4 4 [65600, 57344, 7168, 896, 112] :=
  @pairRule 26 67108324 6 13 4 4 4 [65600, 57344, 7168, 896, 112] 7 8 (by decide) rfl c339

theorem c341 : goal 26 67077090 5 10 4 3 4 [514, 65600, 896, 112] :=
  @splitRule 26 67077090 5 9 4 3 4 [514, 65600, 896, 112] 160 (by decide +kernel) p240 (expand (k' := 4) (z' := 3) (w' := 4) p241 (by decide) (by decide) (by decide))

theorem c342 : goal 26 67093474 6 11 4 3 4 [514, 65600, 57344, 896, 112] :=
  @pairRule 26 67093474 5 10 4 3 4 [514, 65600, 57344, 896, 112] 14 15 (by decide) rfl c341

theorem c343 : goal 26 67093346 5 10 4 4 4 [514, 65600, 896, 112] :=
  @splitRule 26 67093346 5 9 4 4 4 [514, 65600, 896, 112] 180224 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p242 (by decide) (by decide) (by decide)) p243

theorem c344 : goal 26 67101538 6 10 4 4 4 [10240, 514, 65600, 57344, 896, 112] :=
  @pinRule 26 67101538 5 10 4 4 4 [10240, 514, 65600, 57344, 896, 112] 13 rfl c343

theorem c345 : goal 26 66956002 6 9 2 2 4 [2176, 10240, 514, 65600, 57344, 896, 112] :=
  @splitRule 26 66956002 6 8 2 2 4 [2176, 10240, 514, 65600, 57344, 896, 112] 262146 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p244 (by decide) (by decide) (by decide)) p245

theorem c346 : goal 26 67103714 6 9 3 2 4 [147712, 2176, 10240, 514, 65600, 57344, 896, 112] :=
  @splitRule 26 67103714 6 8 3 2 4 [147712, 2176, 10240, 514, 65600, 57344, 896, 112] 131200 (by decide +kernel) p246 (expand (k' := 3) (z' := 2) (w' := 4) p247 (by decide) (by decide) (by decide))

theorem c347 : goal 26 67103714 6 10 4 3 4 [2176, 10240, 514, 65600, 57344, 896, 112] :=
  @splitRule 26 67103714 6 9 4 3 4 [2176, 10240, 514, 65600, 57344, 896, 112] 147712 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c345 (by decide) (by decide) (by decide)) c346

theorem c348 : goal 26 67103714 6 11 4 4 4 [10240, 514, 65600, 57344, 896, 112] :=
  @splitRule 26 67103714 6 10 4 4 4 [10240, 514, 65600, 57344, 896, 112] 2176 (by decide +kernel) c344 (expand (k' := 4) (z' := 4) (w' := 4) c347 (by decide) (by decide) (by decide))

theorem c349 : goal 26 67103714 6 12 4 4 4 [514, 65600, 57344, 896, 112] :=
  @splitRule 26 67103714 6 11 4 4 4 [514, 65600, 57344, 896, 112] 10240 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c342 (by decide) (by decide) (by decide)) c348

theorem c350 : goal 26 67104738 7 13 4 4 4 [514, 65600, 57344, 7168, 896, 112] :=
  @pairRule 26 67104738 6 12 4 4 4 [514, 65600, 57344, 7168, 896, 112] 10 11 (by decide) rfl c349

theorem c351 : goal 26 67079010 5 10 4 4 4 [514, 65600, 896, 112] :=
  @splitRule 26 67079010 5 9 4 4 4 [514, 65600, 896, 112] 165888 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p242 (by decide) (by decide) (by decide)) p248

theorem c352 : goal 26 67095394 6 11 4 4 4 [514, 65600, 57344, 896, 112] :=
  @pairRule 26 67095394 5 10 4 4 4 [514, 65600, 57344, 896, 112] 14 15 (by decide) rfl c351

theorem c353 : goal 26 67104610 6 10 3 2 4 [2306, 9216, 514, 65600, 57344, 896, 112] :=
  @splitRule 26 67104610 6 9 3 2 4 [2306, 9216, 514, 65600, 57344, 896, 112] 3072 (by decide +kernel) p250 p251

theorem c354 : goal 26 67104610 6 11 4 3 4 [9216, 514, 65600, 57344, 896, 112] :=
  @splitRule 26 67104610 6 10 4 3 4 [9216, 514, 65600, 57344, 896, 112] 2306 (by decide +kernel) p249 c353

theorem c355 : goal 26 67104610 6 12 4 4 4 [514, 65600, 57344, 896, 112] :=
  @splitRule 26 67104610 6 11 4 4 4 [514, 65600, 57344, 896, 112] 9216 (by decide +kernel) c352 (expand (k' := 4) (z' := 4) (w' := 4) c354 (by decide) (by decide) (by decide))

theorem c356 : goal 26 67108706 7 12 4 4 4 [4100, 514, 65600, 57344, 7168, 896, 112] :=
  @pinRule 26 67108706 6 12 4 4 4 [4100, 514, 65600, 57344, 7168, 896, 112] 12 rfl c355

theorem c357 : goal 26 67108228 5 10 3 2 4 [459008, 132, 4100, 57344, 7168] :=
  @splitRule 26 67108228 5 9 3 2 4 [459008, 132, 4100, 57344, 7168] 1280 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p253 (by decide) (by decide) (by decide)) p254

theorem c358 : goal 26 67108228 5 11 4 3 4 [132, 4100, 57344, 7168] :=
  @splitRule 26 67108228 5 10 4 3 4 [132, 4100, 57344, 7168] 459008 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p252 (by decide) (by decide) (by decide)) c357

theorem c359 : goal 26 67108740 6 11 4 3 4 [132, 4100, 514, 57344, 7168, 896] :=
  @pinRule 26 67108740 5 11 4 3 4 [132, 4100, 514, 57344, 7168, 896] 9 rfl c358

theorem c360 : goal 26 67108804 7 11 4 3 4 [132, 4100, 514, 65600, 57344, 7168, 896, 112] :=
  @pinRule 26 67108804 6 11 4 3 4 [132, 4100, 514, 65600, 57344, 7168, 896, 112] 6 rfl c359

theorem c361 : goal 26 66977252 6 9 3 2 4 [8224, 132, 4100, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 66977252 6 8 3 2 4 [8224, 132, 4100, 65600, 57344, 7168, 896, 112] 65792 (by decide +kernel) p256 (expand (k' := 3) (z' := 2) (w' := 4) p257 (by decide) (by decide) (by decide))

theorem c362 : goal 26 66977252 6 10 3 2 4 [132, 4100, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 66977252 6 9 3 2 4 [132, 4100, 65600, 57344, 7168, 896, 112] 8224 (by decide +kernel) p255 c361

theorem c363 : goal 26 66977254 7 10 3 2 4 [34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] :=
  @pinRule 26 66977254 6 10 3 2 4 [34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] 1 rfl c362

theorem c364 : goal 26 67108838 7 9 3 1 4 [794880, 131584, 34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 8 3 1 4 [794880, 131584, 34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] 66560 (by decide +kernel) (expand (k' := 3) (z' := 1) (w' := 4) p259 (by decide) (by decide) (by decide)) p260

theorem c365 : goal 26 67108838 7 10 4 2 4 [131584, 34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 9 4 2 4 [131584, 34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] 794880 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p258 (by decide) (by decide) (by decide)) c364

theorem c366 : goal 26 67108838 7 11 4 2 4 [34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 10 4 2 4 [34, 132, 4100, 514, 65600, 57344, 7168, 896, 112] 131584 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) c363 (by decide) (by decide) (by decide)) c365

theorem c367 : goal 26 67108838 7 12 4 3 4 [132, 4100, 514, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 11 4 3 4 [132, 4100, 514, 65600, 57344, 7168, 896, 112] 34 (by decide +kernel) c360 (expand (k' := 4) (z' := 3) (w' := 4) c366 (by decide) (by decide) (by decide))

theorem c368 : goal 26 67108838 7 13 4 4 4 [4100, 514, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 12 4 4 4 [4100, 514, 65600, 57344, 7168, 896, 112] 132 (by decide +kernel) c356 (expand (k' := 4) (z' := 4) (w' := 4) c367 (by decide) (by decide) (by decide))

theorem c369 : goal 26 67108838 7 14 4 4 4 [514, 65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 13 4 4 4 [514, 65600, 57344, 7168, 896, 112] 4100 (by decide +kernel) c350 c368

theorem c370 : goal 26 67108838 7 15 4 4 4 [65600, 57344, 7168, 896, 112] :=
  @splitRule 26 67108838 7 14 4 4 4 [65600, 57344, 7168, 896, 112] 514 (by decide +kernel) c340 c369

theorem c371 : goal 26 67108839 8 15 4 4 4 [65600, 57344, 7168, 896, 112, 9, 7] :=
  @pinRule 26 67108839 7 15 4 4 4 [65600, 57344, 7168, 896, 112, 9, 7] 0 rfl c370

theorem c372 : goal 26 66649095 5 10 2 2 4 [524289, 57344, 7168, 7] :=
  @splitRule 26 66649095 5 9 2 2 4 [524289, 57344, 7168, 7] 1052672 (by decide +kernel) p262 (expand (k' := 2) (z' := 2) (w' := 4) p263 (by decide) (by decide) (by decide))

theorem c373 : goal 26 66649095 5 11 2 2 4 [57344, 7168, 7] :=
  @splitRule 26 66649095 5 10 2 2 4 [57344, 7168, 7] 524289 (by decide +kernel) p261 c372

theorem c374 : goal 26 67108103 5 10 2 2 4 [1572865, 459008, 57344, 7168, 7] :=
  @splitRule 26 67108103 5 9 2 2 4 [1572865, 459008, 57344, 7168, 7] 524546 (by decide +kernel) (expand (k' := 1) (z' := 2) (w' := 4) p265 (by decide) (by decide) (by decide)) p266

theorem c375 : goal 26 67108103 5 11 3 3 4 [459008, 57344, 7168, 7] :=
  @splitRule 26 67108103 5 10 3 3 4 [459008, 57344, 7168, 7] 1572865 (by decide +kernel) (expand (k' := 2) (z' := 3) (w' := 4) p264 (by decide) (by decide) (by decide)) c374

theorem c376 : goal 26 67108103 5 12 4 4 4 [57344, 7168, 7] :=
  @splitRule 26 67108103 5 11 4 4 4 [57344, 7168, 7] 459008 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c373 (by decide) (by decide) (by decide)) c375

theorem c377 : goal 26 67108167 6 12 4 4 4 [65600, 57344, 7168, 112, 7] :=
  @pinRule 26 67108167 5 12 4 4 4 [65600, 57344, 7168, 112, 7] 6 rfl c376

theorem c378 : goal 26 67108175 7 12 4 4 4 [24, 65600, 57344, 7168, 112, 9, 7] :=
  @pinRule 26 67108175 6 12 4 4 4 [24, 65600, 57344, 7168, 112, 9, 7] 3 rfl c377

theorem c379 : goal 26 67108111 5 9 4 3 4 [9216, 4098, 57344, 7168, 9, 7] :=
  @splitRule 26 67108111 5 8 4 3 4 [9216, 4098, 57344, 7168, 9, 7] 258 (by decide +kernel) p269 (expand (k' := 4) (z' := 3) (w' := 4) p270 (by decide) (by decide) (by decide))

theorem c380 : goal 26 67108111 5 10 4 3 4 [4098, 57344, 7168, 9, 7] :=
  @splitRule 26 67108111 5 9 4 3 4 [4098, 57344, 7168, 9, 7] 9216 (by decide +kernel) p268 c379

theorem c381 : goal 26 67108111 5 11 4 3 4 [57344, 7168, 9, 7] :=
  @splitRule 26 67108111 5 10 4 3 4 [57344, 7168, 9, 7] 4098 (by decide +kernel) p267 c380

theorem c382 : goal 26 67108175 6 12 4 3 4 [65600, 57344, 7168, 9, 7] :=
  @pairRule 26 67108175 5 11 4 3 4 [65600, 57344, 7168, 9, 7] 6 16 (by decide) rfl c381

theorem c383 : goal 26 67108191 7 12 4 3 4 [16, 24, 65600, 57344, 7168, 112, 9, 7] :=
  @pinRule 26 67108191 6 12 4 3 4 [16, 24, 65600, 57344, 7168, 112, 9, 7] 4 rfl c382

theorem c384 : goal 26 67108191 7 13 4 4 4 [24, 65600, 57344, 7168, 112, 9, 7] :=
  @splitRule 26 67108191 7 12 4 4 4 [24, 65600, 57344, 7168, 112, 9, 7] 16 (by decide +kernel) c378 (expand (k' := 4) (z' := 4) (w' := 4) c383 (by decide) (by decide) (by decide))

theorem c385 : goal 26 67108319 8 14 4 4 4 [24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @pairRule 26 67108319 7 13 4 4 4 [24, 65600, 57344, 7168, 896, 112, 9, 7] 7 8 (by decide) rfl c384

theorem c386 : goal 26 66707549 6 9 1 1 4 [532480, 24, 65600, 57344, 112, 9, 7] :=
  @splitRule 26 66707549 6 8 1 1 4 [532480, 24, 65600, 57344, 112, 9, 7] 1048580 (by decide +kernel) (expand (k' := 1) (z' := 1) (w' := 4) p272 (by decide) (by decide) (by decide)) p273

theorem c387 : goal 26 66707549 6 10 1 1 4 [24, 65600, 57344, 112, 9, 7] :=
  @splitRule 26 66707549 6 9 1 1 4 [24, 65600, 57344, 112, 9, 7] 532480 (by decide +kernel) p271 c386

theorem c388 : goal 26 67103069 6 10 3 2 4 [395520, 24, 65600, 57344, 112, 9, 7] :=
  @splitRule 26 67103069 6 9 3 2 4 [395520, 24, 65600, 57344, 112, 9, 7] 260 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p274 (by decide) (by decide) (by decide)) p275

theorem c389 : goal 26 67103069 6 11 4 3 4 [24, 65600, 57344, 112, 9, 7] :=
  @splitRule 26 67103069 6 10 4 3 4 [24, 65600, 57344, 112, 9, 7] 395520 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) c387 (by decide) (by decide) (by decide)) c388

theorem c390 : goal 26 67103581 7 11 4 3 4 [544, 24, 65600, 57344, 896, 112, 9, 7] :=
  @pinRule 26 67103581 6 11 4 3 4 [544, 24, 65600, 57344, 896, 112, 9, 7] 9 rfl c389

theorem c391 : goal 26 67103615 7 11 4 3 4 [34, 544, 24, 65600, 57344, 896, 112, 9, 7] :=
  @splitRule 26 67103615 7 10 4 3 4 [34, 544, 24, 65600, 57344, 896, 112, 9, 7] 8196 (by decide +kernel) p276 p277

theorem c392 : goal 26 67103615 7 12 4 3 4 [544, 24, 65600, 57344, 896, 112, 9, 7] :=
  @splitRule 26 67103615 7 11 4 3 4 [544, 24, 65600, 57344, 896, 112, 9, 7] 34 (by decide +kernel) c390 c391

theorem c393 : goal 26 67104639 8 13 4 3 4 [544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @pairRule 26 67104639 7 12 4 3 4 [544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 10 11 (by decide) rfl c392

theorem c394 : goal 26 67083263 7 10 4 3 4 [384, 4224, 544, 24, 65600, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67083263 7 9 4 3 4 [384, 4224, 544, 24, 65600, 7168, 896, 112, 9, 7] 426000 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p279 (by decide) (by decide) (by decide)) p280

theorem c395 : goal 26 67083263 7 11 4 3 4 [4224, 544, 24, 65600, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67083263 7 10 4 3 4 [4224, 544, 24, 65600, 7168, 896, 112, 9, 7] 384 (by decide +kernel) p278 c394

theorem c396 : goal 26 67099647 8 12 4 3 4 [4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @pairRule 26 67099647 7 11 4 3 4 [4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 14 15 (by decide) rfl c395

theorem c397 : goal 26 67106183 5 10 4 4 4 [9216, 4224, 57344, 7168, 7] :=
  @splitRule 26 67106183 5 9 4 4 4 [9216, 4224, 57344, 7168, 7] 1152 (by decide +kernel) p281 (expand (k' := 4) (z' := 4) (w' := 4) p282 (by decide) (by decide) (by decide))

theorem c398 : goal 26 67106695 6 10 4 4 4 [9216, 4224, 544, 57344, 7168, 896, 7] :=
  @pinRule 26 67106695 5 10 4 4 4 [9216, 4224, 544, 57344, 7168, 896, 7] 9 rfl c397

theorem c399 : goal 26 67106759 7 10 4 4 4 [9216, 4224, 544, 65600, 57344, 7168, 896, 112, 7] :=
  @pinRule 26 67106759 6 10 4 4 4 [9216, 4224, 544, 65600, 57344, 7168, 896, 112, 7] 6 rfl c398

theorem c400 : goal 26 67106791 7 11 4 4 4 [9216, 4224, 544, 65600, 57344, 7168, 896, 112, 7] :=
  @splitRule 26 67106791 7 10 4 4 4 [9216, 4224, 544, 65600, 57344, 7168, 896, 112, 7] 32 (by decide +kernel) c399 (expand (k' := 4) (z' := 4) (w' := 4) p283 (by decide) (by decide) (by decide))

theorem c401 : goal 26 67106799 8 11 4 4 4 [9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @pinRule 26 67106799 7 11 4 4 4 [9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 3 rfl c400

theorem c402 : goal 26 67108863 8 10 4 2 4 [16392, 2064, 9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 9 4 2 4 [16392, 2064, 9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 4096 (by decide +kernel) p285 p286

theorem c403 : goal 26 67108863 8 11 4 3 4 [2064, 9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 10 4 3 4 [2064, 9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 16392 (by decide +kernel) p284 (expand (k' := 4) (z' := 3) (w' := 4) c402 (by decide) (by decide) (by decide))

theorem c404 : goal 26 67108863 8 12 4 4 4 [9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 11 4 4 4 [9216, 4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 2064 (by decide +kernel) c401 (expand (k' := 4) (z' := 4) (w' := 4) c403 (by decide) (by decide) (by decide))

theorem c405 : goal 26 67108863 8 13 4 4 4 [4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 12 4 4 4 [4224, 544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 9216 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c396 (by decide) (by decide) (by decide)) c404

theorem c406 : goal 26 67108863 8 14 4 4 4 [544, 24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 13 4 4 4 [544, 24, 65600, 57344, 7168, 896, 112, 9, 7] 4224 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c393 (by decide) (by decide) (by decide)) c405

theorem c407 : goal 26 67108863 8 15 4 4 4 [24, 65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 14 4 4 4 [24, 65600, 57344, 7168, 896, 112, 9, 7] 544 (by decide +kernel) c385 c406

theorem c408 : goal 26 67108863 8 16 4 4 4 [65600, 57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 15 4 4 4 [65600, 57344, 7168, 896, 112, 9, 7] 24 (by decide +kernel) c371 c407

theorem c409 : goal 26 67108863 8 17 4 4 4 [57344, 7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 16 4 4 4 [57344, 7168, 896, 112, 9, 7] 65600 (by decide +kernel) c329 c408

theorem c410 : goal 26 67108863 8 18 5 5 4 [7168, 896, 112, 9, 7] :=
  @splitRule 26 67108863 8 17 5 5 4 [7168, 896, 112, 9, 7] 57344 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c290 (by decide) (by decide) (by decide)) c409

theorem c411 : goal 26 67108863 8 19 6 6 4 [896, 112, 9, 7] :=
  @splitRule 26 67108863 8 18 6 6 4 [896, 112, 9, 7] 7168 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c194 (by decide) (by decide) (by decide)) c410

theorem c412 : goal 26 67108863 8 20 7 7 4 [112, 9, 7] :=
  @splitRule 26 67108863 8 19 7 7 4 [112, 9, 7] 896 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c75 (by decide) (by decide) (by decide)) c411

theorem c413 : goal 26 67108863 8 21 8 8 4 [9, 7] :=
  @splitRule 26 67108863 8 20 8 8 4 [9, 7] 112 (by decide +kernel) (expand (k' := 7) (z' := 8) (w' := 4) c17 (by decide) (by decide) (by decide)) c412

theorem c414 : goal 26 66977823 5 10 2 2 4 [24, 9, 7] :=
  @splitRule 26 66977823 5 9 2 2 4 [24, 9, 7] 131074 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p290 (by decide) (by decide) (by decide)) p291

theorem c415 : goal 26 67043359 6 11 2 2 4 [196608, 24, 9, 7] :=
  @pairRule 26 67043359 5 10 2 2 4 [196608, 24, 9, 7] 16 17 (by decide) rfl c414

theorem c416 : goal 26 67043359 6 12 2 2 4 [24, 9, 7] :=
  @splitRule 26 67043359 6 11 2 2 4 [24, 9, 7] 196608 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p289 (by decide) (by decide) (by decide)) c415

theorem c417 : goal 26 67076127 5 10 2 2 4 [32770, 24, 9, 7] :=
  @splitRule 26 67076127 5 9 2 2 4 [32770, 24, 9, 7] 65552 (by decide +kernel) p293 p294

theorem c418 : goal 26 67076127 5 11 2 2 4 [24, 9, 7] :=
  @splitRule 26 67076127 5 10 2 2 4 [24, 9, 7] 32770 (by decide +kernel) p292 c417

theorem c419 : goal 26 67092511 6 12 2 2 4 [49152, 24, 9, 7] :=
  @pairRule 26 67092511 5 11 2 2 4 [49152, 24, 9, 7] 14 15 (by decide) rfl c418

theorem c420 : goal 26 67092511 6 13 2 2 4 [24, 9, 7] :=
  @splitRule 26 67092511 6 12 2 2 4 [24, 9, 7] 49152 (by decide +kernel) c416 c419

theorem c421 : goal 26 67100703 7 14 2 2 4 [24576, 24, 9, 7] :=
  @pairRule 26 67100703 6 13 2 2 4 [24576, 24, 9, 7] 13 14 (by decide) rfl c420

theorem c422 : goal 26 67100703 7 15 2 2 4 [24, 9, 7] :=
  @splitRule 26 67100703 7 14 2 2 4 [24, 9, 7] 24576 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p288 (by decide) (by decide) (by decide)) c421

theorem c423 : goal 26 67100701 6 13 4 3 4 [24, 9, 7] :=
  @splitRule 26 67100701 6 12 4 3 4 [24, 9, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p295 (by decide) (by decide) (by decide)) p296

theorem c424 : goal 26 67096583 5 12 4 3 4 [4098, 7] :=
  @splitRule 26 67096583 5 11 4 3 4 [4098, 7] 16385 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p297 (by decide) (by decide) (by decide)) p298

theorem c425 : goal 26 67096591 6 12 4 3 4 [4098, 24, 9, 7] :=
  @pinRule 26 67096591 5 12 4 3 4 [4098, 24, 9, 7] 3 rfl c424

theorem c426 : goal 26 66990111 6 11 2 2 4 [8208, 4098, 24, 9, 7] :=
  @splitRule 26 66990111 6 10 2 2 4 [8208, 4098, 24, 9, 7] 4096 (by decide +kernel) p299 (expand (k' := 2) (z' := 2) (w' := 4) p300 (by decide) (by decide) (by decide))

theorem c427 : goal 26 67104799 6 11 4 3 4 [114688, 8208, 4098, 24, 9, 7] :=
  @splitRule 26 67104799 6 10 4 3 4 [114688, 8208, 4098, 24, 9, 7] 4100 (by decide +kernel) p301 (expand (k' := 4) (z' := 3) (w' := 4) p302 (by decide) (by decide) (by decide))

theorem c428 : goal 26 67104799 6 12 5 4 4 [8208, 4098, 24, 9, 7] :=
  @splitRule 26 67104799 6 11 5 4 4 [8208, 4098, 24, 9, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c426 (by decide) (by decide) (by decide)) c427

theorem c429 : goal 26 67104799 6 13 5 4 4 [4098, 24, 9, 7] :=
  @splitRule 26 67104799 6 12 5 4 4 [4098, 24, 9, 7] 8208 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c425 (by decide) (by decide) (by decide)) c428

theorem c430 : goal 26 67104799 6 14 5 4 4 [24, 9, 7] :=
  @splitRule 26 67104799 6 13 5 4 4 [24, 9, 7] 4098 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c423 (by decide) (by decide) (by decide)) c429

theorem c431 : goal 26 67106847 7 15 5 4 4 [6144, 24, 9, 7] :=
  @pairRule 26 67106847 6 14 5 4 4 [6144, 24, 9, 7] 11 12 (by decide) rfl c430

theorem c432 : goal 26 67106847 7 16 5 4 4 [24, 9, 7] :=
  @splitRule 26 67106847 7 15 5 4 4 [24, 9, 7] 6144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c422 (by decide) (by decide) (by decide)) c431

theorem c433 : goal 26 67107871 8 17 5 4 4 [3072, 24, 9, 7] :=
  @pairRule 26 67107871 7 16 5 4 4 [3072, 24, 9, 7] 10 11 (by decide) rfl c432

theorem c434 : goal 26 67107871 8 18 5 4 4 [24, 9, 7] :=
  @splitRule 26 67107871 8 17 5 4 4 [24, 9, 7] 3072 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p287 (by decide) (by decide) (by decide)) c433

theorem c435 : goal 26 67106832 4 10 5 4 4 [8208, 6160] :=
  @splitRule 26 67106832 4 9 5 4 4 [8208, 6160] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p305 (by decide) (by decide) (by decide)) p306

theorem c436 : goal 26 67106832 4 11 5 4 4 [6160] :=
  @splitRule 26 67106832 4 10 5 4 4 [6160] 8208 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p304 (by decide) (by decide) (by decide)) c435

theorem c437 : goal 26 67106832 4 12 6 5 4 [] :=
  @splitRule 26 67106832 4 11 6 5 4 [] 6160 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p303 (by decide) (by decide) (by decide)) c436

theorem c438 : goal 26 67106840 5 13 6 5 4 [24] :=
  @pairRule 26 67106840 4 12 6 5 4 [24] 3 4 (by decide) rfl c437

theorem c439 : goal 26 67106841 6 13 6 5 4 [24, 9, 7] :=
  @pinRule 26 67106841 5 13 6 5 4 [24, 9, 7] 0 rfl c438

theorem c440 : goal 26 67106841 5 11 4 3 4 [14336, 17, 24, 9] :=
  @splitRule 26 67106841 5 10 4 3 4 [14336, 17, 24, 9] 18432 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p309 (by decide) (by decide) (by decide)) p310

theorem c441 : goal 26 67106841 5 12 5 4 4 [17, 24, 9] :=
  @splitRule 26 67106841 5 11 5 4 4 [17, 24, 9] 14336 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p308 (by decide) (by decide) (by decide)) c440

theorem c442 : goal 26 67106841 5 13 5 4 4 [24, 9] :=
  @splitRule 26 67106841 5 12 5 4 4 [24, 9] 17 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p307 (by decide) (by decide) (by decide)) c441

theorem c443 : goal 26 67106845 6 13 5 4 4 [4, 24, 9, 7] :=
  @pinRule 26 67106845 5 13 5 4 4 [4, 24, 9, 7] 2 rfl c442

theorem c444 : goal 26 67106845 6 14 6 5 4 [24, 9, 7] :=
  @splitRule 26 67106845 6 13 6 5 4 [24, 9, 7] 4 (by decide +kernel) c439 (expand (k' := 6) (z' := 5) (w' := 4) c443 (by decide) (by decide) (by decide))

theorem c445 : goal 26 67105799 5 11 3 3 4 [57344, 4097, 1026, 7] :=
  @splitRule 26 67105799 5 10 3 3 4 [57344, 4097, 1026, 7] 8196 (by decide +kernel) p313 (expand (k' := 3) (z' := 3) (w' := 4) p314 (by decide) (by decide) (by decide))

theorem c446 : goal 26 67105799 5 12 5 4 4 [4097, 1026, 7] :=
  @splitRule 26 67105799 5 11 5 4 4 [4097, 1026, 7] 57344 (by decide +kernel) p312 (expand (k' := 4) (z' := 3) (w' := 4) c445 (by decide) (by decide) (by decide))

theorem c447 : goal 26 67105799 5 13 5 4 4 [1026, 7] :=
  @splitRule 26 67105799 5 12 5 4 4 [1026, 7] 4097 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p311 (by decide) (by decide) (by decide)) c446

theorem c448 : goal 26 67105807 6 13 5 4 4 [1026, 24, 9, 7] :=
  @pinRule 26 67105807 5 13 5 4 4 [1026, 24, 9, 7] 3 rfl c447

theorem c449 : goal 26 67101711 5 11 3 3 4 [57344, 1026, 9, 7] :=
  @splitRule 26 67101711 5 10 3 3 4 [57344, 1026, 9, 7] 8196 (by decide +kernel) p316 (expand (k' := 3) (z' := 3) (w' := 4) p317 (by decide) (by decide) (by decide))

theorem c450 : goal 26 67101711 5 12 5 4 4 [1026, 9, 7] :=
  @splitRule 26 67101711 5 11 5 4 4 [1026, 9, 7] 57344 (by decide +kernel) p315 (expand (k' := 4) (z' := 3) (w' := 4) c449 (by decide) (by decide) (by decide))

theorem c451 : goal 26 67101727 6 12 5 4 4 [2064, 1026, 24, 9, 7] :=
  @pinRule 26 67101727 5 12 5 4 4 [2064, 1026, 24, 9, 7] 4 rfl c450

theorem c452 : goal 26 67106841 5 11 3 3 4 [6144, 2064, 24, 9] :=
  @splitRule 26 67106841 5 10 3 3 4 [6144, 2064, 24, 9] 8193 (by decide +kernel) p318 p319

theorem c453 : goal 26 67106843 6 11 3 3 4 [6144, 2064, 1026, 24, 9, 7] :=
  @pinRule 26 67106843 5 11 3 3 4 [6144, 2064, 1026, 24, 9, 7] 1 rfl c452

theorem c454 : goal 26 67107871 6 10 4 3 4 [8194, 1028, 6144, 2064, 1026, 24, 9, 7] :=
  @splitRule 26 67107871 6 9 4 3 4 [8194, 1028, 6144, 2064, 1026, 24, 9, 7] 4 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p321 (by decide) (by decide) (by decide)) p322

theorem c455 : goal 26 67107871 6 11 4 3 4 [1028, 6144, 2064, 1026, 24, 9, 7] :=
  @splitRule 26 67107871 6 10 4 3 4 [1028, 6144, 2064, 1026, 24, 9, 7] 8194 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p320 (by decide) (by decide) (by decide)) c454

theorem c456 : goal 26 67107871 6 12 4 3 4 [6144, 2064, 1026, 24, 9, 7] :=
  @splitRule 26 67107871 6 11 4 3 4 [6144, 2064, 1026, 24, 9, 7] 1028 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) c453 (by decide) (by decide) (by decide)) c455

theorem c457 : goal 26 67107871 6 13 5 4 4 [2064, 1026, 24, 9, 7] :=
  @splitRule 26 67107871 6 12 5 4 4 [2064, 1026, 24, 9, 7] 6144 (by decide +kernel) c451 (expand (k' := 5) (z' := 4) (w' := 4) c456 (by decide) (by decide) (by decide))

theorem c458 : goal 26 67107871 6 14 5 4 4 [1026, 24, 9, 7] :=
  @splitRule 26 67107871 6 13 5 4 4 [1026, 24, 9, 7] 2064 (by decide +kernel) c448 c457

theorem c459 : goal 26 67107871 6 15 6 5 4 [24, 9, 7] :=
  @splitRule 26 67107871 6 14 6 5 4 [24, 9, 7] 1026 (by decide +kernel) c444 (expand (k' := 6) (z' := 5) (w' := 4) c458 (by decide) (by decide) (by decide))

theorem c460 : goal 26 67108383 7 16 6 5 4 [1536, 24, 9, 7] :=
  @pairRule 26 67108383 6 15 6 5 4 [1536, 24, 9, 7] 9 10 (by decide) rfl c459

theorem c461 : goal 26 67108383 7 17 6 5 4 [24, 9, 7] :=
  @splitRule 26 67108383 7 16 6 5 4 [24, 9, 7] 1536 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c432 (by decide) (by decide) (by decide)) c460

theorem c462 : goal 26 67108639 8 18 6 5 4 [768, 24, 9, 7] :=
  @pairRule 26 67108639 7 17 6 5 4 [768, 24, 9, 7] 8 9 (by decide) rfl c461

theorem c463 : goal 26 67108639 8 19 6 5 4 [24, 9, 7] :=
  @splitRule 26 67108639 8 18 6 5 4 [24, 9, 7] 768 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c434 (by decide) (by decide) (by decide)) c462

theorem c464 : goal 26 67076127 5 10 2 2 4 [32770, 24, 9, 7] :=
  @splitRule 26 67076127 5 9 2 2 4 [32770, 24, 9, 7] 65552 (by decide +kernel) p323 p324

theorem c465 : goal 26 67076127 5 11 2 2 4 [24, 9, 7] :=
  @splitRule 26 67076127 5 10 2 2 4 [24, 9, 7] 32770 (by decide +kernel) p292 c464

theorem c466 : goal 26 67092511 6 12 2 2 4 [49152, 24, 9, 7] :=
  @pairRule 26 67092511 5 11 2 2 4 [49152, 24, 9, 7] 14 15 (by decide) rfl c465

theorem c467 : goal 26 67092511 6 13 2 2 4 [24, 9, 7] :=
  @splitRule 26 67092511 6 12 2 2 4 [24, 9, 7] 49152 (by decide +kernel) c416 c466

theorem c468 : goal 26 67100703 7 14 2 2 4 [24576, 24, 9, 7] :=
  @pairRule 26 67100703 6 13 2 2 4 [24576, 24, 9, 7] 13 14 (by decide) rfl c467

theorem c469 : goal 26 67100703 7 15 2 2 4 [24, 9, 7] :=
  @splitRule 26 67100703 7 14 2 2 4 [24, 9, 7] 24576 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p288 (by decide) (by decide) (by decide)) c468

theorem c470 : goal 26 67100701 6 13 4 3 4 [24, 9, 7] :=
  @splitRule 26 67100701 6 12 4 3 4 [24, 9, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p295 (by decide) (by decide) (by decide)) p325

theorem c471 : goal 26 67104799 6 14 5 4 4 [24, 9, 7] :=
  @splitRule 26 67104799 6 13 5 4 4 [24, 9, 7] 4098 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c470 (by decide) (by decide) (by decide)) c429

theorem c472 : goal 26 67106847 7 15 5 4 4 [6144, 24, 9, 7] :=
  @pairRule 26 67106847 6 14 5 4 4 [6144, 24, 9, 7] 11 12 (by decide) rfl c471

theorem c473 : goal 26 67106847 7 16 5 4 4 [24, 9, 7] :=
  @splitRule 26 67106847 7 15 5 4 4 [24, 9, 7] 6144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c469 (by decide) (by decide) (by decide)) c472

theorem c474 : goal 26 67076127 5 10 2 2 4 [32770, 24, 9, 7] :=
  @splitRule 26 67076127 5 9 2 2 4 [32770, 24, 9, 7] 65552 (by decide +kernel) p326 p294

theorem c475 : goal 26 67076127 5 11 2 2 4 [24, 9, 7] :=
  @splitRule 26 67076127 5 10 2 2 4 [24, 9, 7] 32770 (by decide +kernel) p292 c474

theorem c476 : goal 26 67092511 6 12 2 2 4 [49152, 24, 9, 7] :=
  @pairRule 26 67092511 5 11 2 2 4 [49152, 24, 9, 7] 14 15 (by decide) rfl c475

theorem c477 : goal 26 67092511 6 13 2 2 4 [24, 9, 7] :=
  @splitRule 26 67092511 6 12 2 2 4 [24, 9, 7] 49152 (by decide +kernel) c416 c476

theorem c478 : goal 26 66977823 5 10 2 2 4 [24, 9, 7] :=
  @splitRule 26 66977823 5 9 2 2 4 [24, 9, 7] 131074 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p290 (by decide) (by decide) (by decide)) p327

theorem c479 : goal 26 67084319 5 9 3 3 4 [393218, 106496, 24, 9, 7] :=
  @splitRule 26 67084319 5 8 3 3 4 [393218, 106496, 24, 9, 7] 20 (by decide +kernel) p329 (expand (k' := 3) (z' := 3) (w' := 4) p330 (by decide) (by decide) (by decide))

theorem c480 : goal 26 67084319 5 10 4 4 4 [106496, 24, 9, 7] :=
  @splitRule 26 67084319 5 9 4 4 4 [106496, 24, 9, 7] 393218 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p328 (by decide) (by decide) (by decide)) c479

theorem c481 : goal 26 67084319 5 11 5 5 4 [24, 9, 7] :=
  @splitRule 26 67084319 5 10 5 5 4 [24, 9, 7] 106496 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c478 (by decide) (by decide) (by decide)) c480

theorem c482 : goal 26 67088415 6 12 5 5 4 [13312, 24, 9, 7] :=
  @pairRule 26 67088415 5 11 5 5 4 [13312, 24, 9, 7] 12 13 (by decide) rfl c481

theorem c483 : goal 26 67092511 5 9 3 3 4 [393218, 114688, 24, 9, 7] :=
  @splitRule 26 67092511 5 8 3 3 4 [393218, 114688, 24, 9, 7] 20 (by decide +kernel) p332 (expand (k' := 3) (z' := 3) (w' := 4) p333 (by decide) (by decide) (by decide))

theorem c484 : goal 26 67092511 5 10 4 4 4 [114688, 24, 9, 7] :=
  @splitRule 26 67092511 5 9 4 4 4 [114688, 24, 9, 7] 393218 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p331 (by decide) (by decide) (by decide)) c483

theorem c485 : goal 26 67092511 5 11 5 5 4 [24, 9, 7] :=
  @splitRule 26 67092511 5 10 5 5 4 [24, 9, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c478 (by decide) (by decide) (by decide)) c484

theorem c486 : goal 26 67093535 6 11 5 5 4 [17408, 13312, 24, 9, 7] :=
  @pinRule 26 67093535 5 11 5 5 4 [17408, 13312, 24, 9, 7] 10 rfl c485

theorem c487 : goal 26 67100703 4 9 5 4 4 [24, 9, 7] :=
  @splitRule 26 67100703 4 8 5 4 4 [24, 9, 7] 24578 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p334 (by decide) (by decide) (by decide)) p335

theorem c488 : goal 26 67101727 5 10 5 4 4 [17408, 24, 9, 7] :=
  @pairRule 26 67101727 4 9 5 4 4 [17408, 24, 9, 7] 10 14 (by decide) rfl c487

theorem c489 : goal 26 67105823 6 11 5 4 4 [12288, 17408, 13312, 24, 9, 7] :=
  @pairRule 26 67105823 5 10 5 4 4 [12288, 17408, 13312, 24, 9, 7] 12 13 (by decide) rfl c488

theorem c490 : goal 26 67105823 6 12 5 5 4 [17408, 13312, 24, 9, 7] :=
  @splitRule 26 67105823 6 11 5 5 4 [17408, 13312, 24, 9, 7] 12288 (by decide +kernel) c486 (expand (k' := 5) (z' := 5) (w' := 4) c489 (by decide) (by decide) (by decide))

theorem c491 : goal 26 67105823 6 13 5 5 4 [13312, 24, 9, 7] :=
  @splitRule 26 67105823 6 12 5 5 4 [13312, 24, 9, 7] 17408 (by decide +kernel) c482 c490

theorem c492 : goal 26 67105823 6 14 6 6 4 [24, 9, 7] :=
  @splitRule 26 67105823 6 13 6 6 4 [24, 9, 7] 13312 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c477 (by decide) (by decide) (by decide)) c491

theorem c493 : goal 26 67106335 7 15 6 6 4 [1664, 24, 9, 7] :=
  @pairRule 26 67106335 6 14 6 6 4 [1664, 24, 9, 7] 9 10 (by decide) rfl c492

theorem c494 : goal 26 67096196 5 11 5 4 4 [49156, 2176, 1664] :=
  @splitRule 26 67096196 5 10 5 4 4 [49156, 2176, 1664] 65540 (by decide +kernel) p337 p338

theorem c495 : goal 26 67096196 5 12 6 5 4 [2176, 1664] :=
  @splitRule 26 67096196 5 11 6 5 4 [2176, 1664] 49156 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p336 (by decide) (by decide) (by decide)) c494

theorem c496 : goal 26 67096198 6 13 6 5 4 [2176, 1664, 7] :=
  @pairRule 26 67096198 5 12 6 5 4 [2176, 1664, 7] 1 2 (by decide) rfl c495

theorem c497 : goal 26 66989703 6 9 3 2 4 [131076, 917504, 514, 8193, 2176, 1664, 7] :=
  @splitRule 26 66989703 6 8 3 2 4 [131076, 917504, 514, 8193, 2176, 1664, 7] 3072 (by decide +kernel) p342 (expand (k' := 3) (z' := 2) (w' := 4) p343 (by decide) (by decide) (by decide))

theorem c498 : goal 26 66989703 6 10 3 2 4 [917504, 514, 8193, 2176, 1664, 7] :=
  @splitRule 26 66989703 6 9 3 2 4 [917504, 514, 8193, 2176, 1664, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p341 (by decide) (by decide) (by decide)) c497

theorem c499 : goal 26 66989703 6 11 4 3 4 [514, 8193, 2176, 1664, 7] :=
  @splitRule 26 66989703 6 10 4 3 4 [514, 8193, 2176, 1664, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p340 (by decide) (by decide) (by decide)) c498

theorem c500 : goal 26 66989703 6 12 4 3 4 [8193, 2176, 1664, 7] :=
  @splitRule 26 66989703 6 11 4 3 4 [8193, 2176, 1664, 7] 514 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p339 (by decide) (by decide) (by decide)) c499

theorem c501 : goal 26 67102213 5 10 4 3 4 [147456, 114688, 8193, 7] :=
  @splitRule 26 67102213 5 9 4 3 4 [147456, 114688, 8193, 7] 32772 (by decide +kernel) p345 (expand (k' := 4) (z' := 3) (w' := 4) p346 (by decide) (by decide) (by decide))

theorem c502 : goal 26 67102341 6 10 4 3 4 [147456, 114688, 8193, 2176, 1664, 7] :=
  @pinRule 26 67102341 5 10 4 3 4 [147456, 114688, 8193, 2176, 1664, 7] 7 rfl c501

theorem c503 : goal 26 67104391 6 9 4 3 4 [40960, 2050, 147456, 114688, 8193, 2176, 1664, 7] :=
  @splitRule 26 67104391 6 8 4 3 4 [40960, 2050, 147456, 114688, 8193, 2176, 1664, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p348 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p349 (by decide) (by decide) (by decide))

theorem c504 : goal 26 67104391 6 10 4 3 4 [2050, 147456, 114688, 8193, 2176, 1664, 7] :=
  @splitRule 26 67104391 6 9 4 3 4 [2050, 147456, 114688, 8193, 2176, 1664, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p347 (by decide) (by decide) (by decide)) c503

theorem c505 : goal 26 67104391 6 11 4 3 4 [147456, 114688, 8193, 2176, 1664, 7] :=
  @splitRule 26 67104391 6 10 4 3 4 [147456, 114688, 8193, 2176, 1664, 7] 2050 (by decide +kernel) c502 c504

theorem c506 : goal 26 67104391 6 12 5 4 4 [114688, 8193, 2176, 1664, 7] :=
  @splitRule 26 67104391 6 11 5 4 4 [114688, 8193, 2176, 1664, 7] 147456 (by decide +kernel) p344 (expand (k' := 5) (z' := 4) (w' := 4) c505 (by decide) (by decide) (by decide))

theorem c507 : goal 26 67104391 6 13 6 5 4 [8193, 2176, 1664, 7] :=
  @splitRule 26 67104391 6 12 6 5 4 [8193, 2176, 1664, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c500 (by decide) (by decide) (by decide)) c506

theorem c508 : goal 26 67104391 6 14 6 5 4 [2176, 1664, 7] :=
  @splitRule 26 67104391 6 13 6 5 4 [2176, 1664, 7] 8193 (by decide +kernel) c496 c507

theorem c509 : goal 26 67104399 7 14 6 5 4 [2176, 1664, 24, 9, 7] :=
  @pinRule 26 67104399 6 14 6 5 4 [2176, 1664, 24, 9, 7] 3 rfl c508

theorem c510 : goal 26 67100687 5 11 5 4 4 [57344, 9, 7] :=
  @splitRule 26 67100687 5 10 5 4 4 [57344, 9, 7] 73728 (by decide +kernel) p351 p352

theorem c511 : goal 26 67100687 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67100687 5 11 6 5 4 [9, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p350 (by decide) (by decide) (by decide)) c510

theorem c512 : goal 26 67100703 6 12 6 5 4 [4112, 24, 9, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [4112, 24, 9, 7] 4 rfl c511

theorem c513 : goal 26 67092511 5 10 5 4 4 [114688, 24, 9, 7] :=
  @splitRule 26 67092511 5 9 5 4 4 [114688, 24, 9, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p353 (by decide) (by decide) (by decide)) p354

theorem c514 : goal 26 67092511 5 11 6 5 4 [24, 9, 7] :=
  @splitRule 26 67092511 5 10 6 5 4 [24, 9, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c414 (by decide) (by decide) (by decide)) c513

theorem c515 : goal 26 67096607 6 11 6 5 4 [6144, 4112, 24, 9, 7] :=
  @pinRule 26 67096607 5 11 6 5 4 [6144, 4112, 24, 9, 7] 12 rfl c514

theorem c516 : goal 26 67100687 4 10 6 4 4 [9, 7] :=
  @splitRule 26 67100687 4 9 6 4 4 [9, 7] 57344 (by decide +kernel) p355 (expand (k' := 5) (z' := 3) (w' := 4) p356 (by decide) (by decide) (by decide))

theorem c517 : goal 26 67102735 5 10 6 4 4 [10240, 6144, 9, 7] :=
  @pinRule 26 67102735 4 10 6 4 4 [10240, 6144, 9, 7] 11 rfl c516

theorem c518 : goal 26 67102751 6 10 6 4 4 [10240, 6144, 4112, 24, 9, 7] :=
  @pinRule 26 67102751 5 10 6 4 4 [10240, 6144, 4112, 24, 9, 7] 4 rfl c517

theorem c519 : goal 26 67100703 4 9 6 4 4 [24, 9, 7] :=
  @splitRule 26 67100703 4 8 6 4 4 [24, 9, 7] 24578 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p334 (by decide) (by decide) (by decide)) p357

theorem c520 : goal 26 67102751 5 10 6 4 4 [10240, 24, 9, 7] :=
  @pairRule 26 67102751 4 9 6 4 4 [10240, 24, 9, 7] 11 13 (by decide) rfl c519

theorem c521 : goal 26 67106847 6 10 6 4 4 [4096, 10240, 6144, 4112, 24, 9, 7] :=
  @pinRule 26 67106847 5 10 6 4 4 [4096, 10240, 6144, 4112, 24, 9, 7] 12 rfl c520

theorem c522 : goal 26 67106847 6 11 6 4 4 [10240, 6144, 4112, 24, 9, 7] :=
  @splitRule 26 67106847 6 10 6 4 4 [10240, 6144, 4112, 24, 9, 7] 4096 (by decide +kernel) c518 c521

theorem c523 : goal 26 67106847 6 12 6 5 4 [6144, 4112, 24, 9, 7] :=
  @splitRule 26 67106847 6 11 6 5 4 [6144, 4112, 24, 9, 7] 10240 (by decide +kernel) c515 (expand (k' := 6) (z' := 5) (w' := 4) c522 (by decide) (by decide) (by decide))

theorem c524 : goal 26 67106847 6 13 6 5 4 [4112, 24, 9, 7] :=
  @splitRule 26 67106847 6 12 6 5 4 [4112, 24, 9, 7] 6144 (by decide +kernel) c512 c523

theorem c525 : goal 26 67106975 7 13 6 5 4 [4112, 2176, 1664, 24, 9, 7] :=
  @pinRule 26 67106975 6 13 6 5 4 [4112, 2176, 1664, 24, 9, 7] 7 rfl c524

theorem c526 : goal 26 67080223 5 10 5 4 4 [4112, 24, 9, 7] :=
  @splitRule 26 67080223 5 9 5 4 4 [4112, 24, 9, 7] 36864 (by decide +kernel) p358 p359

theorem c527 : goal 26 67107871 5 9 5 3 4 [10, 27648, 4112, 24, 9, 7] :=
  @splitRule 26 67107871 5 8 5 3 4 [10, 27648, 4112, 24, 9, 7] 1028 (by decide +kernel) p361 (expand (k' := 5) (z' := 3) (w' := 4) p362 (by decide) (by decide) (by decide))

theorem c528 : goal 26 67107871 5 10 5 4 4 [27648, 4112, 24, 9, 7] :=
  @splitRule 26 67107871 5 9 5 4 4 [27648, 4112, 24, 9, 7] 10 (by decide +kernel) p360 (expand (k' := 5) (z' := 4) (w' := 4) c527 (by decide) (by decide) (by decide))

theorem c529 : goal 26 67107871 5 11 6 5 4 [4112, 24, 9, 7] :=
  @splitRule 26 67107871 5 10 6 5 4 [4112, 24, 9, 7] 27648 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c526 (by decide) (by decide) (by decide)) c528

theorem c530 : goal 26 67107999 6 12 6 5 4 [4112, 2176, 24, 9, 7] :=
  @pairRule 26 67107999 5 11 6 5 4 [4112, 2176, 24, 9, 7] 7 11 (by decide) rfl c529

theorem c531 : goal 26 67108511 7 13 6 5 4 [1536, 4112, 2176, 1664, 24, 9, 7] :=
  @pairRule 26 67108511 6 12 6 5 4 [1536, 4112, 2176, 1664, 24, 9, 7] 9 10 (by decide) rfl c530

theorem c532 : goal 26 67108511 7 14 6 5 4 [4112, 2176, 1664, 24, 9, 7] :=
  @splitRule 26 67108511 7 13 6 5 4 [4112, 2176, 1664, 24, 9, 7] 1536 (by decide +kernel) c525 c531

theorem c533 : goal 26 67108511 7 15 6 5 4 [2176, 1664, 24, 9, 7] :=
  @splitRule 26 67108511 7 14 6 5 4 [2176, 1664, 24, 9, 7] 4112 (by decide +kernel) c509 c532

theorem c534 : goal 26 67108511 7 16 6 6 4 [1664, 24, 9, 7] :=
  @splitRule 26 67108511 7 15 6 6 4 [1664, 24, 9, 7] 2176 (by decide +kernel) c493 (expand (k' := 6) (z' := 6) (w' := 4) c533 (by decide) (by decide) (by decide))

theorem c535 : goal 26 67108511 7 17 7 7 4 [24, 9, 7] :=
  @splitRule 26 67108511 7 16 7 7 4 [24, 9, 7] 1664 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c473 (by decide) (by decide) (by decide)) c534

theorem c536 : goal 26 67108575 8 18 7 7 4 [224, 24, 9, 7] :=
  @pairRule 26 67108575 7 17 7 7 4 [224, 24, 9, 7] 6 7 (by decide) rfl c535

theorem c537 : goal 26 67092960 5 12 4 3 4 [288, 224] :=
  @splitRule 26 67092960 5 11 4 3 4 [288, 224] 16448 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p364 (by decide) (by decide) (by decide)) p365

theorem c538 : goal 26 67101152 6 13 4 3 4 [24576, 288, 224] :=
  @pairRule 26 67101152 5 12 4 3 4 [24576, 288, 224] 13 14 (by decide) rfl c537

theorem c539 : goal 26 67101152 6 14 4 3 4 [288, 224] :=
  @splitRule 26 67101152 6 13 4 3 4 [288, 224] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p363 (by decide) (by decide) (by decide)) c538

theorem c540 : goal 26 67097056 5 11 5 4 4 [53248, 288, 224] :=
  @splitRule 26 67097056 5 10 5 4 4 [53248, 288, 224] 69632 (by decide +kernel) p367 p368

theorem c541 : goal 26 67097056 5 12 6 5 4 [288, 224] :=
  @splitRule 26 67097056 5 11 6 5 4 [288, 224] 53248 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p366 (by decide) (by decide) (by decide)) c540

theorem c542 : goal 26 67099104 6 13 6 5 4 [6148, 288, 224] :=
  @pairRule 26 67099104 5 12 6 5 4 [6148, 288, 224] 11 12 (by decide) rfl c541

theorem c543 : goal 26 66992612 6 9 3 2 4 [131200, 917504, 2112, 8196, 6148, 288, 224] :=
  @splitRule 26 66992612 6 8 3 2 4 [131200, 917504, 2112, 8196, 6148, 288, 224] 12288 (by decide +kernel) p372 (expand (k' := 3) (z' := 2) (w' := 4) p373 (by decide) (by decide) (by decide))

theorem c544 : goal 26 66992612 6 10 3 2 4 [917504, 2112, 8196, 6148, 288, 224] :=
  @splitRule 26 66992612 6 9 3 2 4 [917504, 2112, 8196, 6148, 288, 224] 131200 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p371 (by decide) (by decide) (by decide)) c543

theorem c545 : goal 26 66992612 6 11 4 3 4 [2112, 8196, 6148, 288, 224] :=
  @splitRule 26 66992612 6 10 4 3 4 [2112, 8196, 6148, 288, 224] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p370 (by decide) (by decide) (by decide)) c544

theorem c546 : goal 26 66992612 6 12 4 3 4 [8196, 6148, 288, 224] :=
  @splitRule 26 66992612 6 11 4 3 4 [8196, 6148, 288, 224] 2112 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p369 (by decide) (by decide) (by decide)) c545

theorem c547 : goal 26 67104964 5 10 4 3 4 [147456, 114688, 8196, 6148] :=
  @splitRule 26 67104964 5 9 4 3 4 [147456, 114688, 8196, 6148] 36864 (by decide +kernel) p375 (expand (k' := 4) (z' := 3) (w' := 4) p376 (by decide) (by decide) (by decide))

theorem c548 : goal 26 67104996 6 10 4 3 4 [147456, 114688, 8196, 6148, 288, 224] :=
  @pinRule 26 67104996 5 10 4 3 4 [147456, 114688, 8196, 6148, 288, 224] 5 rfl c547

theorem c549 : goal 26 67107300 6 9 4 3 4 [40960, 2304, 147456, 114688, 8196, 6148, 288, 224] :=
  @splitRule 26 67107300 6 8 4 3 4 [40960, 2304, 147456, 114688, 8196, 6148, 288, 224] 131136 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p378 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p379 (by decide) (by decide) (by decide))

theorem c550 : goal 26 67107300 6 10 4 3 4 [2304, 147456, 114688, 8196, 6148, 288, 224] :=
  @splitRule 26 67107300 6 9 4 3 4 [2304, 147456, 114688, 8196, 6148, 288, 224] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p377 (by decide) (by decide) (by decide)) c549

theorem c551 : goal 26 67107300 6 11 4 3 4 [147456, 114688, 8196, 6148, 288, 224] :=
  @splitRule 26 67107300 6 10 4 3 4 [147456, 114688, 8196, 6148, 288, 224] 2304 (by decide +kernel) c548 c550

theorem c552 : goal 26 67107300 6 12 5 4 4 [114688, 8196, 6148, 288, 224] :=
  @splitRule 26 67107300 6 11 5 4 4 [114688, 8196, 6148, 288, 224] 147456 (by decide +kernel) p374 (expand (k' := 5) (z' := 4) (w' := 4) c551 (by decide) (by decide) (by decide))

theorem c553 : goal 26 67107300 6 13 6 5 4 [8196, 6148, 288, 224] :=
  @splitRule 26 67107300 6 12 6 5 4 [8196, 6148, 288, 224] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c546 (by decide) (by decide) (by decide)) c552

theorem c554 : goal 26 67107300 6 14 6 5 4 [6148, 288, 224] :=
  @splitRule 26 67107300 6 13 6 5 4 [6148, 288, 224] 8196 (by decide +kernel) c542 c553

theorem c555 : goal 26 67107300 6 15 7 6 4 [288, 224] :=
  @splitRule 26 67107300 6 14 7 6 4 [288, 224] 6148 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c539 (by decide) (by decide) (by decide)) c554

theorem c556 : goal 26 67107302 7 16 7 6 4 [288, 224, 7] :=
  @pairRule 26 67107302 6 15 7 6 4 [288, 224, 7] 1 2 (by decide) rfl c555

theorem c557 : goal 26 67077541 6 12 3 3 4 [1025, 288, 224, 7] :=
  @splitRule 26 67077541 6 11 3 3 4 [1025, 288, 224, 7] 98304 (by decide +kernel) p381 (expand (k' := 3) (z' := 3) (w' := 4) p382 (by decide) (by decide) (by decide))

theorem c558 : goal 26 67093925 7 13 3 3 4 [49152, 1025, 288, 224, 7] :=
  @pairRule 26 67093925 6 12 3 3 4 [49152, 1025, 288, 224, 7] 14 15 (by decide) rfl c557

theorem c559 : goal 26 67093925 7 14 3 3 4 [1025, 288, 224, 7] :=
  @splitRule 26 67093925 7 13 3 3 4 [1025, 288, 224, 7] 49152 (by decide +kernel) p380 c558

theorem c560 : goal 26 66993573 7 9 2 1 4 [525312, 4224, 264192, 131076, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 66993573 7 8 2 1 4 [525312, 4224, 264192, 131076, 14336, 1025, 288, 224, 7] 8448 (by decide +kernel) p387 p388

theorem c561 : goal 26 66993573 7 10 2 2 4 [4224, 264192, 131076, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 66993573 7 9 2 2 4 [4224, 264192, 131076, 14336, 1025, 288, 224, 7] 525312 (by decide +kernel) p386 (expand (k' := 2) (z' := 2) (w' := 4) c560 (by decide) (by decide) (by decide))

theorem c562 : goal 26 66993573 7 11 3 3 4 [264192, 131076, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 66993573 7 10 3 3 4 [264192, 131076, 14336, 1025, 288, 224, 7] 4224 (by decide +kernel) p385 (expand (k' := 3) (z' := 3) (w' := 4) c561 (by decide) (by decide) (by decide))

theorem c563 : goal 26 66993573 7 12 3 3 4 [131076, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 66993573 7 11 3 3 4 [131076, 14336, 1025, 288, 224, 7] 264192 (by decide +kernel) p384 c562

theorem c564 : goal 26 66993573 7 13 3 3 4 [14336, 1025, 288, 224, 7] :=
  @splitRule 26 66993573 7 12 3 3 4 [14336, 1025, 288, 224, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p383 (by decide) (by decide) (by decide)) c563

theorem c565 : goal 26 66715040 6 10 2 1 4 [526336, 1152, 114688, 14336, 288, 224] :=
  @splitRule 26 66715040 6 9 2 1 4 [526336, 1152, 114688, 14336, 288, 224] 1064960 (by decide +kernel) p391 p392

theorem c566 : goal 26 66715040 6 11 2 1 4 [1152, 114688, 14336, 288, 224] :=
  @splitRule 26 66715040 6 10 2 1 4 [1152, 114688, 14336, 288, 224] 526336 (by decide +kernel) p390 c565

theorem c567 : goal 26 66715040 6 12 2 1 4 [114688, 14336, 288, 224] :=
  @splitRule 26 66715040 6 11 2 1 4 [114688, 14336, 288, 224] 1152 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p389 (by decide) (by decide) (by decide)) c566

theorem c568 : goal 26 66715041 7 12 2 1 4 [114688, 14336, 1025, 288, 224, 7] :=
  @pinRule 26 66715041 6 12 2 1 4 [114688, 14336, 1025, 288, 224, 7] 0 rfl c567

theorem c569 : goal 26 65404325 7 10 2 2 4 [2098176, 393220, 114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 65404325 7 9 2 2 4 [2098176, 393220, 114688, 14336, 1025, 288, 224, 7] 262272 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p394 (by decide) (by decide) (by decide)) p395

theorem c570 : goal 26 65404325 7 11 2 2 4 [393220, 114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 65404325 7 10 2 2 4 [393220, 114688, 14336, 1025, 288, 224, 7] 2098176 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p393 (by decide) (by decide) (by decide)) c569

theorem c571 : goal 26 67101957 5 9 3 3 4 [1703936, 393220, 114688, 1025, 7] :=
  @splitRule 26 67101957 5 8 3 3 4 [1703936, 393220, 114688, 1025, 7] 263168 (by decide +kernel) p396 (expand (k' := 3) (z' := 3) (w' := 4) p397 (by decide) (by decide) (by decide))

theorem c572 : goal 26 67106053 6 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 7] :=
  @pairRule 26 67106053 5 9 3 3 4 [1703936, 393220, 114688, 14336, 1025, 7] 12 13 (by decide) rfl c571

theorem c573 : goal 26 67106085 7 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 288, 224, 7] :=
  @pinRule 26 67106085 6 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 288, 224, 7] 5 rfl c572

theorem c574 : goal 26 67108261 7 9 3 2 4 [20480, 2176, 1703936, 393220, 114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 8 3 2 4 [20480, 2176, 1703936, 393220, 114688, 14336, 1025, 288, 224, 7] 262148 (by decide +kernel) p399 p400

theorem c575 : goal 26 67108261 7 10 3 3 4 [2176, 1703936, 393220, 114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 9 3 3 4 [2176, 1703936, 393220, 114688, 14336, 1025, 288, 224, 7] 20480 (by decide +kernel) p398 (expand (k' := 3) (z' := 3) (w' := 4) c574 (by decide) (by decide) (by decide))

theorem c576 : goal 26 67108261 7 11 3 3 4 [1703936, 393220, 114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 10 3 3 4 [1703936, 393220, 114688, 14336, 1025, 288, 224, 7] 2176 (by decide +kernel) c573 c575

theorem c577 : goal 26 67108261 7 12 4 4 4 [393220, 114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 11 4 4 4 [393220, 114688, 14336, 1025, 288, 224, 7] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c570 (by decide) (by decide) (by decide)) c576

theorem c578 : goal 26 67108261 7 13 5 5 4 [114688, 14336, 1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 12 5 5 4 [114688, 14336, 1025, 288, 224, 7] 393220 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c568 (by decide) (by decide) (by decide)) c577

theorem c579 : goal 26 67108261 7 14 6 6 4 [14336, 1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 13 6 6 4 [14336, 1025, 288, 224, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c564 (by decide) (by decide) (by decide)) c578

theorem c580 : goal 26 67108261 7 15 7 7 4 [1025, 288, 224, 7] :=
  @splitRule 26 67108261 7 14 7 7 4 [1025, 288, 224, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c559 (by decide) (by decide) (by decide)) c579

theorem c581 : goal 26 66848231 6 11 3 3 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 66848231 6 10 3 3 4 [66, 1025, 288, 224, 7] 256 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p402 (by decide) (by decide) (by decide)) p403

theorem c582 : goal 26 66979303 7 12 3 3 4 [393216, 66, 1025, 288, 224, 7] :=
  @pairRule 26 66979303 6 11 3 3 4 [393216, 66, 1025, 288, 224, 7] 17 18 (by decide) rfl c581

theorem c583 : goal 26 66979303 7 13 3 3 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 66979303 7 12 3 3 4 [66, 1025, 288, 224, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p401 (by decide) (by decide) (by decide)) c582

theorem c584 : goal 26 66913767 6 9 3 2 4 [65540, 851968, 66, 1025, 288, 224, 7] :=
  @splitRule 26 66913767 6 8 3 2 4 [65540, 851968, 66, 1025, 288, 224, 7] 384 (by decide +kernel) p406 (expand (k' := 3) (z' := 2) (w' := 4) p407 (by decide) (by decide) (by decide))

theorem c585 : goal 26 66913767 6 10 3 2 4 [851968, 66, 1025, 288, 224, 7] :=
  @splitRule 26 66913767 6 9 3 2 4 [851968, 66, 1025, 288, 224, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p405 (by decide) (by decide) (by decide)) c584

theorem c586 : goal 26 66913767 6 11 4 3 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 66913767 6 10 4 3 4 [66, 1025, 288, 224, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p404 (by decide) (by decide) (by decide)) c585

theorem c587 : goal 26 66946535 7 12 4 3 4 [114688, 66, 1025, 288, 224, 7] :=
  @pairRule 26 66946535 6 11 4 3 4 [114688, 66, 1025, 288, 224, 7] 15 16 (by decide) rfl c586

theorem c588 : goal 26 66979303 6 9 3 2 4 [131076, 917504, 66, 1025, 288, 224, 7] :=
  @splitRule 26 66979303 6 8 3 2 4 [131076, 917504, 66, 1025, 288, 224, 7] 384 (by decide +kernel) p409 (expand (k' := 3) (z' := 2) (w' := 4) p410 (by decide) (by decide) (by decide))

theorem c589 : goal 26 66979303 6 10 3 2 4 [917504, 66, 1025, 288, 224, 7] :=
  @splitRule 26 66979303 6 9 3 2 4 [917504, 66, 1025, 288, 224, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p408 (by decide) (by decide) (by decide)) c588

theorem c590 : goal 26 66979303 6 11 4 3 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 66979303 6 10 4 3 4 [66, 1025, 288, 224, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p404 (by decide) (by decide) (by decide)) c589

theorem c591 : goal 26 66995687 7 11 4 3 4 [147456, 114688, 66, 1025, 288, 224, 7] :=
  @pinRule 26 66995687 6 11 4 3 4 [147456, 114688, 66, 1025, 288, 224, 7] 14 rfl c590

theorem c592 : goal 26 67044839 5 9 4 3 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 67044839 5 8 4 3 4 [66, 1025, 288, 224, 7] 260 (by decide +kernel) p411 (expand (k' := 4) (z' := 3) (w' := 4) p412 (by decide) (by decide) (by decide))

theorem c593 : goal 26 67061223 6 10 4 3 4 [147456, 66, 1025, 288, 224, 7] :=
  @pairRule 26 67061223 5 9 4 3 4 [147456, 66, 1025, 288, 224, 7] 14 17 (by decide) rfl c592

theorem c594 : goal 26 67093991 7 11 4 3 4 [98304, 147456, 114688, 66, 1025, 288, 224, 7] :=
  @pairRule 26 67093991 6 10 4 3 4 [98304, 147456, 114688, 66, 1025, 288, 224, 7] 15 16 (by decide) rfl c593

theorem c595 : goal 26 67093991 7 12 4 3 4 [147456, 114688, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67093991 7 11 4 3 4 [147456, 114688, 66, 1025, 288, 224, 7] 98304 (by decide +kernel) c591 c594

theorem c596 : goal 26 67093991 7 13 4 3 4 [114688, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67093991 7 12 4 3 4 [114688, 66, 1025, 288, 224, 7] 147456 (by decide +kernel) c587 c595

theorem c597 : goal 26 67093991 7 14 5 4 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 67093991 7 13 5 4 4 [66, 1025, 288, 224, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c583 (by decide) (by decide) (by decide)) c596

theorem c598 : goal 26 67044835 6 10 2 2 4 [66560, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67044835 6 9 2 2 4 [66560, 66, 1025, 288, 224, 7] 196608 (by decide +kernel) p414 p415

theorem c599 : goal 26 67044835 6 11 2 2 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 67044835 6 10 2 2 4 [66, 1025, 288, 224, 7] 66560 (by decide +kernel) p413 c598

end HHW.Budget.Joint.TightProof
