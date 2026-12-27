import Budget.SmallEvenChunk05
import Budget.CapStep

namespace HHW.Budget.Nine.EvenSeeds

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated from the seven trees on the n = 3d + 4 line. -/
theorem c0 : goal 16 65535 4 11 6 3 [7] :=
  @splitRule 16 65535 4 10 6 3 [7] 9 (by decide +kernel) (expand (k' := 6) (w' := 3) p4 (by decide) (by decide)) p5

theorem c1 : goal 16 65535 4 12 7 3 [] :=
  @splitRule 16 65535 4 11 7 3 [] 7 (by decide +kernel) (expand (k' := 6) (w' := 3) p3 (by decide) (by decide)) c0

theorem c2 : goal 19 524276 4 11 6 3 [52] :=
  @splitRule 19 524276 4 10 6 3 [52] 68 (by decide +kernel) (expand (k' := 6) (w' := 3) p8 (by decide) (by decide)) p9

theorem c3 : goal 19 524276 4 12 7 3 [] :=
  @splitRule 19 524276 4 11 7 3 [] 52 (by decide +kernel) (expand (k' := 6) (w' := 3) p7 (by decide) (by decide)) c2

theorem c4 : goal 19 524278 5 13 7 3 [7] :=
  @pairRule 19 524278 4 12 7 3 [7] 1 2 (by decide) rfl c3

theorem c5 : goal 19 524269 5 9 4 3 [68, 288, 224, 9, 7] :=
  @splitRule 19 524269 5 8 4 3 [68, 288, 224, 9, 7] 136 (by decide +kernel) (expand (k' := 4) (w' := 3) p13 (by decide) (by decide)) p14

theorem c6 : goal 19 524269 5 10 4 3 [288, 224, 9, 7] :=
  @splitRule 19 524269 5 9 4 3 [288, 224, 9, 7] 68 (by decide +kernel) p12 c5

theorem c7 : goal 19 524269 5 11 4 3 [224, 9, 7] :=
  @splitRule 19 524269 5 10 4 3 [224, 9, 7] 288 (by decide +kernel) p11 c6

theorem c8 : goal 19 524269 5 12 5 3 [9, 7] :=
  @splitRule 19 524269 5 11 5 3 [9, 7] 224 (by decide +kernel) (expand (k' := 4) (w' := 3) p10 (by decide) (by decide)) c7

theorem c9 : goal 19 524287 5 11 5 3 [100, 18, 9, 7] :=
  @splitRule 19 524287 5 10 5 3 [100, 18, 9, 7] 132 (by decide +kernel) (expand (k' := 5) (w' := 3) p16 (by decide) (by decide)) p17

theorem c10 : goal 19 524287 5 12 6 3 [18, 9, 7] :=
  @splitRule 19 524287 5 11 6 3 [18, 9, 7] 100 (by decide +kernel) (expand (k' := 5) (w' := 3) p15 (by decide) (by decide)) c9

theorem c11 : goal 19 524287 5 13 6 3 [9, 7] :=
  @splitRule 19 524287 5 12 6 3 [9, 7] 18 (by decide +kernel) (expand (k' := 6) (w' := 3) c8 (by decide) (by decide)) c10

theorem c12 : goal 19 524287 5 14 7 3 [7] :=
  @splitRule 19 524287 5 13 7 3 [7] 9 (by decide +kernel) c4 (expand (k' := 7) (w' := 3) c11 (by decide) (by decide))

theorem c13 : goal 19 524287 5 15 8 3 [] :=
  @splitRule 19 524287 5 14 8 3 [] 7 (by decide +kernel) (expand (k' := 7) (w' := 3) p6 (by decide) (by decide)) c12

theorem c14 : goal 22 4194208 4 11 6 3 [416] :=
  @splitRule 22 4194208 4 10 6 3 [416] 544 (by decide +kernel) (expand (k' := 6) (w' := 3) p21 (by decide) (by decide)) p22

theorem c15 : goal 22 4194208 4 12 7 3 [] :=
  @splitRule 22 4194208 4 11 7 3 [] 416 (by decide +kernel) (expand (k' := 6) (w' := 3) p20 (by decide) (by decide)) c14

theorem c16 : goal 22 4194224 5 13 7 3 [52] :=
  @pairRule 22 4194224 4 12 7 3 [52] 4 5 (by decide) rfl c15

theorem c17 : goal 22 4194148 5 9 4 3 [544, 2304, 1792, 68, 52] :=
  @splitRule 22 4194148 5 8 4 3 [544, 2304, 1792, 68, 52] 1088 (by decide +kernel) (expand (k' := 4) (w' := 3) p26 (by decide) (by decide)) p27

theorem c18 : goal 22 4194148 5 10 4 3 [2304, 1792, 68, 52] :=
  @splitRule 22 4194148 5 9 4 3 [2304, 1792, 68, 52] 544 (by decide +kernel) p25 c17

theorem c19 : goal 22 4194148 5 11 4 3 [1792, 68, 52] :=
  @splitRule 22 4194148 5 10 4 3 [1792, 68, 52] 2304 (by decide +kernel) p24 c18

theorem c20 : goal 22 4194148 5 12 5 3 [68, 52] :=
  @splitRule 22 4194148 5 11 5 3 [68, 52] 1792 (by decide +kernel) (expand (k' := 4) (w' := 3) p23 (by decide) (by decide)) c19

theorem c21 : goal 22 4194292 5 11 5 3 [800, 144, 68, 52] :=
  @splitRule 22 4194292 5 10 5 3 [800, 144, 68, 52] 1056 (by decide +kernel) (expand (k' := 5) (w' := 3) p29 (by decide) (by decide)) p30

theorem c22 : goal 22 4194292 5 12 6 3 [144, 68, 52] :=
  @splitRule 22 4194292 5 11 6 3 [144, 68, 52] 800 (by decide +kernel) (expand (k' := 5) (w' := 3) p28 (by decide) (by decide)) c21

theorem c23 : goal 22 4194292 5 13 6 3 [68, 52] :=
  @splitRule 22 4194292 5 12 6 3 [68, 52] 144 (by decide +kernel) (expand (k' := 6) (w' := 3) c20 (by decide) (by decide)) c22

theorem c24 : goal 22 4194292 5 14 7 3 [52] :=
  @splitRule 22 4194292 5 13 7 3 [52] 68 (by decide +kernel) c16 (expand (k' := 7) (w' := 3) c23 (by decide) (by decide))

theorem c25 : goal 22 4194292 5 15 8 3 [] :=
  @splitRule 22 4194292 5 14 8 3 [] 52 (by decide +kernel) (expand (k' := 7) (w' := 3) p19 (by decide) (by decide)) c24

theorem c26 : goal 22 4194294 6 16 8 3 [7] :=
  @pairRule 22 4194294 5 15 8 3 [7] 1 2 (by decide) rfl c25

theorem c27 : goal 22 4193933 5 9 4 3 [516, 2176, 1664, 9, 7] :=
  @splitRule 22 4193933 5 8 4 3 [516, 2176, 1664, 9, 7] 1032 (by decide +kernel) (expand (k' := 4) (w' := 3) p35 (by decide) (by decide)) p36

theorem c28 : goal 22 4193933 5 10 4 3 [2176, 1664, 9, 7] :=
  @splitRule 22 4193933 5 9 4 3 [2176, 1664, 9, 7] 516 (by decide +kernel) p34 c27

theorem c29 : goal 22 4193933 5 11 4 3 [1664, 9, 7] :=
  @splitRule 22 4193933 5 10 4 3 [1664, 9, 7] 2176 (by decide +kernel) p33 c28

theorem c30 : goal 22 4193933 5 12 5 3 [9, 7] :=
  @splitRule 22 4193933 5 11 5 3 [9, 7] 1664 (by decide +kernel) (expand (k' := 4) (w' := 3) p32 (by decide) (by decide)) c29

theorem c31 : goal 22 4193997 6 13 5 3 [224, 9, 7] :=
  @pairRule 22 4193997 5 12 5 3 [224, 9, 7] 6 7 (by decide) rfl c30

theorem c32 : goal 22 4193768 5 9 5 3 [8448, 4104, 3080, 288, 224] :=
  @splitRule 22 4193768 5 8 5 3 [8448, 4104, 3080, 288, 224] 1088 (by decide +kernel) (expand (k' := 5) (w' := 3) p40 (by decide) (by decide)) p41

theorem c33 : goal 22 4193768 5 10 5 3 [4104, 3080, 288, 224] :=
  @splitRule 22 4193768 5 9 5 3 [4104, 3080, 288, 224] 8448 (by decide +kernel) (expand (k' := 5) (w' := 3) p39 (by decide) (by decide)) c32

theorem c34 : goal 22 4193768 5 11 5 3 [3080, 288, 224] :=
  @splitRule 22 4193768 5 10 5 3 [3080, 288, 224] 4104 (by decide +kernel) (expand (k' := 5) (w' := 3) p38 (by decide) (by decide)) c33

theorem c35 : goal 22 4193768 5 12 6 3 [288, 224] :=
  @splitRule 22 4193768 5 11 6 3 [288, 224] 3080 (by decide +kernel) (expand (k' := 5) (w' := 3) p37 (by decide) (by decide)) c34

theorem c36 : goal 22 4193769 6 12 6 3 [288, 224, 9, 7] :=
  @pinRule 22 4193769 5 12 6 3 [288, 224, 9, 7] 0 rfl c35

theorem c37 : goal 22 4192973 5 10 4 3 [2240, 516, 9, 7] :=
  @splitRule 22 4192973 5 9 4 3 [2240, 516, 9, 7] 4160 (by decide +kernel) (expand (k' := 4) (w' := 3) p43 (by decide) (by decide)) p44

theorem c38 : goal 22 4192973 5 11 5 3 [516, 9, 7] :=
  @splitRule 22 4192973 5 10 5 3 [516, 9, 7] 2240 (by decide +kernel) (expand (k' := 4) (w' := 3) p42 (by decide) (by decide)) c37

theorem c39 : goal 22 4193005 6 11 5 3 [516, 288, 224, 9, 7] :=
  @pinRule 22 4193005 5 11 5 3 [516, 288, 224, 9, 7] 5 rfl c38

theorem c40 : goal 22 4194285 6 9 4 3 [576, 2056, 1280, 516, 288, 224, 9, 7] :=
  @splitRule 22 4194285 6 8 4 3 [576, 2056, 1280, 516, 288, 224, 9, 7] 3072 (by decide +kernel) p47 p48

theorem c41 : goal 22 4194285 6 10 4 3 [2056, 1280, 516, 288, 224, 9, 7] :=
  @splitRule 22 4194285 6 9 4 3 [2056, 1280, 516, 288, 224, 9, 7] 576 (by decide +kernel) p46 c40

theorem c42 : goal 22 4194285 6 11 4 3 [1280, 516, 288, 224, 9, 7] :=
  @splitRule 22 4194285 6 10 4 3 [1280, 516, 288, 224, 9, 7] 2056 (by decide +kernel) p45 c41

theorem c43 : goal 22 4194285 6 12 5 3 [516, 288, 224, 9, 7] :=
  @splitRule 22 4194285 6 11 5 3 [516, 288, 224, 9, 7] 1280 (by decide +kernel) c39 (expand (k' := 5) (w' := 3) c42 (by decide) (by decide))

theorem c44 : goal 22 4194285 6 13 6 3 [288, 224, 9, 7] :=
  @splitRule 22 4194285 6 12 6 3 [288, 224, 9, 7] 516 (by decide +kernel) c36 (expand (k' := 6) (w' := 3) c43 (by decide) (by decide))

theorem c45 : goal 22 4194285 6 14 6 3 [224, 9, 7] :=
  @splitRule 22 4194285 6 13 6 3 [224, 9, 7] 288 (by decide +kernel) (expand (k' := 6) (w' := 3) c31 (by decide) (by decide)) c44

theorem c46 : goal 22 4194285 6 15 7 3 [9, 7] :=
  @splitRule 22 4194285 6 14 7 3 [9, 7] 224 (by decide +kernel) (expand (k' := 6) (w' := 3) p31 (by decide) (by decide)) c45

theorem c47 : goal 22 4194240 4 11 6 3 [448] :=
  @splitRule 22 4194240 4 10 6 3 [448] 576 (by decide +kernel) (expand (k' := 6) (w' := 3) p49 (by decide) (by decide)) p50

theorem c48 : goal 22 4194240 4 12 7 3 [] :=
  @splitRule 22 4194240 4 11 7 3 [] 448 (by decide +kernel) (expand (k' := 6) (w' := 3) p20 (by decide) (by decide)) c47

theorem c49 : goal 22 4194292 4 10 7 3 [400, 68, 52] :=
  @splitRule 22 4194292 4 9 7 3 [400, 68, 52] 1664 (by decide +kernel) (expand (k' := 6) (w' := 3) p53 (by decide) (by decide)) p54

theorem c50 : goal 22 4194292 4 11 8 3 [68, 52] :=
  @splitRule 22 4194292 4 10 8 3 [68, 52] 400 (by decide +kernel) (expand (k' := 7) (w' := 3) p52 (by decide) (by decide)) c49

theorem c51 : goal 22 4194292 4 12 8 3 [52] :=
  @splitRule 22 4194292 4 11 8 3 [52] 68 (by decide +kernel) (expand (k' := 8) (w' := 3) p51 (by decide) (by decide)) c50

theorem c52 : goal 22 4194292 4 13 9 3 [] :=
  @splitRule 22 4194292 4 12 9 3 [] 52 (by decide +kernel) (expand (k' := 8) (w' := 3) c48 (by decide) (by decide)) c51

theorem c53 : goal 22 4194294 5 14 9 3 [18] :=
  @pairRule 22 4194294 4 13 9 3 [18] 1 4 (by decide) rfl c52

theorem c54 : goal 22 4194295 6 14 9 3 [18, 9, 7] :=
  @pinRule 22 4194295 5 14 9 3 [18, 9, 7] 0 rfl c53

theorem c55 : goal 22 4194071 5 11 3 3 [3584, 257, 18, 7] :=
  @splitRule 22 4194071 5 10 3 3 [3584, 257, 18, 7] 516 (by decide +kernel) (expand (k' := 3) (w' := 3) p57 (by decide) (by decide)) p58

theorem c56 : goal 22 4194071 5 12 4 3 [257, 18, 7] :=
  @splitRule 22 4194071 5 11 4 3 [257, 18, 7] 3584 (by decide +kernel) (expand (k' := 3) (w' := 3) p56 (by decide) (by decide)) c55

theorem c57 : goal 22 4194071 5 13 4 3 [18, 7] :=
  @splitRule 22 4194071 5 12 4 3 [18, 7] 257 (by decide +kernel) p55 c56

theorem c58 : goal 22 4193943 4 11 6 3 [18, 7] :=
  @splitRule 22 4193943 4 10 6 3 [18, 7] 641 (by decide +kernel) (expand (k' := 5) (w' := 3) p59 (by decide) (by decide)) p60

theorem c59 : goal 22 4194007 5 12 6 3 [224, 18, 7] :=
  @pairRule 22 4194007 4 11 6 3 [224, 18, 7] 6 7 (by decide) rfl c58

theorem c60 : goal 22 4194295 5 10 4 3 [896, 80, 288, 224, 18, 7] :=
  @splitRule 22 4194295 5 9 4 3 [896, 80, 288, 224, 18, 7] 129 (by decide +kernel) p63 p64

theorem c61 : goal 22 4194295 5 11 5 3 [80, 288, 224, 18, 7] :=
  @splitRule 22 4194295 5 10 5 3 [80, 288, 224, 18, 7] 896 (by decide +kernel) p62 c60

theorem c62 : goal 22 4194295 5 12 6 3 [288, 224, 18, 7] :=
  @splitRule 22 4194295 5 11 6 3 [288, 224, 18, 7] 80 (by decide +kernel) p61 (expand (k' := 6) (w' := 3) c61 (by decide) (by decide))

theorem c63 : goal 22 4194295 5 13 6 3 [224, 18, 7] :=
  @splitRule 22 4194295 5 12 6 3 [224, 18, 7] 288 (by decide +kernel) c59 c62

theorem c64 : goal 22 4194295 5 14 7 3 [18, 7] :=
  @splitRule 22 4194295 5 13 7 3 [18, 7] 224 (by decide +kernel) (expand (k' := 6) (w' := 3) c57 (by decide) (by decide)) c63

theorem c65 : goal 22 4194303 6 14 7 3 [8, 18, 9, 7] :=
  @pinRule 22 4194303 5 14 7 3 [8, 18, 9, 7] 3 rfl c64

theorem c66 : goal 22 4194303 6 15 9 3 [18, 9, 7] :=
  @splitRule 22 4194303 6 14 9 3 [18, 9, 7] 8 (by decide +kernel) c54 (expand (k' := 9) (w' := 3) c65 (by decide) (by decide))

theorem c67 : goal 22 4194303 6 16 9 3 [9, 7] :=
  @splitRule 22 4194303 6 15 9 3 [9, 7] 18 (by decide +kernel) (expand (k' := 9) (w' := 3) c46 (by decide) (by decide)) c66

theorem c68 : goal 22 4194303 6 17 9 3 [7] :=
  @splitRule 22 4194303 6 16 9 3 [7] 9 (by decide +kernel) (expand (k' := 9) (w' := 3) c26 (by decide) (by decide)) c67

theorem c69 : goal 22 4194303 6 18 10 3 [] :=
  @splitRule 22 4194303 6 17 10 3 [] 7 (by decide +kernel) (expand (k' := 9) (w' := 3) p18 (by decide) (by decide)) c68

theorem c70 : goal 25 33553664 4 11 6 3 [3328] :=
  @splitRule 25 33553664 4 10 6 3 [3328] 4352 (by decide +kernel) (expand (k' := 6) (w' := 3) p69 (by decide) (by decide)) p70

theorem c71 : goal 25 33553664 4 12 7 3 [] :=
  @splitRule 25 33553664 4 11 7 3 [] 3328 (by decide +kernel) (expand (k' := 6) (w' := 3) p68 (by decide) (by decide)) c70

theorem c72 : goal 25 33553792 5 13 7 3 [416] :=
  @pairRule 25 33553792 4 12 7 3 [416] 7 8 (by decide) rfl c71

theorem c73 : goal 25 33553184 5 9 4 3 [4352, 18432, 14336, 544, 416] :=
  @splitRule 25 33553184 5 8 4 3 [4352, 18432, 14336, 544, 416] 8704 (by decide +kernel) (expand (k' := 4) (w' := 3) p74 (by decide) (by decide)) p75

theorem c74 : goal 25 33553184 5 10 4 3 [18432, 14336, 544, 416] :=
  @splitRule 25 33553184 5 9 4 3 [18432, 14336, 544, 416] 4352 (by decide +kernel) p73 c73

theorem c75 : goal 25 33553184 5 11 4 3 [14336, 544, 416] :=
  @splitRule 25 33553184 5 10 4 3 [14336, 544, 416] 18432 (by decide +kernel) p72 c74

theorem c76 : goal 25 33553184 5 12 5 3 [544, 416] :=
  @splitRule 25 33553184 5 11 5 3 [544, 416] 14336 (by decide +kernel) (expand (k' := 4) (w' := 3) p71 (by decide) (by decide)) c75

theorem c77 : goal 25 33554336 5 11 5 3 [6400, 1152, 544, 416] :=
  @splitRule 25 33554336 5 10 5 3 [6400, 1152, 544, 416] 8448 (by decide +kernel) (expand (k' := 5) (w' := 3) p77 (by decide) (by decide)) p78

theorem c78 : goal 25 33554336 5 12 6 3 [1152, 544, 416] :=
  @splitRule 25 33554336 5 11 6 3 [1152, 544, 416] 6400 (by decide +kernel) (expand (k' := 5) (w' := 3) p76 (by decide) (by decide)) c77

theorem c79 : goal 25 33554336 5 13 6 3 [544, 416] :=
  @splitRule 25 33554336 5 12 6 3 [544, 416] 1152 (by decide +kernel) (expand (k' := 6) (w' := 3) c76 (by decide) (by decide)) c78

theorem c80 : goal 25 33554336 5 14 7 3 [416] :=
  @splitRule 25 33554336 5 13 7 3 [416] 544 (by decide +kernel) c72 (expand (k' := 7) (w' := 3) c79 (by decide) (by decide))

theorem c81 : goal 25 33554336 5 15 8 3 [] :=
  @splitRule 25 33554336 5 14 8 3 [] 416 (by decide +kernel) (expand (k' := 7) (w' := 3) p67 (by decide) (by decide)) c80

theorem c82 : goal 25 33554352 6 16 8 3 [52] :=
  @pairRule 25 33554352 5 15 8 3 [52] 4 5 (by decide) rfl c81

theorem c83 : goal 25 33551460 5 9 4 3 [4128, 17408, 13312, 68, 52] :=
  @splitRule 25 33551460 5 8 4 3 [4128, 17408, 13312, 68, 52] 8256 (by decide +kernel) (expand (k' := 4) (w' := 3) p83 (by decide) (by decide)) p84

theorem c84 : goal 25 33551460 5 10 4 3 [17408, 13312, 68, 52] :=
  @splitRule 25 33551460 5 9 4 3 [17408, 13312, 68, 52] 4128 (by decide +kernel) p82 c83

theorem c85 : goal 25 33551460 5 11 4 3 [13312, 68, 52] :=
  @splitRule 25 33551460 5 10 4 3 [13312, 68, 52] 17408 (by decide +kernel) p81 c84

theorem c86 : goal 25 33551460 5 12 5 3 [68, 52] :=
  @splitRule 25 33551460 5 11 5 3 [68, 52] 13312 (by decide +kernel) (expand (k' := 4) (w' := 3) p80 (by decide) (by decide)) c85

theorem c87 : goal 25 33551972 6 13 5 3 [1792, 68, 52] :=
  @pairRule 25 33551972 5 12 5 3 [1792, 68, 52] 9 10 (by decide) rfl c86

theorem c88 : goal 25 33550144 5 9 5 3 [67584, 32832, 24640, 2304, 1792] :=
  @splitRule 25 33550144 5 8 5 3 [67584, 32832, 24640, 2304, 1792] 8704 (by decide +kernel) (expand (k' := 5) (w' := 3) p88 (by decide) (by decide)) p89

theorem c89 : goal 25 33550144 5 10 5 3 [32832, 24640, 2304, 1792] :=
  @splitRule 25 33550144 5 9 5 3 [32832, 24640, 2304, 1792] 67584 (by decide +kernel) (expand (k' := 5) (w' := 3) p87 (by decide) (by decide)) c88

theorem c90 : goal 25 33550144 5 11 5 3 [24640, 2304, 1792] :=
  @splitRule 25 33550144 5 10 5 3 [24640, 2304, 1792] 32832 (by decide +kernel) (expand (k' := 5) (w' := 3) p86 (by decide) (by decide)) c89

theorem c91 : goal 25 33550144 5 12 6 3 [2304, 1792] :=
  @splitRule 25 33550144 5 11 6 3 [2304, 1792] 24640 (by decide +kernel) (expand (k' := 5) (w' := 3) p85 (by decide) (by decide)) c90

theorem c92 : goal 25 33550148 6 12 6 3 [2304, 1792, 68, 52] :=
  @pinRule 25 33550148 5 12 6 3 [2304, 1792, 68, 52] 2 rfl c91

theorem c93 : goal 25 33543780 5 10 4 3 [17920, 4128, 68, 52] :=
  @splitRule 25 33543780 5 9 4 3 [17920, 4128, 68, 52] 33280 (by decide +kernel) (expand (k' := 4) (w' := 3) p91 (by decide) (by decide)) p92

theorem c94 : goal 25 33543780 5 11 5 3 [4128, 68, 52] :=
  @splitRule 25 33543780 5 10 5 3 [4128, 68, 52] 17920 (by decide +kernel) (expand (k' := 4) (w' := 3) p90 (by decide) (by decide)) c93

theorem c95 : goal 25 33544036 6 11 5 3 [4128, 2304, 1792, 68, 52] :=
  @pinRule 25 33544036 5 11 5 3 [4128, 2304, 1792, 68, 52] 8 rfl c94

theorem c96 : goal 25 33554276 6 9 4 3 [4608, 16448, 10240, 4128, 2304, 1792, 68, 52] :=
  @splitRule 25 33554276 6 8 4 3 [4608, 16448, 10240, 4128, 2304, 1792, 68, 52] 24576 (by decide +kernel) p95 p96

theorem c97 : goal 25 33554276 6 10 4 3 [16448, 10240, 4128, 2304, 1792, 68, 52] :=
  @splitRule 25 33554276 6 9 4 3 [16448, 10240, 4128, 2304, 1792, 68, 52] 4608 (by decide +kernel) p94 c96

theorem c98 : goal 25 33554276 6 11 4 3 [10240, 4128, 2304, 1792, 68, 52] :=
  @splitRule 25 33554276 6 10 4 3 [10240, 4128, 2304, 1792, 68, 52] 16448 (by decide +kernel) p93 c97

theorem c99 : goal 25 33554276 6 12 5 3 [4128, 2304, 1792, 68, 52] :=
  @splitRule 25 33554276 6 11 5 3 [4128, 2304, 1792, 68, 52] 10240 (by decide +kernel) c95 (expand (k' := 5) (w' := 3) c98 (by decide) (by decide))

theorem c100 : goal 25 33554276 6 13 6 3 [2304, 1792, 68, 52] :=
  @splitRule 25 33554276 6 12 6 3 [2304, 1792, 68, 52] 4128 (by decide +kernel) c92 (expand (k' := 6) (w' := 3) c99 (by decide) (by decide))

theorem c101 : goal 25 33554276 6 14 6 3 [1792, 68, 52] :=
  @splitRule 25 33554276 6 13 6 3 [1792, 68, 52] 2304 (by decide +kernel) (expand (k' := 6) (w' := 3) c87 (by decide) (by decide)) c100

theorem c102 : goal 25 33554276 6 15 7 3 [68, 52] :=
  @splitRule 25 33554276 6 14 7 3 [68, 52] 1792 (by decide +kernel) (expand (k' := 6) (w' := 3) p79 (by decide) (by decide)) c101

theorem c103 : goal 25 33553920 4 11 6 3 [3584] :=
  @splitRule 25 33553920 4 10 6 3 [3584] 4608 (by decide +kernel) (expand (k' := 6) (w' := 3) p97 (by decide) (by decide)) p98

theorem c104 : goal 25 33553920 4 12 7 3 [] :=
  @splitRule 25 33553920 4 11 7 3 [] 3584 (by decide +kernel) (expand (k' := 6) (w' := 3) p68 (by decide) (by decide)) c103

theorem c105 : goal 25 33554336 4 10 7 3 [3200, 544, 416] :=
  @splitRule 25 33554336 4 9 7 3 [3200, 544, 416] 13312 (by decide +kernel) (expand (k' := 6) (w' := 3) p101 (by decide) (by decide)) p102

theorem c106 : goal 25 33554336 4 11 8 3 [544, 416] :=
  @splitRule 25 33554336 4 10 8 3 [544, 416] 3200 (by decide +kernel) (expand (k' := 7) (w' := 3) p100 (by decide) (by decide)) c105

theorem c107 : goal 25 33554336 4 12 8 3 [416] :=
  @splitRule 25 33554336 4 11 8 3 [416] 544 (by decide +kernel) (expand (k' := 8) (w' := 3) p99 (by decide) (by decide)) c106

theorem c108 : goal 25 33554336 4 13 9 3 [] :=
  @splitRule 25 33554336 4 12 9 3 [] 416 (by decide +kernel) (expand (k' := 8) (w' := 3) c104 (by decide) (by decide)) c107

theorem c109 : goal 25 33554352 5 14 9 3 [144] :=
  @pairRule 25 33554352 4 13 9 3 [144] 4 7 (by decide) rfl c108

theorem c110 : goal 25 33554356 6 14 9 3 [144, 68, 52] :=
  @pinRule 25 33554356 5 14 9 3 [144, 68, 52] 2 rfl c109

theorem c111 : goal 25 33552564 5 11 3 3 [28672, 2052, 144, 52] :=
  @splitRule 25 33552564 5 10 3 3 [28672, 2052, 144, 52] 4128 (by decide +kernel) (expand (k' := 3) (w' := 3) p105 (by decide) (by decide)) p106

theorem c112 : goal 25 33552564 5 12 4 3 [2052, 144, 52] :=
  @splitRule 25 33552564 5 11 4 3 [2052, 144, 52] 28672 (by decide +kernel) (expand (k' := 3) (w' := 3) p104 (by decide) (by decide)) c111

theorem c113 : goal 25 33552564 5 13 4 3 [144, 52] :=
  @splitRule 25 33552564 5 12 4 3 [144, 52] 2052 (by decide +kernel) p103 c112

theorem c114 : goal 25 33551540 4 11 6 3 [144, 52] :=
  @splitRule 25 33551540 4 10 6 3 [144, 52] 5124 (by decide +kernel) (expand (k' := 5) (w' := 3) p107 (by decide) (by decide)) p108

theorem c115 : goal 25 33552052 5 12 6 3 [1792, 144, 52] :=
  @pairRule 25 33552052 4 11 6 3 [1792, 144, 52] 9 10 (by decide) rfl c114

theorem c116 : goal 25 33554356 5 10 4 3 [7168, 640, 2304, 1792, 144, 52] :=
  @splitRule 25 33554356 5 9 4 3 [7168, 640, 2304, 1792, 144, 52] 1028 (by decide +kernel) p111 p112

theorem c117 : goal 25 33554356 5 11 5 3 [640, 2304, 1792, 144, 52] :=
  @splitRule 25 33554356 5 10 5 3 [640, 2304, 1792, 144, 52] 7168 (by decide +kernel) p110 c116

theorem c118 : goal 25 33554356 5 12 6 3 [2304, 1792, 144, 52] :=
  @splitRule 25 33554356 5 11 6 3 [2304, 1792, 144, 52] 640 (by decide +kernel) p109 (expand (k' := 6) (w' := 3) c117 (by decide) (by decide))

theorem c119 : goal 25 33554356 5 13 6 3 [1792, 144, 52] :=
  @splitRule 25 33554356 5 12 6 3 [1792, 144, 52] 2304 (by decide +kernel) c115 c118

theorem c120 : goal 25 33554356 5 14 7 3 [144, 52] :=
  @splitRule 25 33554356 5 13 7 3 [144, 52] 1792 (by decide +kernel) (expand (k' := 6) (w' := 3) c113 (by decide) (by decide)) c119

theorem c121 : goal 25 33554420 6 14 7 3 [64, 144, 68, 52] :=
  @pinRule 25 33554420 5 14 7 3 [64, 144, 68, 52] 6 rfl c120

theorem c122 : goal 25 33554420 6 15 9 3 [144, 68, 52] :=
  @splitRule 25 33554420 6 14 9 3 [144, 68, 52] 64 (by decide +kernel) c110 (expand (k' := 9) (w' := 3) c121 (by decide) (by decide))

theorem c123 : goal 25 33554420 6 16 9 3 [68, 52] :=
  @splitRule 25 33554420 6 15 9 3 [68, 52] 144 (by decide +kernel) (expand (k' := 9) (w' := 3) c102 (by decide) (by decide)) c122

theorem c124 : goal 25 33554420 6 17 9 3 [52] :=
  @splitRule 25 33554420 6 16 9 3 [52] 68 (by decide +kernel) (expand (k' := 9) (w' := 3) c82 (by decide) (by decide)) c123

theorem c125 : goal 25 33554420 6 18 10 3 [] :=
  @splitRule 25 33554420 6 17 10 3 [] 52 (by decide +kernel) (expand (k' := 9) (w' := 3) p66 (by decide) (by decide)) c124

theorem c126 : goal 25 33554422 7 19 10 3 [7] :=
  @pairRule 25 33554422 6 18 10 3 [7] 1 2 (by decide) rfl c125

theorem c127 : goal 25 33553421 5 11 5 3 [7168, 12, 9, 7] :=
  @splitRule 25 33553421 5 10 5 3 [7168, 12, 9, 7] 9216 (by decide +kernel) (expand (k' := 5) (w' := 3) p117 (by decide) (by decide)) p118

theorem c128 : goal 25 33553421 5 12 6 3 [12, 9, 7] :=
  @splitRule 25 33553421 5 11 6 3 [12, 9, 7] 7168 (by decide +kernel) (expand (k' := 5) (w' := 3) p116 (by decide) (by decide)) c127

theorem c129 : goal 25 33553421 5 13 6 3 [9, 7] :=
  @splitRule 25 33553421 5 12 6 3 [9, 7] 12 (by decide +kernel) (expand (k' := 6) (w' := 3) p115 (by decide) (by decide)) c128

theorem c130 : goal 25 33553933 6 14 6 3 [1536, 9, 7] :=
  @pairRule 25 33553933 5 13 6 3 [1536, 9, 7] 9 10 (by decide) rfl c129

theorem c131 : goal 25 33553933 6 15 6 3 [9, 7] :=
  @splitRule 25 33553933 6 14 6 3 [9, 7] 1536 (by decide +kernel) (expand (k' := 6) (w' := 3) p114 (by decide) (by decide)) c130

theorem c132 : goal 25 33554189 7 16 6 3 [768, 9, 7] :=
  @pairRule 25 33554189 6 15 6 3 [768, 9, 7] 8 9 (by decide) rfl c131

theorem c133 : goal 25 33554189 7 17 6 3 [9, 7] :=
  @splitRule 25 33554189 7 16 6 3 [9, 7] 768 (by decide +kernel) (expand (k' := 6) (w' := 3) p113 (by decide) (by decide)) c132

theorem c134 : goal 25 33551373 5 9 4 3 [4100, 17408, 13312, 9, 7] :=
  @splitRule 25 33551373 5 8 4 3 [4100, 17408, 13312, 9, 7] 8200 (by decide +kernel) (expand (k' := 4) (w' := 3) p122 (by decide) (by decide)) p123

theorem c135 : goal 25 33551373 5 10 4 3 [17408, 13312, 9, 7] :=
  @splitRule 25 33551373 5 9 4 3 [17408, 13312, 9, 7] 4100 (by decide +kernel) p121 c134

theorem c136 : goal 25 33551373 5 11 4 3 [13312, 9, 7] :=
  @splitRule 25 33551373 5 10 4 3 [13312, 9, 7] 17408 (by decide +kernel) p120 c135

theorem c137 : goal 25 33551373 5 12 5 3 [9, 7] :=
  @splitRule 25 33551373 5 11 5 3 [9, 7] 13312 (by decide +kernel) (expand (k' := 4) (w' := 3) p119 (by decide) (by decide)) c136

theorem c138 : goal 25 33551885 6 13 5 3 [1664, 9, 7] :=
  @pairRule 25 33551885 5 12 5 3 [1664, 9, 7] 9 10 (by decide) rfl c137

theorem c139 : goal 25 33549960 5 9 5 3 [67584, 32776, 24584, 2176, 1664] :=
  @splitRule 25 33549960 5 8 5 3 [67584, 32776, 24584, 2176, 1664] 8704 (by decide +kernel) (expand (k' := 5) (w' := 3) p127 (by decide) (by decide)) p128

theorem c140 : goal 25 33549960 5 10 5 3 [32776, 24584, 2176, 1664] :=
  @splitRule 25 33549960 5 9 5 3 [32776, 24584, 2176, 1664] 67584 (by decide +kernel) (expand (k' := 5) (w' := 3) p126 (by decide) (by decide)) c139

theorem c141 : goal 25 33549960 5 11 5 3 [24584, 2176, 1664] :=
  @splitRule 25 33549960 5 10 5 3 [24584, 2176, 1664] 32776 (by decide +kernel) (expand (k' := 5) (w' := 3) p125 (by decide) (by decide)) c140

theorem c142 : goal 25 33549960 5 12 6 3 [2176, 1664] :=
  @splitRule 25 33549960 5 11 6 3 [2176, 1664] 24584 (by decide +kernel) (expand (k' := 5) (w' := 3) p124 (by decide) (by decide)) c141

theorem c143 : goal 25 33549961 6 12 6 3 [2176, 1664, 9, 7] :=
  @pinRule 25 33549961 5 12 6 3 [2176, 1664, 9, 7] 0 rfl c142

theorem c144 : goal 25 33543693 5 10 4 3 [17920, 4100, 9, 7] :=
  @splitRule 25 33543693 5 9 4 3 [17920, 4100, 9, 7] 33280 (by decide +kernel) (expand (k' := 4) (w' := 3) p130 (by decide) (by decide)) p131

theorem c145 : goal 25 33543693 5 11 5 3 [4100, 9, 7] :=
  @splitRule 25 33543693 5 10 5 3 [4100, 9, 7] 17920 (by decide +kernel) (expand (k' := 4) (w' := 3) p129 (by decide) (by decide)) c144

theorem c146 : goal 25 33543821 6 11 5 3 [4100, 2176, 1664, 9, 7] :=
  @pinRule 25 33543821 5 11 5 3 [4100, 2176, 1664, 9, 7] 7 rfl c145

theorem c147 : goal 25 33554061 6 9 4 3 [4608, 16392, 10240, 4100, 2176, 1664, 9, 7] :=
  @splitRule 25 33554061 6 8 4 3 [4608, 16392, 10240, 4100, 2176, 1664, 9, 7] 24576 (by decide +kernel) p134 p135

theorem c148 : goal 25 33554061 6 10 4 3 [16392, 10240, 4100, 2176, 1664, 9, 7] :=
  @splitRule 25 33554061 6 9 4 3 [16392, 10240, 4100, 2176, 1664, 9, 7] 4608 (by decide +kernel) p133 c147

theorem c149 : goal 25 33554061 6 11 4 3 [10240, 4100, 2176, 1664, 9, 7] :=
  @splitRule 25 33554061 6 10 4 3 [10240, 4100, 2176, 1664, 9, 7] 16392 (by decide +kernel) p132 c148

theorem c150 : goal 25 33554061 6 12 5 3 [4100, 2176, 1664, 9, 7] :=
  @splitRule 25 33554061 6 11 5 3 [4100, 2176, 1664, 9, 7] 10240 (by decide +kernel) c146 (expand (k' := 5) (w' := 3) c149 (by decide) (by decide))

theorem c151 : goal 25 33554061 6 13 6 3 [2176, 1664, 9, 7] :=
  @splitRule 25 33554061 6 12 6 3 [2176, 1664, 9, 7] 4100 (by decide +kernel) c143 (expand (k' := 6) (w' := 3) c150 (by decide) (by decide))

theorem c152 : goal 25 33554061 6 14 6 3 [1664, 9, 7] :=
  @splitRule 25 33554061 6 13 6 3 [1664, 9, 7] 2176 (by decide +kernel) (expand (k' := 6) (w' := 3) c138 (by decide) (by decide)) c151

theorem c153 : goal 25 33554061 6 15 7 3 [9, 7] :=
  @splitRule 25 33554061 6 14 7 3 [9, 7] 1664 (by decide +kernel) (expand (k' := 6) (w' := 3) p114 (by decide) (by decide)) c152

theorem c154 : goal 25 33554125 7 16 7 3 [224, 9, 7] :=
  @pairRule 25 33554125 6 15 7 3 [224, 9, 7] 6 7 (by decide) rfl c153

theorem c155 : goal 25 33546720 5 12 4 3 [288, 224] :=
  @splitRule 25 33546720 5 11 4 3 [288, 224] 8256 (by decide +kernel) (expand (k' := 4) (w' := 3) p137 (by decide) (by decide)) p138

theorem c156 : goal 25 33550816 6 13 4 3 [12288, 288, 224] :=
  @pairRule 25 33550816 5 12 4 3 [12288, 288, 224] 12 13 (by decide) rfl c155

theorem c157 : goal 25 33550816 6 14 4 3 [288, 224] :=
  @splitRule 25 33550816 6 13 4 3 [288, 224] 12288 (by decide +kernel) (expand (k' := 4) (w' := 3) p136 (by decide) (by decide)) c156

theorem c158 : goal 25 33548768 5 9 5 3 [65792, 34816, 26624, 288, 224] :=
  @splitRule 25 33548768 5 8 5 3 [65792, 34816, 26624, 288, 224] 8256 (by decide +kernel) (expand (k' := 5) (w' := 3) p142 (by decide) (by decide)) p143

theorem c159 : goal 25 33548768 5 10 5 3 [34816, 26624, 288, 224] :=
  @splitRule 25 33548768 5 9 5 3 [34816, 26624, 288, 224] 65792 (by decide +kernel) (expand (k' := 5) (w' := 3) p141 (by decide) (by decide)) c158

theorem c160 : goal 25 33548768 5 11 5 3 [26624, 288, 224] :=
  @splitRule 25 33548768 5 10 5 3 [26624, 288, 224] 34816 (by decide +kernel) (expand (k' := 5) (w' := 3) p140 (by decide) (by decide)) c159

theorem c161 : goal 25 33548768 5 12 6 3 [288, 224] :=
  @splitRule 25 33548768 5 11 6 3 [288, 224] 26624 (by decide +kernel) (expand (k' := 5) (w' := 3) p139 (by decide) (by decide)) c160

theorem c162 : goal 25 33549792 6 13 6 3 [3080, 288, 224] :=
  @pairRule 25 33549792 5 12 6 3 [3080, 288, 224] 10 11 (by decide) rfl c161

theorem c163 : goal 25 33496552 6 8 2 3 [6144, 65664, 458752, 1088, 4104, 3080, 288, 224] :=
  @splitRule 25 33496552 6 7 2 3 [6144, 65664, 458752, 1088, 4104, 3080, 288, 224] 524544 (by decide +kernel) p148 p149

theorem c164 : goal 25 33496552 6 9 3 3 [65664, 458752, 1088, 4104, 3080, 288, 224] :=
  @splitRule 25 33496552 6 8 3 3 [65664, 458752, 1088, 4104, 3080, 288, 224] 6144 (by decide +kernel) p147 (expand (k' := 3) (w' := 3) c163 (by decide) (by decide))

theorem c165 : goal 25 33496552 6 10 4 3 [458752, 1088, 4104, 3080, 288, 224] :=
  @splitRule 25 33496552 6 9 4 3 [458752, 1088, 4104, 3080, 288, 224] 65664 (by decide +kernel) p146 (expand (k' := 4) (w' := 3) c164 (by decide) (by decide))

theorem c166 : goal 25 33496552 6 11 5 3 [1088, 4104, 3080, 288, 224] :=
  @splitRule 25 33496552 6 10 5 3 [1088, 4104, 3080, 288, 224] 458752 (by decide +kernel) (expand (k' := 4) (w' := 3) p145 (by decide) (by decide)) c165

theorem c167 : goal 25 33496552 6 12 5 3 [4104, 3080, 288, 224] :=
  @splitRule 25 33496552 6 11 5 3 [4104, 3080, 288, 224] 1088 (by decide +kernel) (expand (k' := 5) (w' := 3) p144 (by decide) (by decide)) c166

theorem c168 : goal 25 33463784 5 9 5 3 [33024, 4104, 3080, 288, 224] :=
  @splitRule 25 33463784 5 8 5 3 [33024, 4104, 3080, 288, 224] 1088 (by decide +kernel) (expand (k' := 5) (w' := 3) p151 (by decide) (by decide)) p152

theorem c169 : goal 25 33463784 5 10 5 3 [4104, 3080, 288, 224] :=
  @splitRule 25 33463784 5 9 5 3 [4104, 3080, 288, 224] 33024 (by decide +kernel) (expand (k' := 5) (w' := 3) p150 (by decide) (by decide)) c168

theorem c170 : goal 25 33480168 6 11 5 3 [57344, 4104, 3080, 288, 224] :=
  @pairRule 25 33480168 5 10 5 3 [57344, 4104, 3080, 288, 224] 14 15 (by decide) rfl c169

theorem c171 : goal 25 33552584 5 9 4 3 [18432, 73728, 57344, 4104, 3080] :=
  @splitRule 25 33552584 5 8 4 3 [18432, 73728, 57344, 4104, 3080] 36864 (by decide +kernel) (expand (k' := 4) (w' := 3) p154 (by decide) (by decide)) p155

theorem c172 : goal 25 33552584 5 10 4 3 [73728, 57344, 4104, 3080] :=
  @splitRule 25 33552584 5 9 4 3 [73728, 57344, 4104, 3080] 18432 (by decide +kernel) p153 c171

theorem c173 : goal 25 33552616 6 10 4 3 [73728, 57344, 4104, 3080, 288, 224] :=
  @pinRule 25 33552616 5 10 4 3 [73728, 57344, 4104, 3080, 288, 224] 5 rfl c172

theorem c174 : goal 25 33553896 6 9 5 3 [20480, 1280, 73728, 57344, 4104, 3080, 288, 224] :=
  @splitRule 25 33553896 6 8 5 3 [20480, 1280, 73728, 57344, 4104, 3080, 288, 224] 131080 (by decide +kernel) p157 (expand (k' := 5) (w' := 3) p158 (by decide) (by decide))

theorem c175 : goal 25 33553896 6 10 5 3 [1280, 73728, 57344, 4104, 3080, 288, 224] :=
  @splitRule 25 33553896 6 9 5 3 [1280, 73728, 57344, 4104, 3080, 288, 224] 20480 (by decide +kernel) (expand (k' := 5) (w' := 3) p156 (by decide) (by decide)) c174

theorem c176 : goal 25 33553896 6 11 5 3 [73728, 57344, 4104, 3080, 288, 224] :=
  @splitRule 25 33553896 6 10 5 3 [73728, 57344, 4104, 3080, 288, 224] 1280 (by decide +kernel) (expand (k' := 5) (w' := 3) c173 (by decide) (by decide)) c175

theorem c177 : goal 25 33553896 6 12 5 3 [57344, 4104, 3080, 288, 224] :=
  @splitRule 25 33553896 6 11 5 3 [57344, 4104, 3080, 288, 224] 73728 (by decide +kernel) c170 c176

theorem c178 : goal 25 33553896 6 13 6 3 [4104, 3080, 288, 224] :=
  @splitRule 25 33553896 6 12 6 3 [4104, 3080, 288, 224] 57344 (by decide +kernel) c167 c177

theorem c179 : goal 25 33553896 6 14 6 3 [3080, 288, 224] :=
  @splitRule 25 33553896 6 13 6 3 [3080, 288, 224] 4104 (by decide +kernel) c162 c178

theorem c180 : goal 25 33553896 6 15 7 3 [288, 224] :=
  @splitRule 25 33553896 6 14 7 3 [288, 224] 3080 (by decide +kernel) (expand (k' := 6) (w' := 3) c157 (by decide) (by decide)) c179

theorem c181 : goal 25 33553897 7 15 7 3 [288, 224, 9, 7] :=
  @pinRule 25 33553897 6 15 7 3 [288, 224, 9, 7] 0 rfl c180

theorem c182 : goal 25 33538989 7 10 4 3 [294912, 229376, 16512, 516, 288, 224, 9, 7] :=
  @splitRule 25 33538989 7 9 4 3 [294912, 229376, 16512, 516, 288, 224, 9, 7] 1638400 (by decide +kernel) (expand (k' := 3) (w' := 3) p162 (by decide) (by decide)) p163

theorem c183 : goal 25 33538989 7 11 4 3 [229376, 16512, 516, 288, 224, 9, 7] :=
  @splitRule 25 33538989 7 10 4 3 [229376, 16512, 516, 288, 224, 9, 7] 294912 (by decide +kernel) (expand (k' := 4) (w' := 3) p161 (by decide) (by decide)) c182

theorem c184 : goal 25 33538989 7 12 5 3 [16512, 516, 288, 224, 9, 7] :=
  @splitRule 25 33538989 7 11 5 3 [16512, 516, 288, 224, 9, 7] 229376 (by decide +kernel) (expand (k' := 4) (w' := 3) p160 (by decide) (by decide)) c183

theorem c185 : goal 25 33538989 7 13 5 3 [516, 288, 224, 9, 7] :=
  @splitRule 25 33538989 7 12 5 3 [516, 288, 224, 9, 7] 16512 (by decide +kernel) (expand (k' := 5) (w' := 3) p159 (by decide) (by decide)) c184

theorem c186 : goal 25 33546893 5 10 4 3 [24704, 516, 9, 7] :=
  @splitRule 25 33546893 5 9 4 3 [24704, 516, 9, 7] 32896 (by decide +kernel) (expand (k' := 4) (w' := 3) p165 (by decide) (by decide)) p166

theorem c187 : goal 25 33546893 5 11 5 3 [516, 9, 7] :=
  @splitRule 25 33546893 5 10 5 3 [516, 9, 7] 24704 (by decide +kernel) (expand (k' := 4) (w' := 3) p164 (by decide) (by decide)) c186

theorem c188 : goal 25 33546957 6 12 5 3 [8256, 516, 9, 7] :=
  @pairRule 25 33546957 5 11 5 3 [8256, 516, 9, 7] 6 13 (by decide) rfl c187

theorem c189 : goal 25 33546989 7 12 5 3 [8256, 516, 288, 224, 9, 7] :=
  @pinRule 25 33546989 6 12 5 3 [8256, 516, 288, 224, 9, 7] 5 rfl c188

theorem c190 : goal 25 33546989 6 12 5 3 [8256, 516, 224, 9, 7] :=
  @splitRule 25 33546989 6 11 5 3 [8256, 516, 224, 9, 7] 160 (by decide +kernel) (expand (k' := 5) (w' := 3) p167 (by decide) (by decide)) p168

theorem c191 : goal 25 33547245 7 12 5 3 [256, 8256, 516, 288, 224, 9, 7] :=
  @pinRule 25 33547245 6 12 5 3 [256, 8256, 516, 288, 224, 9, 7] 8 rfl c190

theorem c192 : goal 25 33547245 7 13 5 3 [8256, 516, 288, 224, 9, 7] :=
  @splitRule 25 33547245 7 12 5 3 [8256, 516, 288, 224, 9, 7] 256 (by decide +kernel) c189 c191

theorem c193 : goal 25 33547245 7 14 5 3 [516, 288, 224, 9, 7] :=
  @splitRule 25 33547245 7 13 5 3 [516, 288, 224, 9, 7] 8256 (by decide +kernel) c185 c192

theorem c194 : goal 25 33538765 5 10 4 3 [16576, 516, 9, 7] :=
  @splitRule 25 33538765 5 9 4 3 [16576, 516, 9, 7] 32832 (by decide +kernel) (expand (k' := 4) (w' := 3) p169 (by decide) (by decide)) p170

theorem c195 : goal 25 33538765 5 11 5 3 [516, 9, 7] :=
  @splitRule 25 33538765 5 10 5 3 [516, 9, 7] 16576 (by decide +kernel) (expand (k' := 4) (w' := 3) p164 (by decide) (by decide)) c194

theorem c196 : goal 25 33538797 6 11 5 3 [516, 288, 224, 9, 7] :=
  @pinRule 25 33538797 5 11 5 3 [516, 288, 224, 9, 7] 5 rfl c195

theorem c197 : goal 25 33543149 6 9 4 3 [576, 16392, 4352, 516, 288, 224, 9, 7] :=
  @splitRule 25 33543149 6 8 4 3 [576, 16392, 4352, 516, 288, 224, 9, 7] 20480 (by decide +kernel) p173 p174

theorem c198 : goal 25 33543149 6 10 4 3 [16392, 4352, 516, 288, 224, 9, 7] :=
  @splitRule 25 33543149 6 9 4 3 [16392, 4352, 516, 288, 224, 9, 7] 576 (by decide +kernel) p172 c197

theorem c199 : goal 25 33543149 6 11 4 3 [4352, 516, 288, 224, 9, 7] :=
  @splitRule 25 33543149 6 10 4 3 [4352, 516, 288, 224, 9, 7] 16392 (by decide +kernel) p171 c198

theorem c200 : goal 25 33543149 6 12 5 3 [516, 288, 224, 9, 7] :=
  @splitRule 25 33543149 6 11 5 3 [516, 288, 224, 9, 7] 4352 (by decide +kernel) c196 (expand (k' := 5) (w' := 3) c199 (by decide) (by decide))

theorem c201 : goal 25 33545197 7 13 5 3 [7168, 516, 288, 224, 9, 7] :=
  @pairRule 25 33545197 6 12 5 3 [7168, 516, 288, 224, 9, 7] 11 12 (by decide) rfl c200

theorem c202 : goal 25 33552077 6 10 5 3 [12416, 72, 9216, 7168, 516, 9, 7] :=
  @splitRule 25 33552077 6 9 5 3 [12416, 72, 9216, 7168, 516, 9, 7] 4096 (by decide +kernel) p177 p178

theorem c203 : goal 25 33552077 6 11 6 3 [72, 9216, 7168, 516, 9, 7] :=
  @splitRule 25 33552077 6 10 6 3 [72, 9216, 7168, 516, 9, 7] 12416 (by decide +kernel) (expand (k' := 5) (w' := 3) p176 (by decide) (by decide)) c202

theorem c204 : goal 25 33552077 6 12 6 3 [9216, 7168, 516, 9, 7] :=
  @splitRule 25 33552077 6 11 6 3 [9216, 7168, 516, 9, 7] 72 (by decide +kernel) p175 c203

theorem c205 : goal 25 33552109 7 12 6 3 [9216, 7168, 516, 288, 224, 9, 7] :=
  @pinRule 25 33552109 6 12 6 3 [9216, 7168, 516, 288, 224, 9, 7] 5 rfl c204

theorem c206 : goal 25 33535725 6 10 5 3 [4104, 9216, 7168, 516, 224, 9, 7] :=
  @splitRule 25 33535725 6 9 5 3 [4104, 9216, 7168, 516, 224, 9, 7] 513 (by decide +kernel) p180 p181

theorem c207 : goal 25 33535981 7 10 5 3 [4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] :=
  @pinRule 25 33535981 6 10 5 3 [4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] 8 rfl c206

theorem c208 : goal 25 33554413 7 9 6 3 [4352, 18432, 4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 8 6 3 [4352, 18432, 4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] 106496 (by decide +kernel) (expand (k' := 5) (w' := 3) p183 (by decide) (by decide)) p184

theorem c209 : goal 25 33554413 7 10 6 3 [18432, 4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 9 6 3 [18432, 4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] 4352 (by decide +kernel) (expand (k' := 6) (w' := 3) p182 (by decide) (by decide)) c208

theorem c210 : goal 25 33554413 7 11 6 3 [4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 10 6 3 [4104, 2304, 9216, 7168, 516, 288, 224, 9, 7] 18432 (by decide +kernel) (expand (k' := 6) (w' := 3) c207 (by decide) (by decide)) c209

theorem c211 : goal 25 33554413 7 12 6 3 [2304, 9216, 7168, 516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 11 6 3 [2304, 9216, 7168, 516, 288, 224, 9, 7] 4104 (by decide +kernel) (expand (k' := 6) (w' := 3) p179 (by decide) (by decide)) c210

theorem c212 : goal 25 33554413 7 13 6 3 [9216, 7168, 516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 12 6 3 [9216, 7168, 516, 288, 224, 9, 7] 2304 (by decide +kernel) c205 c211

theorem c213 : goal 25 33554413 7 14 6 3 [7168, 516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 13 6 3 [7168, 516, 288, 224, 9, 7] 9216 (by decide +kernel) (expand (k' := 6) (w' := 3) c201 (by decide) (by decide)) c212

theorem c214 : goal 25 33554413 7 15 7 3 [516, 288, 224, 9, 7] :=
  @splitRule 25 33554413 7 14 7 3 [516, 288, 224, 9, 7] 7168 (by decide +kernel) (expand (k' := 6) (w' := 3) c193 (by decide) (by decide)) c213

theorem c215 : goal 25 33554413 7 16 7 3 [288, 224, 9, 7] :=
  @splitRule 25 33554413 7 15 7 3 [288, 224, 9, 7] 516 (by decide +kernel) c181 c214

theorem c216 : goal 25 33554413 7 17 7 3 [224, 9, 7] :=
  @splitRule 25 33554413 7 16 7 3 [224, 9, 7] 288 (by decide +kernel) c154 c215

theorem c217 : goal 25 33554413 7 18 8 3 [9, 7] :=
  @splitRule 25 33554413 7 17 8 3 [9, 7] 224 (by decide +kernel) (expand (k' := 7) (w' := 3) c133 (by decide) (by decide)) c216

theorem c218 : goal 25 33553792 5 13 7 3 [448] :=
  @pairRule 25 33553792 4 12 7 3 [448] 7 8 (by decide) rfl c71

theorem c219 : goal 25 33553216 5 9 4 3 [4352, 18432, 14336, 576, 448] :=
  @splitRule 25 33553216 5 8 4 3 [4352, 18432, 14336, 576, 448] 8704 (by decide +kernel) (expand (k' := 4) (w' := 3) p188 (by decide) (by decide)) p189

theorem c220 : goal 25 33553216 5 10 4 3 [18432, 14336, 576, 448] :=
  @splitRule 25 33553216 5 9 4 3 [18432, 14336, 576, 448] 4352 (by decide +kernel) p187 c219

theorem c221 : goal 25 33553216 5 11 4 3 [14336, 576, 448] :=
  @splitRule 25 33553216 5 10 4 3 [14336, 576, 448] 18432 (by decide +kernel) p186 c220

theorem c222 : goal 25 33553216 5 12 5 3 [576, 448] :=
  @splitRule 25 33553216 5 11 5 3 [576, 448] 14336 (by decide +kernel) (expand (k' := 4) (w' := 3) p185 (by decide) (by decide)) c221

theorem c223 : goal 25 33554368 5 11 5 3 [6400, 1152, 576, 448] :=
  @splitRule 25 33554368 5 10 5 3 [6400, 1152, 576, 448] 8448 (by decide +kernel) (expand (k' := 5) (w' := 3) p191 (by decide) (by decide)) p192

theorem c224 : goal 25 33554368 5 12 6 3 [1152, 576, 448] :=
  @splitRule 25 33554368 5 11 6 3 [1152, 576, 448] 6400 (by decide +kernel) (expand (k' := 5) (w' := 3) p190 (by decide) (by decide)) c223

theorem c225 : goal 25 33554368 5 13 6 3 [576, 448] :=
  @splitRule 25 33554368 5 12 6 3 [576, 448] 1152 (by decide +kernel) (expand (k' := 6) (w' := 3) c222 (by decide) (by decide)) c224

theorem c226 : goal 25 33554368 5 14 7 3 [448] :=
  @splitRule 25 33554368 5 13 7 3 [448] 576 (by decide +kernel) c218 (expand (k' := 7) (w' := 3) c225 (by decide) (by decide))

theorem c227 : goal 25 33554368 5 15 8 3 [] :=
  @splitRule 25 33554368 5 14 8 3 [] 448 (by decide +kernel) (expand (k' := 7) (w' := 3) p67 (by decide) (by decide)) c226

theorem c228 : goal 25 33553440 4 11 6 3 [3104] :=
  @splitRule 25 33553440 4 10 6 3 [3104] 4128 (by decide +kernel) (expand (k' := 6) (w' := 3) p193 (by decide) (by decide)) p194

theorem c229 : goal 25 33553440 4 12 7 3 [] :=
  @splitRule 25 33553440 4 11 7 3 [] 3104 (by decide +kernel) (expand (k' := 6) (w' := 3) p68 (by decide) (by decide)) c228

theorem c230 : goal 25 33553456 5 13 7 3 [52] :=
  @pairRule 25 33553456 4 12 7 3 [52] 4 5 (by decide) rfl c229

theorem c231 : goal 25 33552932 5 9 4 3 [4128, 18432, 14336, 516, 52] :=
  @splitRule 25 33552932 5 8 4 3 [4128, 18432, 14336, 516, 52] 8704 (by decide +kernel) (expand (k' := 4) (w' := 3) p198 (by decide) (by decide)) p199

theorem c232 : goal 25 33552932 5 10 4 3 [18432, 14336, 516, 52] :=
  @splitRule 25 33552932 5 9 4 3 [18432, 14336, 516, 52] 4128 (by decide +kernel) p197 c231

theorem c233 : goal 25 33552932 5 11 4 3 [14336, 516, 52] :=
  @splitRule 25 33552932 5 10 4 3 [14336, 516, 52] 18432 (by decide +kernel) p196 c232

theorem c234 : goal 25 33552932 5 12 5 3 [516, 52] :=
  @splitRule 25 33552932 5 11 5 3 [516, 52] 14336 (by decide +kernel) (expand (k' := 4) (w' := 3) p195 (by decide) (by decide)) c233

theorem c235 : goal 25 33553972 5 11 5 3 [6176, 1040, 516, 52] :=
  @splitRule 25 33553972 5 10 5 3 [6176, 1040, 516, 52] 8224 (by decide +kernel) (expand (k' := 5) (w' := 3) p201 (by decide) (by decide)) p202

theorem c236 : goal 25 33553972 5 12 6 3 [1040, 516, 52] :=
  @splitRule 25 33553972 5 11 6 3 [1040, 516, 52] 6176 (by decide +kernel) (expand (k' := 5) (w' := 3) p200 (by decide) (by decide)) c235

theorem c237 : goal 25 33553972 5 13 6 3 [516, 52] :=
  @splitRule 25 33553972 5 12 6 3 [516, 52] 1040 (by decide +kernel) (expand (k' := 6) (w' := 3) c234 (by decide) (by decide)) c236

theorem c238 : goal 25 33553972 5 14 7 3 [52] :=
  @splitRule 25 33553972 5 13 7 3 [52] 516 (by decide +kernel) c230 (expand (k' := 7) (w' := 3) c237 (by decide) (by decide))

theorem c239 : goal 25 33553888 4 10 7 3 [3200, 96, 448] :=
  @splitRule 25 33553888 4 9 7 3 [3200, 96, 448] 13312 (by decide +kernel) (expand (k' := 6) (w' := 3) p205 (by decide) (by decide)) p206

theorem c240 : goal 25 33553888 4 11 8 3 [96, 448] :=
  @splitRule 25 33553888 4 10 8 3 [96, 448] 3200 (by decide +kernel) (expand (k' := 7) (w' := 3) p204 (by decide) (by decide)) c239

theorem c241 : goal 25 33553888 4 12 8 3 [448] :=
  @splitRule 25 33553888 4 11 8 3 [448] 96 (by decide +kernel) (expand (k' := 8) (w' := 3) p203 (by decide) (by decide)) c240

theorem c242 : goal 25 33553904 5 13 8 3 [448, 52] :=
  @pairRule 25 33553904 4 12 8 3 [448, 52] 4 5 (by decide) rfl c241

theorem c243 : goal 25 33553204 4 10 7 3 [2320, 516, 52] :=
  @splitRule 25 33553204 4 9 7 3 [2320, 516, 52] 12544 (by decide +kernel) (expand (k' := 6) (w' := 3) p208 (by decide) (by decide)) p209

theorem c244 : goal 25 33553204 4 11 8 3 [516, 52] :=
  @splitRule 25 33553204 4 10 8 3 [516, 52] 2320 (by decide +kernel) (expand (k' := 7) (w' := 3) p207 (by decide) (by decide)) c243

theorem c245 : goal 25 33553332 5 12 8 3 [516, 448, 52] :=
  @pairRule 25 33553332 4 11 8 3 [516, 448, 52] 7 8 (by decide) rfl c244

theorem c246 : goal 25 33552320 4 11 6 3 [1088, 448] :=
  @splitRule 25 33552320 4 10 6 3 [1088, 448] 4736 (by decide +kernel) (expand (k' := 5) (w' := 3) p210 (by decide) (by decide)) p211

theorem c247 : goal 25 33552324 5 11 6 3 [1088, 516, 448, 52] :=
  @pinRule 25 33552324 4 11 6 3 [1088, 516, 448, 52] 2 rfl c246

theorem c248 : goal 25 33550308 5 10 6 3 [2096, 1088, 516, 448, 52] :=
  @splitRule 25 33550308 5 9 6 3 [2096, 1088, 516, 448, 52] 640 (by decide +kernel) (expand (k' := 6) (w' := 3) p212 (by decide) (by decide)) p213

theorem c249 : goal 25 33554420 5 10 6 3 [4112, 2096, 1088, 516, 448, 52] :=
  @splitRule 25 33554420 5 9 6 3 [4112, 2096, 1088, 516, 448, 52] 512 (by decide +kernel) p214 p215

theorem c250 : goal 25 33554420 5 11 6 3 [2096, 1088, 516, 448, 52] :=
  @splitRule 25 33554420 5 10 6 3 [2096, 1088, 516, 448, 52] 4112 (by decide +kernel) c248 c249

theorem c251 : goal 25 33554420 5 12 7 3 [1088, 516, 448, 52] :=
  @splitRule 25 33554420 5 11 7 3 [1088, 516, 448, 52] 2096 (by decide +kernel) c247 c250

theorem c252 : goal 25 33554420 5 13 8 3 [516, 448, 52] :=
  @splitRule 25 33554420 5 12 8 3 [516, 448, 52] 1088 (by decide +kernel) c245 (expand (k' := 8) (w' := 3) c251 (by decide) (by decide))

theorem c253 : goal 25 33554420 5 14 8 3 [448, 52] :=
  @splitRule 25 33554420 5 13 8 3 [448, 52] 516 (by decide +kernel) c242 c252

theorem c254 : goal 25 33554420 5 15 9 3 [52] :=
  @splitRule 25 33554420 5 14 9 3 [52] 448 (by decide +kernel) (expand (k' := 8) (w' := 3) c238 (by decide) (by decide)) c253

theorem c255 : goal 25 33554420 5 16 10 3 [] :=
  @splitRule 25 33554420 5 15 10 3 [] 52 (by decide +kernel) (expand (k' := 9) (w' := 3) c227 (by decide) (by decide)) c254

theorem c256 : goal 25 33554422 6 17 10 3 [18] :=
  @pairRule 25 33554422 5 16 10 3 [18] 1 4 (by decide) rfl c255

theorem c257 : goal 25 33554423 7 17 10 3 [18, 9, 7] :=
  @pinRule 25 33554423 6 17 10 3 [18, 9, 7] 0 rfl c256

theorem c258 : goal 25 33553430 5 11 5 3 [7168, 20, 18, 7] :=
  @splitRule 25 33553430 5 10 5 3 [7168, 20, 18, 7] 9216 (by decide +kernel) (expand (k' := 5) (w' := 3) p219 (by decide) (by decide)) p220

theorem c259 : goal 25 33553430 5 12 6 3 [20, 18, 7] :=
  @splitRule 25 33553430 5 11 6 3 [20, 18, 7] 7168 (by decide +kernel) (expand (k' := 5) (w' := 3) p218 (by decide) (by decide)) c258

theorem c260 : goal 25 33553430 5 13 6 3 [18, 7] :=
  @splitRule 25 33553430 5 12 6 3 [18, 7] 20 (by decide +kernel) (expand (k' := 6) (w' := 3) p217 (by decide) (by decide)) c259

theorem c261 : goal 25 33553942 6 14 6 3 [1536, 18, 7] :=
  @pairRule 25 33553942 5 13 6 3 [1536, 18, 7] 9 10 (by decide) rfl c260

theorem c262 : goal 25 33553942 6 15 6 3 [18, 7] :=
  @splitRule 25 33553942 6 14 6 3 [18, 7] 1536 (by decide +kernel) (expand (k' := 6) (w' := 3) p216 (by decide) (by decide)) c261

theorem c263 : goal 25 33554180 4 11 6 3 [1028, 772] :=
  @splitRule 25 33554180 4 10 6 3 [1028, 772] 6400 (by decide +kernel) (expand (k' := 5) (w' := 3) p223 (by decide) (by decide)) p224

theorem c264 : goal 25 33554180 4 12 6 3 [772] :=
  @splitRule 25 33554180 4 11 6 3 [772] 1028 (by decide +kernel) p222 c263

theorem c265 : goal 25 33554180 4 13 7 3 [] :=
  @splitRule 25 33554180 4 12 7 3 [] 772 (by decide +kernel) (expand (k' := 6) (w' := 3) p221 (by decide) (by decide)) c264

theorem c266 : goal 25 33554181 5 14 7 3 [257] :=
  @pairRule 25 33554181 4 13 7 3 [257] 0 8 (by decide) rfl c265

theorem c267 : goal 25 33554183 6 14 7 3 [257, 18, 7] :=
  @pinRule 25 33554183 5 14 7 3 [257, 18, 7] 1 rfl c266

theorem c268 : goal 25 33550599 5 13 4 3 [257, 7] :=
  @splitRule 25 33550599 5 12 4 3 [257, 7] 4098 (by decide +kernel) p225 p226

theorem c269 : goal 25 33554183 5 10 4 3 [10242, 1280, 4608, 3584, 257, 7] :=
  @splitRule 25 33554183 5 9 4 3 [10242, 1280, 4608, 3584, 257, 7] 4100 (by decide +kernel) p230 p231

theorem c270 : goal 25 33554183 5 11 5 3 [1280, 4608, 3584, 257, 7] :=
  @splitRule 25 33554183 5 10 5 3 [1280, 4608, 3584, 257, 7] 10242 (by decide +kernel) (expand (k' := 4) (w' := 3) p229 (by decide) (by decide)) c269

theorem c271 : goal 25 33554183 5 12 5 3 [4608, 3584, 257, 7] :=
  @splitRule 25 33554183 5 11 5 3 [4608, 3584, 257, 7] 1280 (by decide +kernel) p228 c270

theorem c272 : goal 25 33554183 5 13 5 3 [3584, 257, 7] :=
  @splitRule 25 33554183 5 12 5 3 [3584, 257, 7] 4608 (by decide +kernel) (expand (k' := 5) (w' := 3) p227 (by decide) (by decide)) c271

theorem c273 : goal 25 33554183 5 14 6 3 [257, 7] :=
  @splitRule 25 33554183 5 13 6 3 [257, 7] 3584 (by decide +kernel) (expand (k' := 5) (w' := 3) c268 (by decide) (by decide)) c272

theorem c274 : goal 25 33554199 6 14 6 3 [16, 257, 18, 7] :=
  @pinRule 25 33554199 5 14 6 3 [16, 257, 18, 7] 4 rfl c273

theorem c275 : goal 25 33554199 6 15 7 3 [257, 18, 7] :=
  @splitRule 25 33554199 6 14 7 3 [257, 18, 7] 16 (by decide +kernel) c267 (expand (k' := 7) (w' := 3) c274 (by decide) (by decide))

theorem c276 : goal 25 33554199 6 16 7 3 [18, 7] :=
  @splitRule 25 33554199 6 15 7 3 [18, 7] 257 (by decide +kernel) (expand (k' := 7) (w' := 3) c262 (by decide) (by decide)) c275

theorem c277 : goal 25 33553632 5 14 4 3 [224] :=
  @splitRule 25 33553632 5 13 4 3 [224] 3072 (by decide +kernel) p232 p233

theorem c278 : goal 25 33553120 4 11 6 3 [544, 224] :=
  @splitRule 25 33553120 4 10 6 3 [544, 224] 6208 (by decide +kernel) (expand (k' := 5) (w' := 3) p235 (by decide) (by decide)) p236

theorem c279 : goal 25 33553120 4 12 6 3 [224] :=
  @splitRule 25 33553120 4 11 6 3 [224] 544 (by decide +kernel) p234 c278

theorem c280 : goal 25 33553376 5 13 6 3 [784, 224] :=
  @pairRule 25 33553376 4 12 6 3 [784, 224] 8 9 (by decide) rfl c279

theorem c281 : goal 25 33552272 4 11 6 3 [1040, 784] :=
  @splitRule 25 33552272 4 10 6 3 [1040, 784] 4480 (by decide +kernel) (expand (k' := 5) (w' := 3) p237 (by decide) (by decide)) p238

theorem c282 : goal 25 33552336 5 12 6 3 [1040, 784, 224] :=
  @pairRule 25 33552336 4 11 6 3 [1040, 784, 224] 6 7 (by decide) rfl c281

theorem c283 : goal 25 33554416 5 10 4 3 [6272, 1088, 2080, 1040, 784, 224] :=
  @splitRule 25 33554416 5 9 4 3 [6272, 1088, 2080, 1040, 784, 224] 384 (by decide +kernel) p241 p242

theorem c284 : goal 25 33554416 5 11 5 3 [1088, 2080, 1040, 784, 224] :=
  @splitRule 25 33554416 5 10 5 3 [1088, 2080, 1040, 784, 224] 6272 (by decide +kernel) p240 c283

theorem c285 : goal 25 33554416 5 12 6 3 [2080, 1040, 784, 224] :=
  @splitRule 25 33554416 5 11 6 3 [2080, 1040, 784, 224] 1088 (by decide +kernel) p239 (expand (k' := 6) (w' := 3) c284 (by decide) (by decide))

theorem c286 : goal 25 33554416 5 13 6 3 [1040, 784, 224] :=
  @splitRule 25 33554416 5 12 6 3 [1040, 784, 224] 2080 (by decide +kernel) c282 c285

theorem c287 : goal 25 33554416 5 14 6 3 [784, 224] :=
  @splitRule 25 33554416 5 13 6 3 [784, 224] 1040 (by decide +kernel) c280 c286

theorem c288 : goal 25 33554416 5 15 7 3 [224] :=
  @splitRule 25 33554416 5 14 7 3 [224] 784 (by decide +kernel) (expand (k' := 6) (w' := 3) c277 (by decide) (by decide)) c287

theorem c289 : goal 25 33554418 6 15 7 3 [224, 18, 7] :=
  @pinRule 25 33554418 5 15 7 3 [224, 18, 7] 1 rfl c288

theorem c290 : goal 25 33554320 3 11 8 3 [] :=
  @splitRule 25 33554320 3 10 8 3 [] 400 (by decide +kernel) (expand (k' := 7) (w' := 3) p243 (by decide) (by decide)) p244

theorem c291 : goal 25 33554384 4 12 8 3 [224] :=
  @pairRule 25 33554384 3 11 8 3 [224] 6 7 (by decide) rfl c290

theorem c292 : goal 25 33554420 4 10 8 3 [1552, 276, 36, 224] :=
  @splitRule 25 33554420 4 9 8 3 [1552, 276, 36, 224] 832 (by decide +kernel) p247 p248

theorem c293 : goal 25 33554420 4 11 9 3 [276, 36, 224] :=
  @splitRule 25 33554420 4 10 9 3 [276, 36, 224] 1552 (by decide +kernel) (expand (k' := 8) (w' := 3) p246 (by decide) (by decide)) c292

theorem c294 : goal 25 33554420 4 12 10 3 [36, 224] :=
  @splitRule 25 33554420 4 11 10 3 [36, 224] 276 (by decide +kernel) p245 c293

theorem c295 : goal 25 33554420 4 13 10 3 [224] :=
  @splitRule 25 33554420 4 12 10 3 [224] 36 (by decide +kernel) (expand (k' := 10) (w' := 3) c291 (by decide) (by decide)) c294

theorem c296 : goal 25 33554422 5 14 10 3 [224, 18] :=
  @pairRule 25 33554422 4 13 10 3 [224, 18] 1 4 (by decide) rfl c295

theorem c297 : goal 25 33554423 6 15 10 3 [5, 224, 18, 7] :=
  @pairRule 25 33554423 5 14 10 3 [5, 224, 18, 7] 0 2 (by decide) rfl c296

theorem c298 : goal 25 33554423 6 16 10 3 [224, 18, 7] :=
  @splitRule 25 33554423 6 15 10 3 [224, 18, 7] 5 (by decide +kernel) (expand (k' := 10) (w' := 3) c289 (by decide) (by decide)) c297

theorem c299 : goal 25 33554423 6 17 11 3 [18, 7] :=
  @splitRule 25 33554423 6 16 11 3 [18, 7] 224 (by decide +kernel) (expand (k' := 10) (w' := 3) c276 (by decide) (by decide)) c298

theorem c300 : goal 25 33554431 7 17 11 3 [8, 18, 9, 7] :=
  @pinRule 25 33554431 6 17 11 3 [8, 18, 9, 7] 3 rfl c299

theorem c301 : goal 25 33554431 7 18 11 3 [18, 9, 7] :=
  @splitRule 25 33554431 7 17 11 3 [18, 9, 7] 8 (by decide +kernel) (expand (k' := 11) (w' := 3) c257 (by decide) (by decide)) c300

theorem c302 : goal 25 33554431 7 19 11 3 [9, 7] :=
  @splitRule 25 33554431 7 18 11 3 [9, 7] 18 (by decide +kernel) (expand (k' := 11) (w' := 3) c217 (by decide) (by decide)) c301

theorem c303 : goal 25 33554431 7 20 11 3 [7] :=
  @splitRule 25 33554431 7 19 11 3 [7] 9 (by decide +kernel) (expand (k' := 11) (w' := 3) c126 (by decide) (by decide)) c302

theorem c304 : goal 25 33554431 7 21 12 3 [] :=
  @splitRule 25 33554431 7 20 12 3 [] 7 (by decide +kernel) (expand (k' := 11) (w' := 3) p65 (by decide) (by decide)) c303

end HHW.Budget.Nine.EvenSeeds

namespace HHW.Budget.SmallEven

theorem tree1 : Capped 3 1 7 1 3 :=
  Nine.of_goal Nine.EvenSeeds.p0

theorem tree2 : Capped 3 2 10 2 6 :=
  Nine.of_goal Nine.EvenSeeds.p1

theorem tree3 : Capped 3 4 13 3 9 :=
  Nine.of_goal Nine.EvenSeeds.p2

theorem tree4 : Capped 3 7 16 4 12 :=
  Nine.of_goal Nine.EvenSeeds.c1

theorem tree5 : Capped 3 8 19 5 15 :=
  Nine.of_goal Nine.EvenSeeds.c13

theorem tree6 : Capped 3 10 22 6 18 :=
  Nine.of_goal Nine.EvenSeeds.c69

theorem tree7 : Capped 3 12 25 7 21 :=
  Nine.of_goal Nine.EvenSeeds.c304

/-- At most three items per query suffice at the first seven points
    four items beyond the one-third diagonal. -/
theorem seed {d : Nat} (hd : 1 ≤ d) (hi : d ≤ 7) :
    Capped 3 (3*d) (3*d+4) d (3*d) := by
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tree1.weaken (by decide)
  · exact tree2.weaken (by decide)
  · exact tree3.weaken (by decide)
  · exact tree4.weaken (by decide)
  · exact tree5.weaken (by decide)
  · exact tree6.weaken (by decide)
  · exact tree7.weaken (by decide)

#print axioms seed
end HHW.Budget.SmallEven
