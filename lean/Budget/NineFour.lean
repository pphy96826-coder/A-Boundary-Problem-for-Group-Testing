import Budget.NineFourChunk02

namespace HHW.Budget.Nine.Narrow

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c0 : goal 26 66981692 6 10 3 4 [1056, 131584, 272, 12, 3584, 56] :=
  @splitRule 26 66981692 6 9 3 4 [1056, 131584, 272, 12, 3584, 56] 4 (by decide +kernel) Narrow.p0 (expand (k' := 3) (w' := 4) Certificate.p155 (by decide) (by decide))

theorem c1 : goal 26 66981692 6 11 3 4 [131584, 272, 12, 3584, 56] :=
  @splitRule 26 66981692 6 10 3 4 [131584, 272, 12, 3584, 56] 1056 (by decide +kernel) Certificate.p153 Narrow.c0

theorem c2 : goal 26 66981692 6 12 3 4 [272, 12, 3584, 56] :=
  @splitRule 26 66981692 6 11 3 4 [272, 12, 3584, 56] 131584 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p152 (by decide) (by decide)) Narrow.c1

theorem c3 : goal 26 66981692 6 13 3 4 [12, 3584, 56] :=
  @splitRule 26 66981692 6 12 3 4 [12, 3584, 56] 272 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p151 (by decide) (by decide)) Narrow.c2

theorem c4 : goal 26 66981820 7 14 3 4 [12, 3584, 448, 56] :=
  @pairRule 26 66981820 6 13 3 4 [12, 3584, 448, 56] 7 8 (by decide) rfl Narrow.c3

theorem c5 : goal 26 67045884 5 9 4 4 [144, 65600, 12, 448, 56] :=
  @splitRule 26 67045884 5 8 4 4 [144, 65600, 12, 448, 56] 260 (by decide +kernel) Certificate.p169 Narrow.p1

theorem c6 : goal 26 67046396 6 10 4 4 [131584, 144, 65600, 12, 448, 56] :=
  @pairRule 26 67046396 5 9 4 4 [131584, 144, 65600, 12, 448, 56] 9 17 (by decide) rfl Narrow.c5

theorem c7 : goal 26 67047420 7 11 4 4 [3072, 131584, 144, 65600, 12, 3584, 448, 56] :=
  @pairRule 26 67047420 6 10 4 4 [3072, 131584, 144, 65600, 12, 3584, 448, 56] 10 11 (by decide) rfl Narrow.c6

theorem c8 : goal 26 67047420 7 12 4 4 [131584, 144, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 11 4 4 [131584, 144, 65600, 12, 3584, 448, 56] 3072 (by decide +kernel) Certificate.c232 Narrow.c7

theorem c9 : goal 26 67047420 7 13 4 4 [144, 65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 12 4 4 [144, 65600, 12, 3584, 448, 56] 131584 (by decide +kernel) Certificate.c228 Narrow.c8

theorem c10 : goal 26 67047420 7 14 4 4 [65600, 12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 13 4 4 [65600, 12, 3584, 448, 56] 144 (by decide +kernel) (expand (k' := 4) (w' := 4) Certificate.c224 (by decide) (by decide)) Narrow.c9

theorem c11 : goal 26 67047420 7 15 4 4 [12, 3584, 448, 56] :=
  @splitRule 26 67047420 7 14 4 4 [12, 3584, 448, 56] 65600 (by decide +kernel) (expand (k' := 4) (w' := 4) Narrow.c4 (by decide) (by decide)) Narrow.c10

theorem c12 : goal 26 67047420 7 16 4 4 [3584, 448, 56] :=
  @splitRule 26 67047420 7 15 4 4 [3584, 448, 56] 12 (by decide +kernel) (expand (k' := 4) (w' := 4) Certificate.c214 (by decide) (by decide)) Narrow.c11

theorem c13 : goal 26 67047422 8 17 4 4 [3584, 448, 56, 7] :=
  @pairRule 26 67047422 7 16 4 4 [3584, 448, 56, 7] 1 2 (by decide) rfl Narrow.c12

theorem c14 : goal 26 67014407 6 10 3 4 [1028, 131584, 258, 32769, 3584, 7] :=
  @splitRule 26 67014407 6 9 3 4 [1028, 131584, 258, 32769, 3584, 7] 256 (by decide +kernel) Narrow.p2 (expand (k' := 3) (w' := 4) Certificate.p175 (by decide) (by decide))

theorem c15 : goal 26 67014407 6 11 3 4 [131584, 258, 32769, 3584, 7] :=
  @splitRule 26 67014407 6 10 3 4 [131584, 258, 32769, 3584, 7] 1028 (by decide +kernel) Certificate.p173 Narrow.c14

theorem c16 : goal 26 67014407 6 12 3 4 [258, 32769, 3584, 7] :=
  @splitRule 26 67014407 6 11 3 4 [258, 32769, 3584, 7] 131584 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p172 (by decide) (by decide)) Narrow.c15

theorem c17 : goal 26 67014407 6 13 3 4 [32769, 3584, 7] :=
  @splitRule 26 67014407 6 12 3 4 [32769, 3584, 7] 258 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p171 (by decide) (by decide)) Narrow.c16

theorem c18 : goal 26 67014535 7 14 3 4 [32769, 3584, 448, 7] :=
  @pairRule 26 67014535 6 13 3 4 [32769, 3584, 448, 7] 7 8 (by decide) rfl Narrow.c17

theorem c19 : goal 26 67013095 5 9 4 4 [130, 96, 32769, 448, 7] :=
  @splitRule 26 67013095 5 8 4 4 [130, 96, 32769, 448, 7] 36 (by decide +kernel) Certificate.p189 Narrow.p3

theorem c20 : goal 26 67013607 6 10 4 4 [131584, 130, 96, 32769, 448, 7] :=
  @pairRule 26 67013607 5 9 4 4 [131584, 130, 96, 32769, 448, 7] 9 17 (by decide) rfl Narrow.c19

theorem c21 : goal 26 67014631 7 11 4 4 [3072, 131584, 130, 96, 32769, 3584, 448, 7] :=
  @pairRule 26 67014631 6 10 4 4 [3072, 131584, 130, 96, 32769, 3584, 448, 7] 10 11 (by decide) rfl Narrow.c20

theorem c22 : goal 26 67014631 7 12 4 4 [131584, 130, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 11 4 4 [131584, 130, 96, 32769, 3584, 448, 7] 3072 (by decide +kernel) Certificate.c259 Narrow.c21

theorem c23 : goal 26 67014631 7 13 4 4 [130, 96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 12 4 4 [130, 96, 32769, 3584, 448, 7] 131584 (by decide +kernel) Certificate.c255 Narrow.c22

theorem c24 : goal 26 67014631 7 14 4 4 [96, 32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 13 4 4 [96, 32769, 3584, 448, 7] 130 (by decide +kernel) (expand (k' := 4) (w' := 4) Certificate.c251 (by decide) (by decide)) Narrow.c23

theorem c25 : goal 26 67014631 7 15 4 4 [32769, 3584, 448, 7] :=
  @splitRule 26 67014631 7 14 4 4 [32769, 3584, 448, 7] 96 (by decide +kernel) (expand (k' := 4) (w' := 4) Narrow.c18 (by decide) (by decide)) Narrow.c24

theorem c26 : goal 26 67014647 8 16 4 4 [32769, 3584, 448, 56, 7] :=
  @pairRule 26 67014647 7 15 4 4 [32769, 3584, 448, 56, 7] 4 5 (by decide) rfl Narrow.c25

theorem c27 : goal 26 66948927 7 10 4 4 [32800, 1280, 768, 18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 9 4 4 [32800, 1280, 768, 18, 65544, 32769, 3584, 56, 7] 512 (by decide +kernel) (expand (k' := 4) (w' := 4) Narrow.p4 (by decide) (by decide)) Narrow.p5

theorem c28 : goal 26 66948927 7 11 4 4 [1280, 768, 18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 10 4 4 [1280, 768, 18, 65544, 32769, 3584, 56, 7] 32800 (by decide +kernel) Certificate.p201 Narrow.c27

theorem c29 : goal 26 66948927 7 12 4 4 [768, 18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 11 4 4 [768, 18, 65544, 32769, 3584, 56, 7] 1280 (by decide +kernel) Certificate.c277 Narrow.c28

theorem c30 : goal 26 66948927 7 13 4 4 [18, 65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 12 4 4 [18, 65544, 32769, 3584, 56, 7] 768 (by decide +kernel) Certificate.c276 Narrow.c29

theorem c31 : goal 26 66948927 7 14 4 4 [65544, 32769, 3584, 56, 7] :=
  @splitRule 26 66948927 7 13 4 4 [65544, 32769, 3584, 56, 7] 18 (by decide +kernel) (expand (k' := 4) (w' := 4) Certificate.c272 (by decide) (by decide)) Narrow.c30

theorem c32 : goal 26 66949055 8 15 4 4 [65544, 32769, 3584, 448, 56, 7] :=
  @pairRule 26 66949055 7 14 4 4 [65544, 32769, 3584, 448, 56, 7] 7 8 (by decide) rfl Narrow.c31

theorem c33 : goal 26 66816511 7 8 3 4 [65540, 131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 7 3 4 [65540, 131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 524289 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p219 (by decide) (by decide)) Narrow.p6

theorem c34 : goal 26 66816511 7 9 3 4 [131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 8 3 4 [131104, 2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 65540 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p218 (by decide) (by decide)) Narrow.c33

theorem c35 : goal 26 66816511 7 10 3 4 [2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 9 3 4 [2176, 18, 34816, 131136, 65544, 32769, 448, 56, 7] 131104 (by decide +kernel) Certificate.c296 Narrow.c34

theorem c36 : goal 26 66816511 7 11 3 4 [18, 34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 10 3 4 [18, 34816, 131136, 65544, 32769, 448, 56, 7] 2176 (by decide +kernel) Certificate.c294 Narrow.c35

theorem c37 : goal 26 66816511 7 12 3 4 [34816, 131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 11 3 4 [34816, 131136, 65544, 32769, 448, 56, 7] 18 (by decide +kernel) Certificate.c291 Narrow.c36

theorem c38 : goal 26 66816511 7 13 3 4 [131136, 65544, 32769, 448, 56, 7] :=
  @splitRule 26 66816511 7 12 3 4 [131136, 65544, 32769, 448, 56, 7] 34816 (by decide +kernel) Certificate.c288 Narrow.c37

theorem c39 : goal 26 66817535 8 14 3 4 [131136, 65544, 32769, 3584, 448, 56, 7] :=
  @pairRule 26 66817535 7 13 3 4 [131136, 65544, 32769, 3584, 448, 56, 7] 10 11 (by decide) rfl Narrow.c38

theorem c40 : goal 26 67080184 7 8 3 4 [131104, 262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 7 3 4 [131104, 262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 524296 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p236 (by decide) (by decide)) Narrow.p7

theorem c41 : goal 26 67080184 7 9 3 4 [262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 8 3 4 [262400, 33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 131104 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p235 (by decide) (by decide)) Narrow.c40

theorem c42 : goal 26 67080184 7 10 3 4 [33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 9 3 4 [33792, 144, 98304, 262656, 131136, 65544, 3584, 448, 56] 262400 (by decide +kernel) Certificate.c316 Narrow.c41

theorem c43 : goal 26 67080184 7 11 3 4 [144, 98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 10 3 4 [144, 98304, 262656, 131136, 65544, 3584, 448, 56] 33792 (by decide +kernel) Certificate.c314 Narrow.c42

theorem c44 : goal 26 67080184 7 12 3 4 [98304, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 11 3 4 [98304, 262656, 131136, 65544, 3584, 448, 56] 144 (by decide +kernel) Certificate.c311 Narrow.c43

theorem c45 : goal 26 67080184 7 13 3 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080184 7 12 3 4 [262656, 131136, 65544, 3584, 448, 56] 98304 (by decide +kernel) Certificate.c308 Narrow.c44

theorem c46 : goal 26 67080185 8 13 3 4 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] :=
  @pinRule 26 67080185 7 13 3 4 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] 0 rfl Narrow.c45

theorem c47 : goal 26 67014516 5 10 5 4 [262656, 131136, 3584, 448] :=
  @splitRule 26 67014516 5 9 5 4 [262656, 131136, 3584, 448] 276 (by decide +kernel) (expand (k' := 4) (w' := 4) Narrow.p8 (by decide) (by decide)) (expand (k' := 4) (w' := 4) Certificate.c324 (by decide) (by decide))

theorem c48 : goal 26 67014524 6 10 5 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 67014524 5 10 5 4 [262656, 131136, 65544, 3584, 448, 56] 3 rfl Narrow.c47

theorem c49 : goal 26 66948028 5 9 4 4 [65664, 262656, 65544, 3584, 56] :=
  @splitRule 26 66948028 5 8 4 4 [65664, 262656, 65544, 3584, 56] 2064 (by decide +kernel) Certificate.p241 Narrow.p9

theorem c50 : goal 26 66948092 6 9 4 4 [65664, 262656, 131136, 65544, 3584, 448, 56] :=
  @pinRule 26 66948092 5 9 4 4 [65664, 262656, 131136, 65544, 3584, 448, 56] 6 rfl Narrow.c49

theorem c51 : goal 26 67080188 6 10 4 4 [65664, 262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080188 6 9 4 4 [65664, 262656, 131136, 65544, 3584, 448, 56] 132096 (by decide +kernel) Narrow.c50 Narrow.p10

theorem c52 : goal 26 67080188 6 11 5 4 [262656, 131136, 65544, 3584, 448, 56] :=
  @splitRule 26 67080188 6 10 5 4 [262656, 131136, 65544, 3584, 448, 56] 65664 (by decide +kernel) Narrow.c48 (expand (k' := 5) (w' := 4) Narrow.c51 (by decide) (by decide))

theorem c53 : goal 26 67080189 7 12 5 4 [262656, 131136, 65544, 32769, 3584, 448, 56] :=
  @pairRule 26 67080189 6 11 5 4 [262656, 131136, 65544, 32769, 3584, 448, 56] 0 15 (by decide) rfl Narrow.c52

theorem c54 : goal 26 67080191 8 13 5 4 [6, 262656, 131136, 65544, 32769, 3584, 448, 56, 7] :=
  @pairRule 26 67080191 7 12 5 4 [6, 262656, 131136, 65544, 32769, 3584, 448, 56, 7] 1 2 (by decide) rfl Narrow.c53

theorem c55 : goal 26 67080191 8 14 5 4 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 13 5 4 [262656, 131136, 65544, 32769, 3584, 448, 56, 7] 6 (by decide +kernel) (expand (k' := 5) (w' := 4) Narrow.c46 (by decide) (by decide)) Narrow.c54

theorem c56 : goal 26 67080191 8 15 5 4 [131136, 65544, 32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 14 5 4 [131136, 65544, 32769, 3584, 448, 56, 7] 262656 (by decide +kernel) (expand (k' := 5) (w' := 4) Narrow.c39 (by decide) (by decide)) Narrow.c55

theorem c57 : goal 26 67080191 8 16 5 4 [65544, 32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 15 5 4 [65544, 32769, 3584, 448, 56, 7] 131136 (by decide +kernel) (expand (k' := 5) (w' := 4) Narrow.c32 (by decide) (by decide)) Narrow.c56

theorem c58 : goal 26 67080191 8 17 5 4 [32769, 3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 16 5 4 [32769, 3584, 448, 56, 7] 65544 (by decide +kernel) (expand (k' := 5) (w' := 4) Narrow.c26 (by decide) (by decide)) Narrow.c57

theorem c59 : goal 26 67080191 8 18 5 4 [3584, 448, 56, 7] :=
  @splitRule 26 67080191 8 17 5 4 [3584, 448, 56, 7] 32769 (by decide +kernel) (expand (k' := 5) (w' := 4) Narrow.c13 (by decide) (by decide)) Narrow.c58

theorem c60 : goal 26 66615791 7 11 1 4 [68, 2097160, 1048578, 524289, 28672, 448, 56, 7] :=
  @splitRule 26 66615791 7 10 1 4 [68, 2097160, 1048578, 524289, 28672, 448, 56, 7] 132 (by decide +kernel) Certificate.p290 Narrow.p11

theorem c61 : goal 26 66616815 8 12 1 4 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 66616815 7 11 1 4 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl Narrow.c60

theorem c62 : goal 26 66617343 8 9 2 4 [4718592, 8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 8 2 4 [4718592, 8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 1048577 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.p13 (by decide) (by decide)) Certificate.p299

theorem c63 : goal 26 66617343 8 10 2 4 [8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 9 2 4 [8196, 4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 4718592 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.p12 (by decide) (by decide)) Narrow.c62

theorem c64 : goal 26 66617343 8 11 2 4 [4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 10 2 4 [4224, 528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 8196 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c399 (by decide) (by decide)) Narrow.c63

theorem c65 : goal 26 66617343 8 12 2 4 [528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 11 2 4 [528, 68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 4224 (by decide +kernel) Certificate.c397 Narrow.c64

theorem c66 : goal 26 66617343 8 13 2 4 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 12 2 4 [68, 2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 528 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.c61 (by decide) (by decide)) Narrow.c65

theorem c67 : goal 26 66617343 8 14 2 4 [2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 13 2 4 [2097160, 1048578, 524289, 28672, 3584, 448, 56, 7] 68 (by decide +kernel) Certificate.c392 Narrow.c66

theorem c68 : goal 26 66617343 8 15 2 4 [1048578, 524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 14 2 4 [1048578, 524289, 28672, 3584, 448, 56, 7] 2097160 (by decide +kernel) Certificate.c386 Narrow.c67

theorem c69 : goal 26 66617343 8 16 2 4 [524289, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 15 2 4 [524289, 28672, 3584, 448, 56, 7] 1048578 (by decide +kernel) Certificate.c379 Narrow.c68

theorem c70 : goal 26 66617343 8 17 2 4 [28672, 3584, 448, 56, 7] :=
  @splitRule 26 66617343 8 16 2 4 [28672, 3584, 448, 56, 7] 524289 (by decide +kernel) Certificate.c353 Narrow.c69

theorem c71 : goal 26 65535744 5 9 3 4 [2101248, 768, 491520, 28672, 3584] :=
  @splitRule 26 65535744 5 8 3 4 [2101248, 768, 491520, 28672, 3584] 12615680 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p302 (by decide) (by decide)) Narrow.p14

theorem c72 : goal 26 65535744 5 10 3 4 [768, 491520, 28672, 3584] :=
  @splitRule 26 65535744 5 9 3 4 [768, 491520, 28672, 3584] 2101248 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p301 (by decide) (by decide)) Narrow.c71

theorem c73 : goal 26 65535744 5 11 3 4 [491520, 28672, 3584] :=
  @splitRule 26 65535744 5 10 3 4 [491520, 28672, 3584] 768 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p300 (by decide) (by decide)) Narrow.c72

theorem c74 : goal 26 65535872 6 12 3 4 [491520, 28672, 3584, 448] :=
  @pairRule 26 65535872 5 11 3 4 [491520, 28672, 3584, 448] 7 8 (by decide) rfl Narrow.c73

theorem c75 : goal 26 65535968 6 9 2 4 [69632, 768, 32896, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 8 2 4 [69632, 768, 32896, 96, 491520, 28672, 3584, 448] 131104 (by decide +kernel) Certificate.p310 Narrow.p15

theorem c76 : goal 26 65535968 6 10 2 4 [768, 32896, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 9 2 4 [768, 32896, 96, 491520, 28672, 3584, 448] 69632 (by decide +kernel) Certificate.p309 Narrow.c75

theorem c77 : goal 26 65535968 6 11 2 4 [32896, 96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 10 2 4 [32896, 96, 491520, 28672, 3584, 448] 768 (by decide +kernel) Certificate.c416 Narrow.c76

theorem c78 : goal 26 65535968 6 12 2 4 [96, 491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 11 2 4 [96, 491520, 28672, 3584, 448] 32896 (by decide +kernel) Certificate.c414 Narrow.c77

theorem c79 : goal 26 65535968 6 13 3 4 [491520, 28672, 3584, 448] :=
  @splitRule 26 65535968 6 12 3 4 [491520, 28672, 3584, 448] 96 (by decide +kernel) Narrow.c74 (expand (k' := 3) (w' := 4) Narrow.c78 (by decide) (by decide))

theorem c80 : goal 26 65535984 7 14 3 4 [491520, 28672, 3584, 448, 56] :=
  @pairRule 26 65535984 6 13 3 4 [491520, 28672, 3584, 448, 56] 4 5 (by decide) rfl Narrow.c79

theorem c81 : goal 26 65535788 6 10 2 4 [2097156, 6324224, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 65535788 6 9 2 4 [2097156, 6324224, 12, 491520, 28672, 3584, 56] 33024 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p322 (by decide) (by decide)) Narrow.p16

theorem c82 : goal 26 65535788 6 11 2 4 [6324224, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 65535788 6 10 2 4 [6324224, 12, 491520, 28672, 3584, 56] 2097156 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c433 (by decide) (by decide)) Narrow.c81

theorem c83 : goal 26 65535916 7 12 2 4 [6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pairRule 26 65535916 6 11 2 4 [6324224, 12, 491520, 28672, 3584, 448, 56] 7 8 (by decide) rfl Narrow.c82

theorem c84 : goal 26 65534332 6 9 1 4 [69632, 80, 6324224, 12, 491520, 28672, 448, 56] :=
  @splitRule 26 65534332 6 8 1 4 [69632, 80, 6324224, 12, 491520, 28672, 448, 56] 2097156 (by decide +kernel) Narrow.p17 Certificate.p326

theorem c85 : goal 26 65534332 6 10 1 4 [80, 6324224, 12, 491520, 28672, 448, 56] :=
  @splitRule 26 65534332 6 9 1 4 [80, 6324224, 12, 491520, 28672, 448, 56] 69632 (by decide +kernel) Certificate.p324 Narrow.c84

theorem c86 : goal 26 65535356 7 11 1 4 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pairRule 26 65535356 6 10 1 4 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] 10 11 (by decide) rfl Narrow.c85

theorem c87 : goal 26 65535660 6 10 2 4 [640, 6324224, 12, 491520, 28672, 3584, 56] :=
  @splitRule 26 65535660 6 9 2 4 [640, 6324224, 12, 491520, 28672, 3584, 56] 4100 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p327 (by decide) (by decide)) Narrow.p18

theorem c88 : goal 26 65535724 7 10 2 4 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @pinRule 26 65535724 6 10 2 4 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 6 rfl Narrow.c87

theorem c89 : goal 26 65535996 7 10 2 4 [272, 640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 9 2 4 [272, 640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 36 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c443 (by decide) (by decide)) Narrow.p19

theorem c90 : goal 26 65535996 7 11 2 4 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 10 2 4 [640, 80, 6324224, 12, 491520, 28672, 3584, 448, 56] 272 (by decide +kernel) Narrow.c88 Narrow.c89

theorem c91 : goal 26 65535996 7 12 2 4 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 11 2 4 [80, 6324224, 12, 491520, 28672, 3584, 448, 56] 640 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.c86 (by decide) (by decide)) Narrow.c90

theorem c92 : goal 26 65535996 7 13 2 4 [6324224, 12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 12 2 4 [6324224, 12, 491520, 28672, 3584, 448, 56] 80 (by decide +kernel) Narrow.c83 Narrow.c91

theorem c93 : goal 26 65535996 7 14 3 4 [12, 491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 13 3 4 [12, 491520, 28672, 3584, 448, 56] 6324224 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c431 (by decide) (by decide)) Narrow.c92

theorem c94 : goal 26 65535996 7 15 3 4 [491520, 28672, 3584, 448, 56] :=
  @splitRule 26 65535996 7 14 3 4 [491520, 28672, 3584, 448, 56] 12 (by decide +kernel) Narrow.c80 Narrow.c93

theorem c95 : goal 26 65535998 8 16 3 4 [491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 65535998 7 15 3 4 [491520, 28672, 3584, 448, 56, 7] 1 2 (by decide) rfl Narrow.c94

theorem c96 : goal 26 66584357 6 9 2 4 [4352, 544, 6291744, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 8 2 4 [4352, 544, 6291744, 1572865, 491520, 28672, 3584, 7] 36 (by decide +kernel) Narrow.p22 Narrow.p23

theorem c97 : goal 26 66584357 6 10 2 4 [544, 6291744, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 9 2 4 [544, 6291744, 1572865, 491520, 28672, 3584, 7] 4352 (by decide +kernel) Narrow.p21 Narrow.c96

theorem c98 : goal 26 66584357 6 11 2 4 [6291744, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 10 2 4 [6291744, 1572865, 491520, 28672, 3584, 7] 544 (by decide +kernel) Narrow.p20 Narrow.c97

theorem c99 : goal 26 66584357 6 12 3 4 [1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 66584357 6 11 3 4 [1572865, 491520, 28672, 3584, 7] 6291744 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c453 (by decide) (by decide)) Narrow.c98

theorem c100 : goal 26 66584485 7 13 3 4 [1572865, 491520, 28672, 3584, 448, 7] :=
  @pairRule 26 66584485 6 12 3 4 [1572865, 491520, 28672, 3584, 448, 7] 7 8 (by decide) rfl Narrow.c99

theorem c101 : goal 26 67108704 6 9 2 4 [1052672, 544, 7340064, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 8 2 4 [1052672, 544, 7340064, 524352, 491520, 28672, 3584, 448] 288 (by decide +kernel) Narrow.p26 Narrow.p27

theorem c102 : goal 26 67108704 6 10 2 4 [544, 7340064, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 9 2 4 [544, 7340064, 524352, 491520, 28672, 3584, 448] 1052672 (by decide +kernel) Narrow.p25 Narrow.c101

theorem c103 : goal 26 67108704 6 11 2 4 [7340064, 524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 10 2 4 [7340064, 524352, 491520, 28672, 3584, 448] 544 (by decide +kernel) Narrow.p24 Narrow.c102

theorem c104 : goal 26 67108704 6 12 3 4 [524352, 491520, 28672, 3584, 448] :=
  @splitRule 26 67108704 6 11 3 4 [524352, 491520, 28672, 3584, 448] 7340064 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.c461 (by decide) (by decide)) Narrow.c103

theorem c105 : goal 26 67108705 7 12 3 4 [524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67108705 6 12 3 4 [524352, 1572865, 491520, 28672, 3584, 448, 7] 0 rfl Narrow.c104

theorem c106 : goal 26 67107045 6 10 3 4 [132, 524352, 1572865, 491520, 28672, 448, 7] :=
  @splitRule 26 67107045 6 9 3 4 [132, 524352, 1572865, 491520, 28672, 448, 7] 1 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p348 (by decide) (by decide)) Narrow.p28

theorem c107 : goal 26 67108069 7 11 3 4 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pairRule 26 67108069 6 10 3 4 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 10 11 (by decide) rfl Narrow.c106

theorem c108 : goal 26 66584485 6 9 3 4 [1025, 768, 132, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 66584485 6 8 3 4 [1025, 768, 132, 491520, 28672, 3584, 448, 7] 512 (by decide +kernel) Narrow.p29 Narrow.p30

theorem c109 : goal 26 66584485 6 10 3 4 [768, 132, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 66584485 6 9 3 4 [768, 132, 491520, 28672, 3584, 448, 7] 1025 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p350 (by decide) (by decide)) Narrow.c108

theorem c110 : goal 26 67108773 7 10 3 4 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67108773 6 10 3 4 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 19 rfl Narrow.c109

theorem c111 : goal 26 67108773 6 9 3 4 [32896, 768, 132, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 67108773 6 8 3 4 [32896, 768, 132, 1572865, 491520, 28672, 3584, 7] 528384 (by decide +kernel) Narrow.p32 Narrow.p33

theorem c112 : goal 26 67108773 6 10 3 4 [768, 132, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 67108773 6 9 3 4 [768, 132, 1572865, 491520, 28672, 3584, 7] 32896 (by decide +kernel) Narrow.p31 Narrow.c111

theorem c113 : goal 26 67108837 7 10 3 4 [64, 768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @pinRule 26 67108837 6 10 3 4 [64, 768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 6 rfl Narrow.c112

theorem c114 : goal 26 67108837 7 11 3 4 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 10 3 4 [768, 132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 64 (by decide +kernel) Narrow.c110 Narrow.c113

theorem c115 : goal 26 67108837 7 12 3 4 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 11 3 4 [132, 524352, 1572865, 491520, 28672, 3584, 448, 7] 768 (by decide +kernel) Narrow.c107 Narrow.c114

theorem c116 : goal 26 67108837 7 13 3 4 [524352, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 12 3 4 [524352, 1572865, 491520, 28672, 3584, 448, 7] 132 (by decide +kernel) Narrow.c105 Narrow.c115

theorem c117 : goal 26 67108837 7 14 3 4 [1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 67108837 7 13 3 4 [1572865, 491520, 28672, 3584, 448, 7] 524352 (by decide +kernel) Narrow.c100 Narrow.c116

theorem c118 : goal 26 67108853 8 15 3 4 [1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67108853 7 14 3 4 [1572865, 491520, 28672, 3584, 448, 56, 7] 4 5 (by decide) rfl Narrow.c117

theorem c119 : goal 26 67104771 5 10 2 4 [1572865, 491520, 28672, 7] :=
  @splitRule 26 67104771 5 9 2 4 [1572865, 491520, 28672, 7] 557056 (by decide +kernel) (expand (k' := 2) (w' := 4) Certificate.p355 (by decide) (by decide)) Narrow.p34

theorem c120 : goal 26 67104779 6 10 2 4 [10, 1572865, 491520, 28672, 56, 7] :=
  @pinRule 26 67104779 5 10 2 4 [10, 1572865, 491520, 28672, 56, 7] 3 rfl Narrow.c119

theorem c121 : goal 26 67107115 6 9 2 4 [4352, 2336, 10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 67107115 6 8 2 4 [4352, 2336, 10, 1572865, 491520, 28672, 56, 7] 8448 (by decide +kernel) Narrow.p36 Narrow.p37

theorem c122 : goal 26 67107115 6 10 2 4 [2336, 10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 67107115 6 9 2 4 [2336, 10, 1572865, 491520, 28672, 56, 7] 4352 (by decide +kernel) Narrow.p35 Narrow.c121

theorem c123 : goal 26 67107115 6 11 3 4 [10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 67107115 6 10 3 4 [10, 1572865, 491520, 28672, 56, 7] 2336 (by decide +kernel) Narrow.c120 Narrow.c122

theorem c124 : goal 26 67108139 7 12 3 4 [10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pairRule 26 67108139 6 11 3 4 [10, 1572865, 491520, 28672, 3584, 56, 7] 10 11 (by decide) rfl Narrow.c123

theorem c125 : goal 26 66538287 6 9 3 4 [516, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 66538287 6 8 3 4 [516, 10, 1572865, 491520, 3584, 56, 7] 16642 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.p38 (by decide) (by decide)) Narrow.p39

theorem c126 : goal 26 66546479 7 10 3 4 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pairRule 26 66546479 6 9 3 4 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] 13 14 (by decide) rfl Narrow.c125

theorem c127 : goal 26 66546223 6 9 3 4 [516, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 66546223 6 8 3 4 [516, 10, 1572865, 491520, 3584, 56, 7] 24578 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.p38 (by decide) (by decide)) Narrow.p40

theorem c128 : goal 26 66550319 7 9 3 4 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pinRule 26 66550319 6 9 3 4 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 12 rfl Narrow.c127

theorem c129 : goal 26 66551599 7 9 3 4 [1280, 5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 66551599 7 8 3 4 [1280, 5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 2097664 (by decide +kernel) Narrow.p41 Narrow.p42

theorem c130 : goal 26 66551599 7 10 3 4 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 66551599 7 9 3 4 [5120, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 1280 (by decide +kernel) Narrow.c128 Narrow.c129

theorem c131 : goal 26 66551599 7 11 3 4 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 66551599 7 10 3 4 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] 5120 (by decide +kernel) Narrow.c126 Narrow.c130

theorem c132 : goal 26 63962631 6 9 2 4 [5120, 557056, 516, 1572865, 491520, 28672, 3584, 7] :=
  @splitRule 26 63962631 6 8 2 4 [5120, 557056, 516, 1572865, 491520, 28672, 3584, 7] 1024 (by decide +kernel) Narrow.p44 Narrow.p45

theorem c133 : goal 26 63962639 7 9 2 4 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @pinRule 26 63962639 6 9 2 4 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 3 rfl Narrow.c132

theorem c134 : goal 26 67108655 7 9 2 4 [3146016, 5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 8 2 4 [3146016, 5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 4 (by decide +kernel) Narrow.p46 Narrow.p47

theorem c135 : goal 26 67108655 7 10 3 4 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 9 3 4 [5120, 557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 3146016 (by decide +kernel) Narrow.c133 Narrow.c134

theorem c136 : goal 26 67108655 7 11 3 4 [557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 10 3 4 [557056, 516, 10, 1572865, 491520, 28672, 3584, 56, 7] 5120 (by decide +kernel) Narrow.p43 Narrow.c135

theorem c137 : goal 26 67108655 7 12 3 4 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 11 3 4 [516, 10, 1572865, 491520, 28672, 3584, 56, 7] 557056 (by decide +kernel) Narrow.c131 Narrow.c136

theorem c138 : goal 26 67108655 7 13 3 4 [10, 1572865, 491520, 28672, 3584, 56, 7] :=
  @splitRule 26 67108655 7 12 3 4 [10, 1572865, 491520, 28672, 3584, 56, 7] 516 (by decide +kernel) Narrow.c124 Narrow.c137

theorem c139 : goal 26 67108783 8 14 3 4 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67108783 7 13 3 4 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] 7 8 (by decide) rfl Narrow.c138

theorem c140 : goal 26 66570271 5 9 3 4 [10, 1572865, 491520, 56, 7] :=
  @splitRule 26 66570271 5 8 3 4 [10, 1572865, 491520, 56, 7] 18448 (by decide +kernel) Narrow.p48 Narrow.p49

theorem c141 : goal 26 66570335 6 9 3 4 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @pinRule 26 66570335 5 9 3 4 [80, 10, 1572865, 491520, 448, 56, 7] 6 rfl Narrow.c140

theorem c142 : goal 26 67094879 6 8 3 4 [2049, 524544, 80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67094879 6 7 3 4 [2049, 524544, 80, 10, 1572865, 491520, 448, 56, 7] 51204 (by decide +kernel) (expand (k' := 2) (w' := 4) Narrow.p51 (by decide) (by decide)) Narrow.p52

theorem c143 : goal 26 67094879 6 9 3 4 [524544, 80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67094879 6 8 3 4 [524544, 80, 10, 1572865, 491520, 448, 56, 7] 2049 (by decide +kernel) Narrow.p50 Narrow.c142

theorem c144 : goal 26 67094879 6 10 3 4 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67094879 6 9 3 4 [80, 10, 1572865, 491520, 448, 56, 7] 524544 (by decide +kernel) Narrow.c141 Narrow.c143

theorem c145 : goal 26 67103071 7 11 3 4 [80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @pairRule 26 67103071 6 10 3 4 [80, 10, 1572865, 491520, 28672, 448, 56, 7] 13 14 (by decide) rfl Narrow.c144

theorem c146 : goal 26 66578695 4 9 3 4 [1572865, 491520, 7] :=
  @splitRule 26 66578695 4 8 3 4 [1572865, 491520, 7] 26880 (by decide +kernel) Narrow.p53 Narrow.p54

theorem c147 : goal 26 66582791 5 9 3 4 [4128, 1572865, 491520, 28672, 7] :=
  @pinRule 26 66582791 4 9 3 4 [4128, 1572865, 491520, 28672, 7] 12 rfl Narrow.c146

theorem c148 : goal 26 66582799 6 9 3 4 [4128, 10, 1572865, 491520, 28672, 56, 7] :=
  @pinRule 26 66582799 5 9 3 4 [4128, 10, 1572865, 491520, 28672, 56, 7] 3 rfl Narrow.c147

theorem c149 : goal 26 66582831 6 10 3 4 [4128, 10, 1572865, 491520, 28672, 56, 7] :=
  @splitRule 26 66582831 6 9 3 4 [4128, 10, 1572865, 491520, 28672, 56, 7] 32 (by decide +kernel) Narrow.c148 Narrow.p55

theorem c150 : goal 26 66582895 7 10 3 4 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @pinRule 26 66582895 6 10 3 4 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 6 rfl Narrow.c149

theorem c151 : goal 26 67099006 7 9 3 4 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67099006 7 8 3 4 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 36 (by decide +kernel) Narrow.p56 Narrow.p57

theorem c152 : goal 26 67107199 7 8 2 4 [1050660, 8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 7 2 4 [1050660, 8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 4100 (by decide +kernel) Narrow.p59 (expand (k' := 2) (w' := 4) Narrow.p60 (by decide) (by decide))

theorem c153 : goal 26 67107199 7 9 3 4 [8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 8 3 4 [8193, 524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 1050660 (by decide +kernel) Narrow.p58 Narrow.c152

theorem c154 : goal 26 67107199 7 10 3 4 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 9 3 4 [524304, 4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 8193 (by decide +kernel) Narrow.c151 Narrow.c153

theorem c155 : goal 26 67107199 7 11 3 4 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 10 3 4 [4128, 80, 10, 1572865, 491520, 28672, 448, 56, 7] 524304 (by decide +kernel) Narrow.c150 Narrow.c154

theorem c156 : goal 26 67107199 7 12 3 4 [80, 10, 1572865, 491520, 28672, 448, 56, 7] :=
  @splitRule 26 67107199 7 11 3 4 [80, 10, 1572865, 491520, 28672, 448, 56, 7] 4128 (by decide +kernel) Narrow.c145 Narrow.c155

theorem c157 : goal 26 67108223 8 13 3 4 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67108223 7 12 3 4 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 10 11 (by decide) rfl Narrow.c156

theorem c158 : goal 26 67095391 7 10 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67095391 6 10 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 9 rfl Narrow.c144

theorem c159 : goal 26 67095471 6 8 2 4 [524580, 160, 640, 10, 1572865, 491520, 3584, 448, 7] :=
  @splitRule 26 67095471 6 7 2 4 [524580, 160, 640, 10, 1572865, 491520, 3584, 448, 7] 32769 (by decide +kernel) Narrow.p62 Narrow.p63

theorem c160 : goal 26 67095471 6 9 3 4 [160, 640, 10, 1572865, 491520, 3584, 448, 7] :=
  @splitRule 26 67095471 6 8 3 4 [160, 640, 10, 1572865, 491520, 3584, 448, 7] 524580 (by decide +kernel) Narrow.p61 Narrow.c159

theorem c161 : goal 26 67095487 7 9 3 4 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67095487 6 9 3 4 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 4 rfl Narrow.c160

theorem c162 : goal 26 67095487 6 9 3 4 [160, 640, 10, 1572865, 491520, 3584, 56, 7] :=
  @splitRule 26 67095487 6 8 3 4 [160, 640, 10, 1572865, 491520, 3584, 56, 7] 2176 (by decide +kernel) Narrow.p64 Narrow.p65

theorem c163 : goal 26 67095551 7 9 3 4 [64, 160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67095551 6 9 3 4 [64, 160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 6 rfl Narrow.c162

theorem c164 : goal 26 67095551 7 10 3 4 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67095551 7 9 3 4 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 64 (by decide +kernel) Narrow.c161 Narrow.c163

theorem c165 : goal 26 67095551 7 11 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67095551 7 10 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 160 (by decide +kernel) Narrow.c158 Narrow.c164

theorem c166 : goal 26 67103743 8 12 3 4 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pairRule 26 67103743 7 11 3 4 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 13 14 (by decide) rfl Narrow.c165

theorem c167 : goal 26 66578459 5 9 3 4 [10, 1572865, 491520, 56, 7] :=
  @splitRule 26 66578459 5 8 3 4 [10, 1572865, 491520, 56, 7] 2050 (by decide +kernel) (expand (k' := 3) (w' := 4) Certificate.p391 (by decide) (by decide)) Narrow.p66

theorem c168 : goal 26 66578523 6 9 3 4 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @pinRule 26 66578523 5 9 3 4 [80, 10, 1572865, 491520, 448, 56, 7] 6 rfl Narrow.c167

theorem c169 : goal 26 67103067 6 9 3 4 [524544, 80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67103067 6 8 3 4 [524544, 80, 10, 1572865, 491520, 448, 56, 7] 1 (by decide +kernel) Narrow.p67 Narrow.p68

theorem c170 : goal 26 67103067 6 10 3 4 [80, 10, 1572865, 491520, 448, 56, 7] :=
  @splitRule 26 67103067 6 9 3 4 [80, 10, 1572865, 491520, 448, 56, 7] 524544 (by decide +kernel) Narrow.c168 Narrow.c169

theorem c171 : goal 26 67103579 7 10 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @pinRule 26 67103579 6 10 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 9 rfl Narrow.c170

theorem c172 : goal 26 67103739 7 9 2 4 [24864, 160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67103739 7 8 2 4 [24864, 160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 2056 (by decide +kernel) Narrow.p70 Narrow.p71

theorem c173 : goal 26 67103739 7 10 3 4 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67103739 7 9 3 4 [160, 640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 24864 (by decide +kernel) Narrow.p69 Narrow.c172

theorem c174 : goal 26 67103739 7 11 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] :=
  @splitRule 26 67103739 7 10 3 4 [640, 80, 10, 1572865, 491520, 3584, 448, 56, 7] 160 (by decide +kernel) Narrow.c171 Narrow.c173

theorem c175 : goal 26 67107835 8 11 3 4 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 67107835 7 11 3 4 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 12 rfl Narrow.c174

theorem c176 : goal 26 65011701 7 8 3 4 [8320, 4128, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 65011701 7 7 3 4 [8320, 4128, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] 16400 (by decide +kernel) Narrow.p74 Narrow.p75

theorem c177 : goal 26 65011701 7 9 3 4 [4128, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] :=
  @splitRule 26 65011701 7 8 3 4 [4128, 1028, 5120, 640, 80, 1572865, 491520, 28672, 3584, 448, 7] 8320 (by decide +kernel) Narrow.p73 Narrow.c176

theorem c178 : goal 26 65011709 8 9 3 4 [4128, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @pinRule 26 65011709 7 9 3 4 [4128, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 3 rfl Narrow.c177

theorem c179 : goal 26 67108863 8 9 3 4 [2097154, 4128, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 8 3 4 [2097154, 4128, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 5 (by decide +kernel) Narrow.p76 Narrow.p77

theorem c180 : goal 26 67108863 8 10 3 4 [4128, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 9 3 4 [4128, 1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 2097154 (by decide +kernel) Narrow.c178 Narrow.c179

theorem c181 : goal 26 67108863 8 11 3 4 [1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 10 3 4 [1028, 5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 4128 (by decide +kernel) Narrow.p72 Narrow.c180

theorem c182 : goal 26 67108863 8 12 3 4 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 11 3 4 [5120, 640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 1028 (by decide +kernel) Narrow.c175 Narrow.c181

theorem c183 : goal 26 67108863 8 13 3 4 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 12 3 4 [640, 80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 5120 (by decide +kernel) Narrow.c166 Narrow.c182

theorem c184 : goal 26 67108863 8 14 3 4 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 13 3 4 [80, 10, 1572865, 491520, 28672, 3584, 448, 56, 7] 640 (by decide +kernel) Narrow.c157 Narrow.c183

theorem c185 : goal 26 67108863 8 15 3 4 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 14 3 4 [10, 1572865, 491520, 28672, 3584, 448, 56, 7] 80 (by decide +kernel) Narrow.c139 Narrow.c184

theorem c186 : goal 26 67108863 8 16 3 4 [1572865, 491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 15 3 4 [1572865, 491520, 28672, 3584, 448, 56, 7] 10 (by decide +kernel) Narrow.c118 Narrow.c185

theorem c187 : goal 26 67108863 8 17 4 4 [491520, 28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 16 4 4 [491520, 28672, 3584, 448, 56, 7] 1572865 (by decide +kernel) Narrow.c95 Narrow.c186

theorem c188 : goal 26 67108863 8 18 5 4 [28672, 3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 17 5 4 [28672, 3584, 448, 56, 7] 491520 (by decide +kernel) (expand (k' := 4) (w' := 4) Narrow.c70 (by decide) (by decide)) Narrow.c187

theorem c189 : goal 26 67108863 8 19 6 4 [3584, 448, 56, 7] :=
  @splitRule 26 67108863 8 18 6 4 [3584, 448, 56, 7] 28672 (by decide +kernel) Narrow.c59 Narrow.c188

theorem c190 : goal 26 67108863 8 20 7 4 [448, 56, 7] :=
  @splitRule 26 67108863 8 19 7 4 [448, 56, 7] 3584 (by decide +kernel) (expand (k' := 6) (w' := 4) Certificate.c210 (by decide) (by decide)) Narrow.c189

theorem c191 : goal 26 67108863 8 21 8 4 [56, 7] :=
  @splitRule 26 67108863 8 20 8 4 [56, 7] 448 (by decide +kernel) (expand (k' := 7) (w' := 4) Certificate.c55 (by decide) (by decide)) Narrow.c190

theorem c192 : goal 26 67108863 8 22 9 4 [7] :=
  @splitRule 26 67108863 8 21 9 4 [7] 56 (by decide +kernel) (expand (k' := 8) (w' := 4) Certificate.c18 (by decide) (by decide)) Narrow.c191

theorem c193 : goal 26 67108863 8 23 10 4 [] :=
  @splitRule 26 67108863 8 22 10 4 [] 7 (by decide +kernel) (expand (k' := 9) (w' := 4) Certificate.p0 (by decide) (by decide)) Narrow.c192

end HHW.Budget.Nine.Narrow

namespace HHW.Budget

/-- One strategy has width at most 4 and uses at most 10 large tests on each path. -/
theorem four26 : Capped 4 10 26 8 23 := Nine.of_goal Nine.Narrow.c193

/-- The leading pair and singleton preserve both bounds. -/
theorem four27 : Capped 4 10 27 9 25 :=
  Capped.pair (n := 25) (d := 8) (by decide)
    (CappedTree.pair_only (by decide) (individual 0 25 9)) four26

theorem ten26 : Solvable 10 26 8 23 := four26.forget
theorem ten27 : Solvable 10 27 9 25 := four27.forget

#print axioms four26
#print axioms four27
#print axioms ten26
#print axioms ten27

end HHW.Budget
