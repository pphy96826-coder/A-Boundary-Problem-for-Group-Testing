import Budget.TightLink00

namespace HHW.Budget.Joint.TightProof

set_option maxHeartbeats 60000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. All reductions are checked by the kernel. -/
theorem c600 : goal 26 67085799 6 9 4 2 4 [65538, 384, 40964, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67085799 6 8 4 2 4 [65538, 384, 40964, 66, 1025, 288, 224, 7] 131104 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p418 (by decide) (by decide) (by decide)) p419

theorem c601 : goal 26 67085799 6 10 4 3 4 [384, 40964, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67085799 6 9 4 3 4 [384, 40964, 66, 1025, 288, 224, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p417 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c600 (by decide) (by decide) (by decide))

theorem c602 : goal 26 67085799 6 11 5 4 4 [40964, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67085799 6 10 5 4 4 [40964, 66, 1025, 288, 224, 7] 384 (by decide +kernel) p416 (expand (k' := 5) (z' := 4) (w' := 4) c601 (by decide) (by decide) (by decide))

theorem c603 : goal 26 67085799 6 12 6 5 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 67085799 6 11 6 5 4 [66, 1025, 288, 224, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c599 (by decide) (by decide) (by decide)) c602

theorem c604 : goal 26 67089895 7 13 6 5 4 [14336, 66, 1025, 288, 224, 7] :=
  @pairRule 26 67089895 6 12 6 5 4 [14336, 66, 1025, 288, 224, 7] 12 13 (by decide) rfl c603

theorem c605 : goal 26 67093575 5 11 4 3 4 [66, 1025, 7] :=
  @splitRule 26 67093575 5 10 4 3 4 [66, 1025, 7] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p420 (by decide) (by decide) (by decide)) p421

theorem c606 : goal 26 67095623 6 11 4 3 4 [18432, 14336, 66, 1025, 7] :=
  @pinRule 26 67095623 5 11 4 3 4 [18432, 14336, 66, 1025, 7] 11 rfl c605

theorem c607 : goal 26 67107911 6 12 5 3 4 [18432, 14336, 66, 1025, 7] :=
  @splitRule 26 67107911 6 11 5 3 4 [18432, 14336, 66, 1025, 7] 12288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c606 (by decide) (by decide) (by decide)) p422

theorem c608 : goal 26 67107943 7 12 5 3 4 [18432, 14336, 66, 1025, 288, 224, 7] :=
  @pinRule 26 67107943 6 12 5 3 4 [18432, 14336, 66, 1025, 288, 224, 7] 5 rfl c607

theorem c609 : goal 26 66979299 6 10 3 3 4 [384, 66, 1025, 288, 224, 7] :=
  @splitRule 26 66979299 6 9 3 3 4 [384, 66, 1025, 288, 224, 7] 32 (by decide +kernel) p423 p424

theorem c610 : goal 26 67061223 6 9 2 2 4 [132096, 81924, 384, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67061223 6 8 2 2 4 [132096, 81924, 384, 66, 1025, 288, 224, 7] 16385 (by decide +kernel) p426 p427

theorem c611 : goal 26 67061223 6 10 2 2 4 [81924, 384, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67061223 6 9 2 2 4 [81924, 384, 66, 1025, 288, 224, 7] 132096 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p425 (by decide) (by decide) (by decide)) c610

theorem c612 : goal 26 67061223 6 11 4 3 4 [384, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67061223 6 10 4 3 4 [384, 66, 1025, 288, 224, 7] 81924 (by decide +kernel) c609 (expand (k' := 3) (z' := 2) (w' := 4) c611 (by decide) (by decide) (by decide))

theorem c613 : goal 26 67063271 7 11 4 3 4 [384, 18432, 14336, 66, 1025, 288, 224, 7] :=
  @pinRule 26 67063271 6 11 4 3 4 [384, 18432, 14336, 66, 1025, 288, 224, 7] 11 rfl c612

theorem c614 : goal 26 67024359 6 10 4 3 4 [45056, 384, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67024359 6 9 4 3 4 [45056, 384, 66, 1025, 288, 224, 7] 36 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p428 (by decide) (by decide) (by decide)) p429

theorem c615 : goal 26 67026407 7 10 4 3 4 [45056, 384, 18432, 14336, 66, 1025, 288, 224, 7] :=
  @pinRule 26 67026407 6 10 4 3 4 [45056, 384, 18432, 14336, 66, 1025, 288, 224, 7] 11 rfl c614

theorem c616 : goal 26 67108327 7 10 4 3 4 [81920, 45056, 384, 18432, 14336, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 9 4 3 4 [81920, 45056, 384, 18432, 14336, 66, 1025, 288, 224, 7] 2080 (by decide +kernel) p430 (expand (k' := 4) (z' := 3) (w' := 4) p431 (by decide) (by decide) (by decide))

theorem c617 : goal 26 67108327 7 11 4 3 4 [45056, 384, 18432, 14336, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 10 4 3 4 [45056, 384, 18432, 14336, 66, 1025, 288, 224, 7] 81920 (by decide +kernel) c615 c616

theorem c618 : goal 26 67108327 7 12 5 4 4 [384, 18432, 14336, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 11 5 4 4 [384, 18432, 14336, 66, 1025, 288, 224, 7] 45056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c613 (by decide) (by decide) (by decide)) c617

theorem c619 : goal 26 67108327 7 13 5 4 4 [18432, 14336, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 12 5 4 4 [18432, 14336, 66, 1025, 288, 224, 7] 384 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c608 (by decide) (by decide) (by decide)) c618

theorem c620 : goal 26 67108327 7 14 6 5 4 [14336, 66, 1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 13 6 5 4 [14336, 66, 1025, 288, 224, 7] 18432 (by decide +kernel) c604 (expand (k' := 6) (z' := 5) (w' := 4) c619 (by decide) (by decide) (by decide))

theorem c621 : goal 26 67108327 7 15 7 6 4 [66, 1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 14 7 6 4 [66, 1025, 288, 224, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c597 (by decide) (by decide) (by decide)) c620

theorem c622 : goal 26 67108327 7 16 7 7 4 [1025, 288, 224, 7] :=
  @splitRule 26 67108327 7 15 7 7 4 [1025, 288, 224, 7] 66 (by decide +kernel) c580 (expand (k' := 7) (z' := 7) (w' := 4) c621 (by decide) (by decide) (by decide))

theorem c623 : goal 26 67108327 7 17 7 7 4 [288, 224, 7] :=
  @splitRule 26 67108327 7 16 7 7 4 [288, 224, 7] 1025 (by decide +kernel) (expand (k' := 7) (z' := 7) (w' := 4) c556 (by decide) (by decide) (by decide)) c622

theorem c624 : goal 26 67108335 8 17 7 7 4 [288, 224, 24, 9, 7] :=
  @pinRule 26 67108335 7 17 7 7 4 [288, 224, 24, 9, 7] 3 rfl c623

theorem c625 : goal 26 67077048 6 12 3 3 4 [528, 288, 224, 24] :=
  @splitRule 26 67077048 6 11 3 3 4 [528, 288, 224, 24] 98304 (by decide +kernel) p433 (expand (k' := 3) (z' := 3) (w' := 4) p434 (by decide) (by decide) (by decide))

theorem c626 : goal 26 67093432 7 13 3 3 4 [49152, 528, 288, 224, 24] :=
  @pairRule 26 67093432 6 12 3 3 4 [49152, 528, 288, 224, 24] 14 15 (by decide) rfl c625

theorem c627 : goal 26 67093432 7 14 3 3 4 [528, 288, 224, 24] :=
  @splitRule 26 67093432 7 13 3 3 4 [528, 288, 224, 24] 49152 (by decide +kernel) p432 c626

theorem c628 : goal 26 66993080 7 9 2 1 4 [524800, 4224, 264192, 131080, 14336, 528, 288, 224, 24] :=
  @splitRule 26 66993080 7 8 2 1 4 [524800, 4224, 264192, 131080, 14336, 528, 288, 224, 24] 8448 (by decide +kernel) p439 p440

theorem c629 : goal 26 66993080 7 10 2 2 4 [4224, 264192, 131080, 14336, 528, 288, 224, 24] :=
  @splitRule 26 66993080 7 9 2 2 4 [4224, 264192, 131080, 14336, 528, 288, 224, 24] 524800 (by decide +kernel) p438 (expand (k' := 2) (z' := 2) (w' := 4) c628 (by decide) (by decide) (by decide))

theorem c630 : goal 26 66993080 7 11 3 3 4 [264192, 131080, 14336, 528, 288, 224, 24] :=
  @splitRule 26 66993080 7 10 3 3 4 [264192, 131080, 14336, 528, 288, 224, 24] 4224 (by decide +kernel) p437 (expand (k' := 3) (z' := 3) (w' := 4) c629 (by decide) (by decide) (by decide))

theorem c631 : goal 26 66993080 7 12 3 3 4 [131080, 14336, 528, 288, 224, 24] :=
  @splitRule 26 66993080 7 11 3 3 4 [131080, 14336, 528, 288, 224, 24] 264192 (by decide +kernel) p436 c630

theorem c632 : goal 26 66993080 7 13 3 3 4 [14336, 528, 288, 224, 24] :=
  @splitRule 26 66993080 7 12 3 3 4 [14336, 528, 288, 224, 24] 131080 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p435 (by decide) (by decide) (by decide)) c631

theorem c633 : goal 26 66714528 6 10 2 1 4 [526336, 640, 114688, 14336, 288, 224] :=
  @splitRule 26 66714528 6 9 2 1 4 [526336, 640, 114688, 14336, 288, 224] 1064960 (by decide +kernel) p442 p443

theorem c634 : goal 26 66714528 6 11 2 1 4 [640, 114688, 14336, 288, 224] :=
  @splitRule 26 66714528 6 10 2 1 4 [640, 114688, 14336, 288, 224] 526336 (by decide +kernel) p441 c633

theorem c635 : goal 26 66714528 6 12 2 1 4 [114688, 14336, 288, 224] :=
  @splitRule 26 66714528 6 11 2 1 4 [114688, 14336, 288, 224] 640 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p389 (by decide) (by decide) (by decide)) c634

theorem c636 : goal 26 66714544 7 12 2 1 4 [114688, 14336, 528, 288, 224, 24] :=
  @pinRule 26 66714544 6 12 2 1 4 [114688, 14336, 528, 288, 224, 24] 4 rfl c635

theorem c637 : goal 26 65403832 7 10 2 2 4 [2097664, 393224, 114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 65403832 7 9 2 2 4 [2097664, 393224, 114688, 14336, 528, 288, 224, 24] 262272 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p445 (by decide) (by decide) (by decide)) p446

theorem c638 : goal 26 65403832 7 11 2 2 4 [393224, 114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 65403832 7 10 2 2 4 [393224, 114688, 14336, 528, 288, 224, 24] 2097664 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p444 (by decide) (by decide) (by decide)) c637

theorem c639 : goal 26 67101464 5 9 3 3 4 [1703936, 393224, 114688, 528, 24] :=
  @splitRule 26 67101464 5 8 3 3 4 [1703936, 393224, 114688, 528, 24] 262656 (by decide +kernel) p447 (expand (k' := 3) (z' := 3) (w' := 4) p448 (by decide) (by decide) (by decide))

theorem c640 : goal 26 67105560 6 10 3 3 4 [1703936, 393224, 114688, 14336, 528, 24] :=
  @pairRule 26 67105560 5 9 3 3 4 [1703936, 393224, 114688, 14336, 528, 24] 12 13 (by decide) rfl c639

theorem c641 : goal 26 67105592 7 10 3 3 4 [1703936, 393224, 114688, 14336, 528, 288, 224, 24] :=
  @pinRule 26 67105592 6 10 3 3 4 [1703936, 393224, 114688, 14336, 528, 288, 224, 24] 5 rfl c640

theorem c642 : goal 26 67107768 7 9 3 2 4 [20480, 2176, 1703936, 393224, 114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 67107768 7 8 3 2 4 [20480, 2176, 1703936, 393224, 114688, 14336, 528, 288, 224, 24] 262152 (by decide +kernel) p450 p451

theorem c643 : goal 26 67107768 7 10 3 3 4 [2176, 1703936, 393224, 114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 67107768 7 9 3 3 4 [2176, 1703936, 393224, 114688, 14336, 528, 288, 224, 24] 20480 (by decide +kernel) p449 (expand (k' := 3) (z' := 3) (w' := 4) c642 (by decide) (by decide) (by decide))

theorem c644 : goal 26 67107768 7 11 3 3 4 [1703936, 393224, 114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 67107768 7 10 3 3 4 [1703936, 393224, 114688, 14336, 528, 288, 224, 24] 2176 (by decide +kernel) c641 c643

theorem c645 : goal 26 67107768 7 12 4 4 4 [393224, 114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 67107768 7 11 4 4 4 [393224, 114688, 14336, 528, 288, 224, 24] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c638 (by decide) (by decide) (by decide)) c644

theorem c646 : goal 26 67107768 7 13 5 5 4 [114688, 14336, 528, 288, 224, 24] :=
  @splitRule 26 67107768 7 12 5 5 4 [114688, 14336, 528, 288, 224, 24] 393224 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c636 (by decide) (by decide) (by decide)) c645

theorem c647 : goal 26 67107768 7 14 6 6 4 [14336, 528, 288, 224, 24] :=
  @splitRule 26 67107768 7 13 6 6 4 [14336, 528, 288, 224, 24] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c632 (by decide) (by decide) (by decide)) c646

theorem c648 : goal 26 67107768 7 15 7 7 4 [528, 288, 224, 24] :=
  @splitRule 26 67107768 7 14 7 7 4 [528, 288, 224, 24] 14336 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c627 (by decide) (by decide) (by decide)) c647

theorem c649 : goal 26 67107769 8 15 7 7 4 [528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67107769 7 15 7 7 4 [528, 288, 224, 24, 9, 7] 0 rfl c648

theorem c650 : goal 26 67077549 7 10 3 3 4 [132096, 65544, 32896, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67077549 7 9 3 3 4 [132096, 65544, 32896, 1028, 288, 224, 9, 7] 327680 (by decide +kernel) p455 (expand (k' := 3) (z' := 3) (w' := 4) p456 (by decide) (by decide) (by decide))

theorem c651 : goal 26 67077549 7 11 3 3 4 [65544, 32896, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67077549 7 10 3 3 4 [65544, 32896, 1028, 288, 224, 9, 7] 132096 (by decide +kernel) p454 c650

theorem c652 : goal 26 67077549 7 12 3 3 4 [32896, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67077549 7 11 3 3 4 [32896, 1028, 288, 224, 9, 7] 65544 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p453 (by decide) (by decide) (by decide)) c651

theorem c653 : goal 26 67077549 7 13 3 3 4 [1028, 288, 224, 9, 7] :=
  @splitRule 26 67077549 7 12 3 3 4 [1028, 288, 224, 9, 7] 32896 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p452 (by decide) (by decide) (by decide)) c652

theorem c654 : goal 26 67061165 6 9 3 2 4 [262152, 212992, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67061165 6 8 3 2 4 [262152, 212992, 1028, 288, 224, 9, 7] 1573888 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p459 (by decide) (by decide) (by decide)) p460

theorem c655 : goal 26 67061165 6 10 3 2 4 [212992, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67061165 6 9 3 2 4 [212992, 1028, 288, 224, 9, 7] 262152 (by decide +kernel) p458 c654

theorem c656 : goal 26 67061165 6 11 4 3 4 [1028, 288, 224, 9, 7] :=
  @splitRule 26 67061165 6 10 4 3 4 [1028, 288, 224, 9, 7] 212992 (by decide +kernel) p457 c655

theorem c657 : goal 26 67069357 7 12 4 3 4 [28672, 1028, 288, 224, 9, 7] :=
  @pairRule 26 67069357 6 11 4 3 4 [28672, 1028, 288, 224, 9, 7] 13 14 (by decide) rfl c656

theorem c658 : goal 26 67097869 6 9 3 2 4 [262152, 196864, 36864, 28672, 1028, 9, 7] :=
  @splitRule 26 67097869 6 8 3 2 4 [262152, 196864, 36864, 28672, 1028, 9, 7] 1573888 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p463 (by decide) (by decide) (by decide)) p464

theorem c659 : goal 26 67097869 6 10 3 2 4 [196864, 36864, 28672, 1028, 9, 7] :=
  @splitRule 26 67097869 6 9 3 2 4 [196864, 36864, 28672, 1028, 9, 7] 262152 (by decide +kernel) p462 c658

theorem c660 : goal 26 67097869 6 11 4 3 4 [36864, 28672, 1028, 9, 7] :=
  @splitRule 26 67097869 6 10 4 3 4 [36864, 28672, 1028, 9, 7] 196864 (by decide +kernel) p461 c659

theorem c661 : goal 26 67097901 7 11 4 3 4 [36864, 28672, 1028, 288, 224, 9, 7] :=
  @pinRule 26 67097901 6 11 4 3 4 [36864, 28672, 1028, 288, 224, 9, 7] 5 rfl c660

theorem c662 : goal 26 67106221 7 9 3 2 4 [393472, 65544, 8320, 36864, 28672, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67106221 7 8 3 2 4 [393472, 65544, 8320, 36864, 28672, 1028, 288, 224, 9, 7] 33792 (by decide +kernel) p467 (expand (k' := 3) (z' := 2) (w' := 4) p468 (by decide) (by decide) (by decide))

theorem c663 : goal 26 67106221 7 10 4 3 4 [65544, 8320, 36864, 28672, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67106221 7 9 4 3 4 [65544, 8320, 36864, 28672, 1028, 288, 224, 9, 7] 393472 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p466 (by decide) (by decide) (by decide)) c662

theorem c664 : goal 26 67106221 7 11 4 3 4 [8320, 36864, 28672, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67106221 7 10 4 3 4 [8320, 36864, 28672, 1028, 288, 224, 9, 7] 65544 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p465 (by decide) (by decide) (by decide)) c663

theorem c665 : goal 26 67106221 7 12 4 3 4 [36864, 28672, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67106221 7 11 4 3 4 [36864, 28672, 1028, 288, 224, 9, 7] 8320 (by decide +kernel) c661 c664

theorem c666 : goal 26 67106221 7 13 4 3 4 [28672, 1028, 288, 224, 9, 7] :=
  @splitRule 26 67106221 7 12 4 3 4 [28672, 1028, 288, 224, 9, 7] 36864 (by decide +kernel) c657 c665

theorem c667 : goal 26 67106221 7 14 5 4 4 [1028, 288, 224, 9, 7] :=
  @splitRule 26 67106221 7 13 5 4 4 [1028, 288, 224, 9, 7] 28672 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c653 (by decide) (by decide) (by decide)) c666

theorem c668 : goal 26 67106237 8 14 5 4 4 [1028, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67106237 7 14 5 4 4 [1028, 528, 288, 224, 24, 9, 7] 4 rfl c667

theorem c669 : goal 26 67103136 5 10 4 3 4 [34816, 26624, 288, 224] :=
  @splitRule 26 67103136 5 9 4 3 4 [34816, 26624, 288, 224] 8320 (by decide +kernel) p470 (expand (k' := 4) (z' := 3) (w' := 4) p471 (by decide) (by decide) (by decide))

theorem c670 : goal 26 67103136 5 11 4 3 4 [26624, 288, 224] :=
  @splitRule 26 67103136 5 10 4 3 4 [26624, 288, 224] 34816 (by decide +kernel) p469 c669

theorem c671 : goal 26 67103136 5 12 5 4 4 [288, 224] :=
  @splitRule 26 67103136 5 11 5 4 4 [288, 224] 26624 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p364 (by decide) (by decide) (by decide)) c670

theorem c672 : goal 26 67103648 6 12 5 4 4 [2560, 528, 288, 224] :=
  @pinRule 26 67103648 5 12 5 4 4 [2560, 528, 288, 224] 9 rfl c671

theorem c673 : goal 26 67084048 5 9 3 3 4 [394240, 98560, 5136, 2560, 528] :=
  @splitRule 26 67084048 5 8 3 3 4 [394240, 98560, 5136, 2560, 528] 6144 (by decide +kernel) p474 (expand (k' := 3) (z' := 3) (w' := 4) p475 (by decide) (by decide) (by decide))

theorem c674 : goal 26 67084048 5 10 4 4 4 [98560, 5136, 2560, 528] :=
  @splitRule 26 67084048 5 9 4 4 4 [98560, 5136, 2560, 528] 394240 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p473 (by decide) (by decide) (by decide)) c673

theorem c675 : goal 26 67084048 5 11 5 5 4 [5136, 2560, 528] :=
  @splitRule 26 67084048 5 10 5 5 4 [5136, 2560, 528] 98560 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) p472 (by decide) (by decide) (by decide)) c674

theorem c676 : goal 26 67084080 6 11 5 5 4 [5136, 2560, 528, 288, 224] :=
  @pinRule 26 67084080 5 11 5 5 4 [5136, 2560, 528, 288, 224] 5 rfl c675

theorem c677 : goal 26 67010192 5 9 3 3 4 [394240, 24704, 5136, 2560, 528] :=
  @splitRule 26 67010192 5 8 3 3 4 [394240, 24704, 5136, 2560, 528] 6144 (by decide +kernel) p477 (expand (k' := 3) (z' := 3) (w' := 4) p478 (by decide) (by decide) (by decide))

theorem c678 : goal 26 67010192 5 10 4 4 4 [24704, 5136, 2560, 528] :=
  @splitRule 26 67010192 5 9 4 4 4 [24704, 5136, 2560, 528] 394240 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) p476 (by decide) (by decide) (by decide)) c677

theorem c679 : goal 26 67010224 6 10 4 4 4 [24704, 5136, 2560, 528, 288, 224] :=
  @pinRule 26 67010224 5 10 4 4 4 [24704, 5136, 2560, 528, 288, 224] 5 rfl c678

theorem c680 : goal 26 67098032 5 9 4 3 4 [98560, 24704, 5136, 288, 224] :=
  @splitRule 26 67098032 5 8 4 3 4 [98560, 24704, 5136, 288, 224] 409600 (by decide +kernel) p479 (expand (k' := 3) (z' := 2) (w' := 4) p480 (by decide) (by decide) (by decide))

theorem c681 : goal 26 67098544 6 9 4 3 4 [98560, 24704, 5136, 2560, 528, 288, 224] :=
  @pinRule 26 67098544 5 9 4 3 4 [98560, 24704, 5136, 2560, 528, 288, 224] 9 rfl c680

theorem c682 : goal 26 67108784 6 9 4 3 4 [10240, 98560, 24704, 5136, 2560, 528, 288, 224] :=
  @splitRule 26 67108784 6 8 4 3 4 [10240, 98560, 24704, 5136, 2560, 528, 288, 224] 8192 (by decide +kernel) p481 (expand (k' := 4) (z' := 3) (w' := 4) p482 (by decide) (by decide) (by decide))

theorem c683 : goal 26 67108784 6 10 4 3 4 [98560, 24704, 5136, 2560, 528, 288, 224] :=
  @splitRule 26 67108784 6 9 4 3 4 [98560, 24704, 5136, 2560, 528, 288, 224] 10240 (by decide +kernel) c681 c682

theorem c684 : goal 26 67108784 6 11 5 4 4 [24704, 5136, 2560, 528, 288, 224] :=
  @splitRule 26 67108784 6 10 5 4 4 [24704, 5136, 2560, 528, 288, 224] 98560 (by decide +kernel) c679 c683

theorem c685 : goal 26 67108784 6 12 6 5 4 [5136, 2560, 528, 288, 224] :=
  @splitRule 26 67108784 6 11 6 5 4 [5136, 2560, 528, 288, 224] 24704 (by decide +kernel) c676 c684

theorem c686 : goal 26 67108784 6 13 7 6 4 [2560, 528, 288, 224] :=
  @splitRule 26 67108784 6 12 7 6 4 [2560, 528, 288, 224] 5136 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c672 (by decide) (by decide) (by decide)) c685

theorem c687 : goal 26 67108792 7 13 7 6 4 [2560, 528, 288, 224, 24, 9] :=
  @pinRule 26 67108792 6 13 7 6 4 [2560, 528, 288, 224, 24, 9] 3 rfl c686

theorem c688 : goal 26 67108796 8 13 7 6 4 [2560, 1028, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67108796 7 13 7 6 4 [2560, 1028, 528, 288, 224, 24, 9, 7] 2 rfl c687

theorem c689 : goal 26 67107232 4 9 6 4 4 [30720, 288, 224] :=
  @splitRule 26 67107232 4 8 6 4 4 [30720, 288, 224] 229504 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p484 (by decide) (by decide) (by decide)) p485

theorem c690 : goal 26 67107232 4 10 7 5 4 [288, 224] :=
  @splitRule 26 67107232 4 9 7 5 4 [288, 224] 30720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p483 (by decide) (by decide) (by decide)) c689

theorem c691 : goal 26 67107744 5 11 7 5 4 [2560, 288, 224] :=
  @pairRule 26 67107744 4 10 7 5 4 [2560, 288, 224] 9 11 (by decide) rfl c690

theorem c692 : goal 26 67107760 6 11 7 5 4 [2560, 528, 288, 224, 24] :=
  @pinRule 26 67107760 5 11 7 5 4 [2560, 528, 288, 224, 24] 4 rfl c691

theorem c693 : goal 26 67107600 4 9 6 4 4 [28928, 2560, 528] :=
  @splitRule 26 67107600 4 8 6 4 4 [28928, 2560, 528] 229392 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p487 (by decide) (by decide) (by decide)) p488

theorem c694 : goal 26 67107600 4 10 7 5 4 [2560, 528] :=
  @splitRule 26 67107600 4 9 7 5 4 [2560, 528] 28928 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p486 (by decide) (by decide) (by decide)) c693

theorem c695 : goal 26 67107632 5 10 7 5 4 [2560, 528, 288, 224] :=
  @pinRule 26 67107632 4 10 7 5 4 [2560, 528, 288, 224] 5 rfl c694

theorem c696 : goal 26 67107640 6 10 7 5 4 [1032, 2560, 528, 288, 224, 24] :=
  @pinRule 26 67107640 5 10 7 5 4 [1032, 2560, 528, 288, 224, 24] 3 rfl c695

theorem c697 : goal 26 67108256 4 9 6 4 4 [1152, 288, 224] :=
  @splitRule 26 67108256 4 8 6 4 4 [1152, 288, 224] 6400 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p489 (by decide) (by decide) (by decide)) p490

theorem c698 : goal 26 67108768 5 9 6 4 4 [1152, 2560, 528, 288, 224] :=
  @pinRule 26 67108768 4 9 6 4 4 [1152, 2560, 528, 288, 224] 9 rfl c697

theorem c699 : goal 26 67108776 6 9 6 4 4 [1152, 1032, 2560, 528, 288, 224, 24] :=
  @pinRule 26 67108776 5 9 6 4 4 [1152, 1032, 2560, 528, 288, 224, 24] 3 rfl c698

theorem c700 : goal 26 67108792 6 10 6 4 4 [1152, 1032, 2560, 528, 288, 224, 24] :=
  @splitRule 26 67108792 6 9 6 4 4 [1152, 1032, 2560, 528, 288, 224, 24] 16 (by decide +kernel) c699 (expand (k' := 6) (z' := 4) (w' := 4) p491 (by decide) (by decide) (by decide))

theorem c701 : goal 26 67108792 6 11 7 5 4 [1032, 2560, 528, 288, 224, 24] :=
  @splitRule 26 67108792 6 10 7 5 4 [1032, 2560, 528, 288, 224, 24] 1152 (by decide +kernel) c696 (expand (k' := 7) (z' := 5) (w' := 4) c700 (by decide) (by decide) (by decide))

theorem c702 : goal 26 67108792 6 12 7 5 4 [2560, 528, 288, 224, 24] :=
  @splitRule 26 67108792 6 11 7 5 4 [2560, 528, 288, 224, 24] 1032 (by decide +kernel) c692 c701

theorem c703 : goal 26 67108796 7 13 7 5 4 [2560, 1028, 528, 288, 224, 24] :=
  @pairRule 26 67108796 6 12 7 5 4 [2560, 1028, 528, 288, 224, 24] 2 10 (by decide) rfl c702

theorem c704 : goal 26 67108797 8 13 7 5 4 [1, 2560, 1028, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67108797 7 13 7 5 4 [1, 2560, 1028, 528, 288, 224, 24, 9, 7] 0 rfl c703

theorem c705 : goal 26 67108797 8 14 7 6 4 [2560, 1028, 528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108797 8 13 7 6 4 [2560, 1028, 528, 288, 224, 24, 9, 7] 1 (by decide +kernel) c688 (expand (k' := 7) (z' := 6) (w' := 4) c704 (by decide) (by decide) (by decide))

theorem c706 : goal 26 67108797 8 15 7 6 4 [1028, 528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108797 8 14 7 6 4 [1028, 528, 288, 224, 24, 9, 7] 2560 (by decide +kernel) (expand (k' := 7) (z' := 6) (w' := 4) c668 (by decide) (by decide) (by decide)) c705

theorem c707 : goal 26 67108797 8 16 7 7 4 [528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108797 8 15 7 7 4 [528, 288, 224, 24, 9, 7] 1028 (by decide +kernel) c649 (expand (k' := 7) (z' := 7) (w' := 4) c706 (by decide) (by decide) (by decide))

theorem c708 : goal 26 66847215 6 11 3 3 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 66847215 6 10 3 3 4 [66, 288, 224, 9, 7] 8 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p493 (by decide) (by decide) (by decide)) p494

theorem c709 : goal 26 66978287 7 12 3 3 4 [393216, 66, 288, 224, 9, 7] :=
  @pairRule 26 66978287 6 11 3 3 4 [393216, 66, 288, 224, 9, 7] 17 18 (by decide) rfl c708

theorem c710 : goal 26 66978287 7 13 3 3 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 66978287 7 12 3 3 4 [66, 288, 224, 9, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p492 (by decide) (by decide) (by decide)) c709

theorem c711 : goal 26 66912751 6 9 3 2 4 [65540, 851968, 66, 288, 224, 9, 7] :=
  @splitRule 26 66912751 6 8 3 2 4 [65540, 851968, 66, 288, 224, 9, 7] 384 (by decide +kernel) p497 (expand (k' := 3) (z' := 2) (w' := 4) p498 (by decide) (by decide) (by decide))

theorem c712 : goal 26 66912751 6 10 3 2 4 [851968, 66, 288, 224, 9, 7] :=
  @splitRule 26 66912751 6 9 3 2 4 [851968, 66, 288, 224, 9, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p496 (by decide) (by decide) (by decide)) c711

theorem c713 : goal 26 66912751 6 11 4 3 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 66912751 6 10 4 3 4 [66, 288, 224, 9, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p495 (by decide) (by decide) (by decide)) c712

theorem c714 : goal 26 66945519 7 12 4 3 4 [114688, 66, 288, 224, 9, 7] :=
  @pairRule 26 66945519 6 11 4 3 4 [114688, 66, 288, 224, 9, 7] 15 16 (by decide) rfl c713

theorem c715 : goal 26 66978287 6 9 3 2 4 [131076, 917504, 66, 288, 224, 9, 7] :=
  @splitRule 26 66978287 6 8 3 2 4 [131076, 917504, 66, 288, 224, 9, 7] 384 (by decide +kernel) p500 (expand (k' := 3) (z' := 2) (w' := 4) p501 (by decide) (by decide) (by decide))

theorem c716 : goal 26 66978287 6 10 3 2 4 [917504, 66, 288, 224, 9, 7] :=
  @splitRule 26 66978287 6 9 3 2 4 [917504, 66, 288, 224, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p499 (by decide) (by decide) (by decide)) c715

theorem c717 : goal 26 66978287 6 11 4 3 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 66978287 6 10 4 3 4 [66, 288, 224, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p495 (by decide) (by decide) (by decide)) c716

theorem c718 : goal 26 66994671 7 11 4 3 4 [147456, 114688, 66, 288, 224, 9, 7] :=
  @pinRule 26 66994671 6 11 4 3 4 [147456, 114688, 66, 288, 224, 9, 7] 14 rfl c717

theorem c719 : goal 26 67043823 5 9 4 3 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 67043823 5 8 4 3 4 [66, 288, 224, 9, 7] 136 (by decide +kernel) p502 (expand (k' := 4) (z' := 3) (w' := 4) p503 (by decide) (by decide) (by decide))

theorem c720 : goal 26 67060207 6 10 4 3 4 [147456, 66, 288, 224, 9, 7] :=
  @pairRule 26 67060207 5 9 4 3 4 [147456, 66, 288, 224, 9, 7] 14 17 (by decide) rfl c719

theorem c721 : goal 26 67092975 7 11 4 3 4 [98304, 147456, 114688, 66, 288, 224, 9, 7] :=
  @pairRule 26 67092975 6 10 4 3 4 [98304, 147456, 114688, 66, 288, 224, 9, 7] 15 16 (by decide) rfl c720

theorem c722 : goal 26 67092975 7 12 4 3 4 [147456, 114688, 66, 288, 224, 9, 7] :=
  @splitRule 26 67092975 7 11 4 3 4 [147456, 114688, 66, 288, 224, 9, 7] 98304 (by decide +kernel) c718 c721

theorem c723 : goal 26 67092975 7 13 4 3 4 [114688, 66, 288, 224, 9, 7] :=
  @splitRule 26 67092975 7 12 4 3 4 [114688, 66, 288, 224, 9, 7] 147456 (by decide +kernel) c714 c722

theorem c724 : goal 26 67092975 7 14 5 4 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 67092975 7 13 5 4 4 [66, 288, 224, 9, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c710 (by decide) (by decide) (by decide)) c723

theorem c725 : goal 26 67043819 6 10 2 2 4 [65544, 66, 288, 224, 9, 7] :=
  @splitRule 26 67043819 6 9 2 2 4 [65544, 66, 288, 224, 9, 7] 196608 (by decide +kernel) p505 p506

theorem c726 : goal 26 67043819 6 11 2 2 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 67043819 6 10 2 2 4 [66, 288, 224, 9, 7] 65544 (by decide +kernel) p504 c725

theorem c727 : goal 26 67084783 6 9 4 2 4 [65538, 384, 40964, 66, 288, 224, 9, 7] :=
  @splitRule 26 67084783 6 8 4 2 4 [65538, 384, 40964, 66, 288, 224, 9, 7] 131104 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p509 (by decide) (by decide) (by decide)) p510

theorem c728 : goal 26 67084783 6 10 4 3 4 [384, 40964, 66, 288, 224, 9, 7] :=
  @splitRule 26 67084783 6 9 4 3 4 [384, 40964, 66, 288, 224, 9, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p508 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c727 (by decide) (by decide) (by decide))

theorem c729 : goal 26 67084783 6 11 5 4 4 [40964, 66, 288, 224, 9, 7] :=
  @splitRule 26 67084783 6 10 5 4 4 [40964, 66, 288, 224, 9, 7] 384 (by decide +kernel) p507 (expand (k' := 5) (z' := 4) (w' := 4) c728 (by decide) (by decide) (by decide))

theorem c730 : goal 26 67084783 6 12 6 5 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 67084783 6 11 6 5 4 [66, 288, 224, 9, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c726 (by decide) (by decide) (by decide)) c729

theorem c731 : goal 26 67088879 7 13 6 5 4 [14336, 66, 288, 224, 9, 7] :=
  @pairRule 26 67088879 6 12 6 5 4 [14336, 66, 288, 224, 9, 7] 12 13 (by decide) rfl c730

theorem c732 : goal 26 67092962 5 11 4 3 4 [66, 288, 224] :=
  @splitRule 26 67092962 5 10 4 3 4 [66, 288, 224] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p511 (by decide) (by decide) (by decide)) p512

theorem c733 : goal 26 67095010 6 11 4 3 4 [18432, 14336, 66, 288, 224] :=
  @pinRule 26 67095010 5 11 4 3 4 [18432, 14336, 66, 288, 224] 11 rfl c732

theorem c734 : goal 26 67107298 6 12 5 3 4 [18432, 14336, 66, 288, 224] :=
  @splitRule 26 67107298 6 11 5 3 4 [18432, 14336, 66, 288, 224] 12288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c733 (by decide) (by decide) (by decide)) p513

theorem c735 : goal 26 67107299 7 12 5 3 4 [18432, 14336, 66, 288, 224, 9, 7] :=
  @pinRule 26 67107299 6 12 5 3 4 [18432, 14336, 66, 288, 224, 9, 7] 0 rfl c734

theorem c736 : goal 26 66978159 6 10 3 3 4 [12, 66, 288, 224, 9, 7] :=
  @splitRule 26 66978159 6 9 3 3 4 [12, 66, 288, 224, 9, 7] 1 (by decide +kernel) p514 p515

theorem c737 : goal 26 67060207 6 9 2 2 4 [131328, 82048, 12, 66, 288, 224, 9, 7] :=
  @splitRule 26 67060207 6 8 2 2 4 [131328, 82048, 12, 66, 288, 224, 9, 7] 16416 (by decide +kernel) p517 p518

theorem c738 : goal 26 67060207 6 10 2 2 4 [82048, 12, 66, 288, 224, 9, 7] :=
  @splitRule 26 67060207 6 9 2 2 4 [82048, 12, 66, 288, 224, 9, 7] 131328 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p516 (by decide) (by decide) (by decide)) c737

theorem c739 : goal 26 67060207 6 11 4 3 4 [12, 66, 288, 224, 9, 7] :=
  @splitRule 26 67060207 6 10 4 3 4 [12, 66, 288, 224, 9, 7] 82048 (by decide +kernel) c736 (expand (k' := 3) (z' := 2) (w' := 4) c738 (by decide) (by decide) (by decide))

theorem c740 : goal 26 67062255 7 11 4 3 4 [12, 18432, 14336, 66, 288, 224, 9, 7] :=
  @pinRule 26 67062255 6 11 4 3 4 [12, 18432, 14336, 66, 288, 224, 9, 7] 11 rfl c739

theorem c741 : goal 26 67023343 6 10 4 3 4 [45056, 12, 66, 288, 224, 9, 7] :=
  @splitRule 26 67023343 6 9 4 3 4 [45056, 12, 66, 288, 224, 9, 7] 129 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p519 (by decide) (by decide) (by decide)) p520

theorem c742 : goal 26 67025391 7 10 4 3 4 [45056, 12, 18432, 14336, 66, 288, 224, 9, 7] :=
  @pinRule 26 67025391 6 10 4 3 4 [45056, 12, 18432, 14336, 66, 288, 224, 9, 7] 11 rfl c741

theorem c743 : goal 26 67107311 7 10 4 3 4 [81920, 45056, 12, 18432, 14336, 66, 288, 224, 9, 7] :=
  @splitRule 26 67107311 7 9 4 3 4 [81920, 45056, 12, 18432, 14336, 66, 288, 224, 9, 7] 2049 (by decide +kernel) p521 (expand (k' := 4) (z' := 3) (w' := 4) p522 (by decide) (by decide) (by decide))

theorem c744 : goal 26 67107311 7 11 4 3 4 [45056, 12, 18432, 14336, 66, 288, 224, 9, 7] :=
  @splitRule 26 67107311 7 10 4 3 4 [45056, 12, 18432, 14336, 66, 288, 224, 9, 7] 81920 (by decide +kernel) c742 c743

theorem c745 : goal 26 67107311 7 12 5 4 4 [12, 18432, 14336, 66, 288, 224, 9, 7] :=
  @splitRule 26 67107311 7 11 5 4 4 [12, 18432, 14336, 66, 288, 224, 9, 7] 45056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c740 (by decide) (by decide) (by decide)) c744

theorem c746 : goal 26 67107311 7 13 5 4 4 [18432, 14336, 66, 288, 224, 9, 7] :=
  @splitRule 26 67107311 7 12 5 4 4 [18432, 14336, 66, 288, 224, 9, 7] 12 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c735 (by decide) (by decide) (by decide)) c745

theorem c747 : goal 26 67107311 7 14 6 5 4 [14336, 66, 288, 224, 9, 7] :=
  @splitRule 26 67107311 7 13 6 5 4 [14336, 66, 288, 224, 9, 7] 18432 (by decide +kernel) c731 (expand (k' := 6) (z' := 5) (w' := 4) c746 (by decide) (by decide) (by decide))

theorem c748 : goal 26 67107311 7 15 7 6 4 [66, 288, 224, 9, 7] :=
  @splitRule 26 67107311 7 14 7 6 4 [66, 288, 224, 9, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c724 (by decide) (by decide) (by decide)) c747

theorem c749 : goal 26 67107327 8 15 7 6 4 [66, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67107327 7 15 7 6 4 [66, 528, 288, 224, 24, 9, 7] 4 rfl c748

theorem c750 : goal 26 67100743 5 11 5 4 4 [57344, 66, 7] :=
  @splitRule 26 67100743 5 10 5 4 4 [57344, 66, 7] 73728 (by decide +kernel) p524 p525

theorem c751 : goal 26 67100743 5 12 6 5 4 [66, 7] :=
  @splitRule 26 67100743 5 11 6 5 4 [66, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p523 (by decide) (by decide) (by decide)) c750

theorem c752 : goal 26 67100775 6 12 6 5 4 [66, 288, 224, 7] :=
  @pinRule 26 67100775 5 12 6 5 4 [66, 288, 224, 7] 5 rfl c751

theorem c753 : goal 26 66977895 5 10 2 2 4 [66, 224, 7] :=
  @splitRule 26 66977895 5 9 2 2 4 [66, 224, 7] 131073 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p526 (by decide) (by decide) (by decide)) p527

theorem c754 : goal 26 67092583 5 10 5 4 4 [114688, 66, 224, 7] :=
  @splitRule 26 67092583 5 9 5 4 4 [114688, 66, 224, 7] 393217 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p528 (by decide) (by decide) (by decide)) p529

theorem c755 : goal 26 67092583 5 11 6 5 4 [66, 224, 7] :=
  @splitRule 26 67092583 5 10 6 5 4 [66, 224, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c753 (by decide) (by decide) (by decide)) c754

theorem c756 : goal 26 67092839 6 11 6 5 4 [4352, 66, 288, 224, 7] :=
  @pinRule 26 67092839 5 11 6 5 4 [4352, 66, 288, 224, 7] 8 rfl c755

theorem c757 : goal 26 67100743 4 10 6 4 4 [66, 7] :=
  @splitRule 26 67100743 4 9 6 4 4 [66, 7] 57344 (by decide +kernel) p530 (expand (k' := 5) (z' := 3) (w' := 4) p531 (by decide) (by decide) (by decide))

theorem c758 : goal 26 67104839 5 10 6 4 4 [12288, 4352, 66, 7] :=
  @pinRule 26 67104839 4 10 6 4 4 [12288, 4352, 66, 7] 12 rfl c757

theorem c759 : goal 26 67104871 6 10 6 4 4 [12288, 4352, 66, 288, 224, 7] :=
  @pinRule 26 67104871 5 10 6 4 4 [12288, 4352, 66, 288, 224, 7] 5 rfl c758

theorem c760 : goal 26 67100775 4 9 6 4 4 [66, 224, 7] :=
  @splitRule 26 67100775 4 8 6 4 4 [66, 224, 7] 24577 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p532 (by decide) (by decide) (by decide)) p533

theorem c761 : goal 26 67104871 5 10 6 4 4 [12288, 66, 224, 7] :=
  @pairRule 26 67104871 4 9 6 4 4 [12288, 66, 224, 7] 12 13 (by decide) rfl c760

theorem c762 : goal 26 67105127 6 10 6 4 4 [256, 12288, 4352, 66, 288, 224, 7] :=
  @pinRule 26 67105127 5 10 6 4 4 [256, 12288, 4352, 66, 288, 224, 7] 8 rfl c761

theorem c763 : goal 26 67105127 6 11 6 4 4 [12288, 4352, 66, 288, 224, 7] :=
  @splitRule 26 67105127 6 10 6 4 4 [12288, 4352, 66, 288, 224, 7] 256 (by decide +kernel) c759 c762

theorem c764 : goal 26 67105127 6 12 6 5 4 [4352, 66, 288, 224, 7] :=
  @splitRule 26 67105127 6 11 6 5 4 [4352, 66, 288, 224, 7] 12288 (by decide +kernel) c756 (expand (k' := 6) (z' := 5) (w' := 4) c763 (by decide) (by decide) (by decide))

theorem c765 : goal 26 67105127 6 13 6 5 4 [66, 288, 224, 7] :=
  @splitRule 26 67105127 6 12 6 5 4 [66, 288, 224, 7] 4352 (by decide +kernel) c752 c764

theorem c766 : goal 26 67105135 7 13 6 5 4 [66, 288, 224, 24, 9, 7] :=
  @pinRule 26 67105135 6 13 6 5 4 [66, 288, 224, 24, 9, 7] 3 rfl c765

theorem c767 : goal 26 67092559 5 11 4 3 4 [66, 9, 7] :=
  @splitRule 26 67092559 5 10 4 3 4 [66, 9, 7] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p534 (by decide) (by decide) (by decide)) p535

theorem c768 : goal 26 67092575 6 11 4 3 4 [2064, 66, 24, 9, 7] :=
  @pinRule 26 67092575 5 11 4 3 4 [2064, 66, 24, 9, 7] 4 rfl c767

theorem c769 : goal 26 67102745 5 10 4 3 4 [10240, 2064, 24, 9] :=
  @splitRule 26 67102745 5 9 4 3 4 [10240, 2064, 24, 9] 16385 (by decide +kernel) p536 (expand (k' := 4) (z' := 3) (w' := 4) p537 (by decide) (by decide) (by decide))

theorem c770 : goal 26 67102747 6 10 4 3 4 [10240, 2064, 66, 24, 9, 7] :=
  @pinRule 26 67102747 5 10 4 3 4 [10240, 2064, 66, 24, 9, 7] 1 rfl c769

theorem c771 : goal 26 67102815 6 9 4 3 4 [16386, 68, 10240, 2064, 66, 24, 9, 7] :=
  @splitRule 26 67102815 6 8 4 3 4 [16386, 68, 10240, 2064, 66, 24, 9, 7] 4 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p539 (by decide) (by decide) (by decide)) p540

theorem c772 : goal 26 67102815 6 10 4 3 4 [68, 10240, 2064, 66, 24, 9, 7] :=
  @splitRule 26 67102815 6 9 4 3 4 [68, 10240, 2064, 66, 24, 9, 7] 16386 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p538 (by decide) (by decide) (by decide)) c771

theorem c773 : goal 26 67102815 6 11 4 3 4 [10240, 2064, 66, 24, 9, 7] :=
  @splitRule 26 67102815 6 10 4 3 4 [10240, 2064, 66, 24, 9, 7] 68 (by decide +kernel) c770 c772

theorem c774 : goal 26 67102815 6 12 4 3 4 [2064, 66, 24, 9, 7] :=
  @splitRule 26 67102815 6 11 4 3 4 [2064, 66, 24, 9, 7] 10240 (by decide +kernel) c768 c773

theorem c775 : goal 26 67102847 7 12 4 3 4 [2064, 66, 288, 224, 24, 9, 7] :=
  @pinRule 26 67102847 6 12 4 3 4 [2064, 66, 288, 224, 24, 9, 7] 5 rfl c774

theorem c776 : goal 26 67105131 6 11 6 4 4 [4352, 66, 288, 224, 9, 7] :=
  @splitRule 26 67105131 6 10 6 4 4 [4352, 66, 288, 224, 9, 7] 2 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p541 (by decide) (by decide) (by decide)) p542

theorem c777 : goal 26 67105147 7 11 6 4 4 [4352, 2064, 66, 288, 224, 24, 9, 7] :=
  @pinRule 26 67105147 6 11 6 4 4 [4352, 2064, 66, 288, 224, 24, 9, 7] 4 rfl c776

theorem c778 : goal 26 67102751 5 10 6 4 4 [2052, 2064, 24, 9, 7] :=
  @splitRule 26 67102751 5 9 6 4 4 [2052, 2064, 24, 9, 7] 1 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) p543 (by decide) (by decide) (by decide)) p544

theorem c779 : goal 26 67103007 6 10 6 4 4 [2052, 4352, 2064, 288, 24, 9, 7] :=
  @pinRule 26 67103007 5 10 6 4 4 [2052, 4352, 2064, 288, 24, 9, 7] 8 rfl c778

theorem c780 : goal 26 67103071 7 10 6 4 4 [2052, 4352, 2064, 66, 288, 224, 24, 9, 7] :=
  @pinRule 26 67103071 6 10 6 4 4 [2052, 4352, 2064, 66, 288, 224, 24, 9, 7] 6 rfl c779

theorem c781 : goal 26 67107199 7 9 4 2 4 [8208, 4128, 2052, 4352, 2064, 66, 288, 224, 24, 9, 7] :=
  @splitRule 26 67107199 7 8 4 2 4 [8208, 4128, 2052, 4352, 2064, 66, 288, 224, 24, 9, 7] 8 (by decide +kernel) p546 p547

theorem c782 : goal 26 67107199 7 10 5 3 4 [4128, 2052, 4352, 2064, 66, 288, 224, 24, 9, 7] :=
  @splitRule 26 67107199 7 9 5 3 4 [4128, 2052, 4352, 2064, 66, 288, 224, 24, 9, 7] 8208 (by decide +kernel) p545 (expand (k' := 5) (z' := 3) (w' := 4) c781 (by decide) (by decide) (by decide))

theorem c783 : goal 26 67107199 7 11 6 4 4 [2052, 4352, 2064, 66, 288, 224, 24, 9, 7] :=
  @splitRule 26 67107199 7 10 6 4 4 [2052, 4352, 2064, 66, 288, 224, 24, 9, 7] 4128 (by decide +kernel) c780 (expand (k' := 6) (z' := 4) (w' := 4) c782 (by decide) (by decide) (by decide))

theorem c784 : goal 26 67107199 7 12 6 4 4 [4352, 2064, 66, 288, 224, 24, 9, 7] :=
  @splitRule 26 67107199 7 11 6 4 4 [4352, 2064, 66, 288, 224, 24, 9, 7] 2052 (by decide +kernel) c777 c783

theorem c785 : goal 26 67107199 7 13 6 4 4 [2064, 66, 288, 224, 24, 9, 7] :=
  @splitRule 26 67107199 7 12 6 4 4 [2064, 66, 288, 224, 24, 9, 7] 4352 (by decide +kernel) (expand (k' := 6) (z' := 4) (w' := 4) c775 (by decide) (by decide) (by decide)) c784

theorem c786 : goal 26 67107199 7 14 6 5 4 [66, 288, 224, 24, 9, 7] :=
  @splitRule 26 67107199 7 13 6 5 4 [66, 288, 224, 24, 9, 7] 2064 (by decide +kernel) c766 (expand (k' := 6) (z' := 5) (w' := 4) c785 (by decide) (by decide) (by decide))

theorem c787 : goal 26 67107711 8 14 6 5 4 [1536, 66, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67107711 7 14 6 5 4 [1536, 66, 528, 288, 224, 24, 9, 7] 9 rfl c786

theorem c788 : goal 26 67093984 5 11 4 3 4 [1152, 288, 224] :=
  @splitRule 26 67093984 5 10 4 3 4 [1152, 288, 224] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p548 (by decide) (by decide) (by decide)) p549

theorem c789 : goal 26 67094496 6 11 4 3 4 [1152, 1536, 528, 288, 224] :=
  @pinRule 26 67094496 5 11 4 3 4 [1152, 1536, 528, 288, 224] 9 rfl c788

theorem c790 : goal 26 67102352 5 10 4 3 4 [8208, 1152, 1536, 528] :=
  @splitRule 26 67102352 5 9 4 3 4 [8208, 1152, 1536, 528] 16512 (by decide +kernel) p550 (expand (k' := 4) (z' := 3) (w' := 4) p551 (by decide) (by decide) (by decide))

theorem c791 : goal 26 67102384 6 10 4 3 4 [8208, 1152, 1536, 528, 288, 224] :=
  @pinRule 26 67102384 5 10 4 3 4 [8208, 1152, 1536, 528, 288, 224] 5 rfl c790

theorem c792 : goal 26 67102704 6 9 4 3 4 [16416, 320, 8208, 1152, 1536, 528, 288, 224] :=
  @splitRule 26 67102704 6 8 4 3 4 [16416, 320, 8208, 1152, 1536, 528, 288, 224] 64 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p553 (by decide) (by decide) (by decide)) p554

theorem c793 : goal 26 67102704 6 10 4 3 4 [320, 8208, 1152, 1536, 528, 288, 224] :=
  @splitRule 26 67102704 6 9 4 3 4 [320, 8208, 1152, 1536, 528, 288, 224] 16416 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p552 (by decide) (by decide) (by decide)) c792

theorem c794 : goal 26 67102704 6 11 4 3 4 [8208, 1152, 1536, 528, 288, 224] :=
  @splitRule 26 67102704 6 10 4 3 4 [8208, 1152, 1536, 528, 288, 224] 320 (by decide +kernel) c791 c793

theorem c795 : goal 26 67102704 6 12 4 3 4 [1152, 1536, 528, 288, 224] :=
  @splitRule 26 67102704 6 11 4 3 4 [1152, 1536, 528, 288, 224] 8208 (by decide +kernel) c789 c794

theorem c796 : goal 26 67102706 7 12 4 3 4 [1152, 1536, 66, 528, 288, 224, 7] :=
  @pinRule 26 67102706 6 12 4 3 4 [1152, 1536, 66, 528, 288, 224, 7] 1 rfl c795

theorem c797 : goal 26 67100374 6 9 4 3 4 [2176, 16400, 6148, 1152, 1536, 66, 528, 7] :=
  @splitRule 26 67100374 6 8 4 3 4 [2176, 16400, 6148, 1152, 1536, 66, 528, 7] 32836 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p557 (by decide) (by decide) (by decide)) p558

theorem c798 : goal 26 67100374 6 10 4 3 4 [16400, 6148, 1152, 1536, 66, 528, 7] :=
  @splitRule 26 67100374 6 9 4 3 4 [16400, 6148, 1152, 1536, 66, 528, 7] 2176 (by decide +kernel) p556 c797

theorem c799 : goal 26 67100374 6 11 4 3 4 [6148, 1152, 1536, 66, 528, 7] :=
  @splitRule 26 67100374 6 10 4 3 4 [6148, 1152, 1536, 66, 528, 7] 16400 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p555 (by decide) (by decide) (by decide)) c798

theorem c800 : goal 26 67100406 7 11 4 3 4 [6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @pinRule 26 67100406 6 11 4 3 4 [6148, 1152, 1536, 66, 528, 288, 224, 7] 5 rfl c799

theorem c801 : goal 26 67099878 5 9 4 3 4 [18464, 6148, 1152, 66, 224, 7] :=
  @splitRule 26 67099878 5 8 4 3 4 [18464, 6148, 1152, 66, 224, 7] 5120 (by decide +kernel) p560 (expand (k' := 4) (z' := 3) (w' := 4) p561 (by decide) (by decide) (by decide))

theorem c802 : goal 26 67099878 5 10 5 4 4 [6148, 1152, 66, 224, 7] :=
  @splitRule 26 67099878 5 9 5 4 4 [6148, 1152, 66, 224, 7] 18464 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p559 (by decide) (by decide) (by decide)) c801

theorem c803 : goal 26 67100390 6 10 5 4 4 [6148, 1152, 1536, 66, 528, 224, 7] :=
  @pinRule 26 67100390 5 10 5 4 4 [6148, 1152, 1536, 66, 528, 224, 7] 9 rfl c802

theorem c804 : goal 26 67100646 7 10 5 4 4 [8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @pinRule 26 67100646 6 10 5 4 4 [8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] 8 rfl c803

theorem c805 : goal 26 67108788 6 9 5 3 4 [8208, 8448, 6148, 1152, 1536, 528, 288, 224] :=
  @splitRule 26 67108788 6 8 5 3 4 [8208, 8448, 6148, 1152, 1536, 528, 288, 224] 114692 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p562 (by decide) (by decide) (by decide)) p563

theorem c806 : goal 26 67108790 7 9 5 3 4 [8208, 8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @pinRule 26 67108790 6 9 5 3 4 [8208, 8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] 1 rfl c805

theorem c807 : goal 26 67108790 6 9 5 3 4 [8208, 8448, 6148, 1152, 1536, 528, 288, 7] :=
  @splitRule 26 67108790 6 8 5 3 4 [8208, 8448, 6148, 1152, 1536, 528, 288, 7] 51232 (by decide +kernel) p564 p565

theorem c808 : goal 26 67108854 7 9 5 3 4 [64, 8208, 8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @pinRule 26 67108854 6 9 5 3 4 [64, 8208, 8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] 6 rfl c807

theorem c809 : goal 26 67108854 7 10 5 3 4 [8208, 8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @splitRule 26 67108854 7 9 5 3 4 [8208, 8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] 64 (by decide +kernel) c806 c808

theorem c810 : goal 26 67108854 7 11 5 4 4 [8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @splitRule 26 67108854 7 10 5 4 4 [8448, 6148, 1152, 1536, 66, 528, 288, 224, 7] 8208 (by decide +kernel) c804 (expand (k' := 5) (z' := 4) (w' := 4) c809 (by decide) (by decide) (by decide))

theorem c811 : goal 26 67108854 7 12 5 4 4 [6148, 1152, 1536, 66, 528, 288, 224, 7] :=
  @splitRule 26 67108854 7 11 5 4 4 [6148, 1152, 1536, 66, 528, 288, 224, 7] 8448 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c800 (by decide) (by decide) (by decide)) c810

theorem c812 : goal 26 67108854 7 13 6 5 4 [1152, 1536, 66, 528, 288, 224, 7] :=
  @splitRule 26 67108854 7 12 6 5 4 [1152, 1536, 66, 528, 288, 224, 7] 6148 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c796 (by decide) (by decide) (by decide)) c811

theorem c813 : goal 26 67108862 8 13 6 5 4 [1152, 1536, 66, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67108862 7 13 6 5 4 [1152, 1536, 66, 528, 288, 224, 24, 9, 7] 3 rfl c812

theorem c814 : goal 26 67107200 3 10 7 5 4 [] :=
  @splitRule 26 67107200 3 9 7 5 4 [] 6528 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) p567

theorem c815 : goal 26 67107232 4 11 7 5 4 [288] :=
  @pairRule 26 67107232 3 10 7 5 4 [288] 5 8 (by decide) rfl c814

theorem c816 : goal 26 67107296 5 11 7 5 4 [66, 288, 224] :=
  @pinRule 26 67107296 4 11 7 5 4 [66, 288, 224] 6 rfl c815

theorem c817 : goal 26 67076586 5 10 5 4 4 [10, 66, 288, 224] :=
  @splitRule 26 67076586 5 9 5 4 4 [10, 66, 288, 224] 32776 (by decide +kernel) p568 (expand (k' := 5) (z' := 4) (w' := 4) p569 (by decide) (by decide) (by decide))

theorem c818 : goal 26 67107306 5 9 5 3 4 [229384, 30720, 10, 66, 288, 224] :=
  @splitRule 26 67107306 5 8 5 3 4 [229384, 30720, 10, 66, 288, 224] 8 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p571 (by decide) (by decide) (by decide)) p572

theorem c819 : goal 26 67107306 5 10 6 4 4 [30720, 10, 66, 288, 224] :=
  @splitRule 26 67107306 5 9 6 4 4 [30720, 10, 66, 288, 224] 229384 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p570 (by decide) (by decide) (by decide)) c818

theorem c820 : goal 26 67107306 5 11 7 5 4 [10, 66, 288, 224] :=
  @splitRule 26 67107306 5 10 7 5 4 [10, 66, 288, 224] 30720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c817 (by decide) (by decide) (by decide)) c819

theorem c821 : goal 26 67107306 5 12 7 5 4 [66, 288, 224] :=
  @splitRule 26 67107306 5 11 7 5 4 [66, 288, 224] 10 (by decide +kernel) c816 c820

theorem c822 : goal 26 67108330 6 12 7 5 4 [1152, 1536, 66, 288, 224] :=
  @pinRule 26 67108330 5 12 7 5 4 [1152, 1536, 66, 288, 224] 10 rfl c821

theorem c823 : goal 26 67108346 7 12 7 5 4 [1152, 1536, 66, 528, 288, 224, 24] :=
  @pinRule 26 67108346 6 12 7 5 4 [1152, 1536, 66, 528, 288, 224, 24] 4 rfl c822

theorem c824 : goal 26 67106790 6 10 5 3 4 [4098, 516, 1152, 1536, 66, 288, 224] :=
  @splitRule 26 67106790 6 9 5 3 4 [4098, 516, 1152, 1536, 66, 288, 224] 4100 (by decide +kernel) p574 (expand (k' := 5) (z' := 3) (w' := 4) p575 (by decide) (by decide) (by decide))

theorem c825 : goal 26 67106790 6 11 6 4 4 [516, 1152, 1536, 66, 288, 224] :=
  @splitRule 26 67106790 6 10 6 4 4 [516, 1152, 1536, 66, 288, 224] 4098 (by decide +kernel) p573 (expand (k' := 6) (z' := 4) (w' := 4) c824 (by decide) (by decide) (by decide))

theorem c826 : goal 26 67106806 7 11 6 4 4 [516, 1152, 1536, 66, 528, 288, 224, 24] :=
  @pinRule 26 67106806 6 11 6 4 4 [516, 1152, 1536, 66, 528, 288, 224, 24] 4 rfl c825

theorem c827 : goal 26 67104668 5 9 5 3 4 [2056, 516, 1152, 1536, 528, 24] :=
  @splitRule 26 67104668 5 8 5 3 4 [2056, 516, 1152, 1536, 528, 24] 128 (by decide +kernel) p576 p577

theorem c828 : goal 26 67104700 6 10 5 3 4 [2056, 516, 1152, 1536, 528, 288, 24] :=
  @pairRule 26 67104700 5 9 5 3 4 [2056, 516, 1152, 1536, 528, 288, 24] 5 8 (by decide) rfl c827

theorem c829 : goal 26 67104764 7 10 5 3 4 [2056, 516, 1152, 1536, 66, 528, 288, 224, 24] :=
  @pinRule 26 67104764 6 10 5 3 4 [2056, 516, 1152, 1536, 66, 528, 288, 224, 24] 6 rfl c828

theorem c830 : goal 26 67108862 7 9 5 3 4 [260, 4098, 2056, 516, 1152, 1536, 66, 528, 288, 224, 24] :=
  @splitRule 26 67108862 7 8 5 3 4 [260, 4098, 2056, 516, 1152, 1536, 66, 528, 288, 224, 24] 68 (by decide +kernel) p579 (expand (k' := 5) (z' := 3) (w' := 4) p580 (by decide) (by decide) (by decide))

theorem c831 : goal 26 67108862 7 10 5 3 4 [4098, 2056, 516, 1152, 1536, 66, 528, 288, 224, 24] :=
  @splitRule 26 67108862 7 9 5 3 4 [4098, 2056, 516, 1152, 1536, 66, 528, 288, 224, 24] 260 (by decide +kernel) p578 c830

theorem c832 : goal 26 67108862 7 11 5 3 4 [2056, 516, 1152, 1536, 66, 528, 288, 224, 24] :=
  @splitRule 26 67108862 7 10 5 3 4 [2056, 516, 1152, 1536, 66, 528, 288, 224, 24] 4098 (by decide +kernel) c829 c831

theorem c833 : goal 26 67108862 7 12 6 4 4 [516, 1152, 1536, 66, 528, 288, 224, 24] :=
  @splitRule 26 67108862 7 11 6 4 4 [516, 1152, 1536, 66, 528, 288, 224, 24] 2056 (by decide +kernel) c826 (expand (k' := 6) (z' := 4) (w' := 4) c832 (by decide) (by decide) (by decide))

theorem c834 : goal 26 67108862 7 13 7 5 4 [1152, 1536, 66, 528, 288, 224, 24] :=
  @splitRule 26 67108862 7 12 7 5 4 [1152, 1536, 66, 528, 288, 224, 24] 516 (by decide +kernel) c823 (expand (k' := 7) (z' := 5) (w' := 4) c833 (by decide) (by decide) (by decide))

theorem c835 : goal 26 67108863 8 13 7 5 4 [1, 1152, 1536, 66, 528, 288, 224, 24, 9, 7] :=
  @pinRule 26 67108863 7 13 7 5 4 [1, 1152, 1536, 66, 528, 288, 224, 24, 9, 7] 0 rfl c834

theorem c836 : goal 26 67108863 8 14 7 5 4 [1152, 1536, 66, 528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108863 8 13 7 5 4 [1152, 1536, 66, 528, 288, 224, 24, 9, 7] 1 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c813 (by decide) (by decide) (by decide)) c835

theorem c837 : goal 26 67108863 8 15 7 5 4 [1536, 66, 528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [1536, 66, 528, 288, 224, 24, 9, 7] 1152 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c787 (by decide) (by decide) (by decide)) c836

theorem c838 : goal 26 67108863 8 16 7 6 4 [66, 528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108863 8 15 7 6 4 [66, 528, 288, 224, 24, 9, 7] 1536 (by decide +kernel) c749 (expand (k' := 7) (z' := 6) (w' := 4) c837 (by decide) (by decide) (by decide))

theorem c839 : goal 26 67108863 8 17 7 7 4 [528, 288, 224, 24, 9, 7] :=
  @splitRule 26 67108863 8 16 7 7 4 [528, 288, 224, 24, 9, 7] 66 (by decide +kernel) c707 (expand (k' := 7) (z' := 7) (w' := 4) c838 (by decide) (by decide) (by decide))

theorem c840 : goal 26 67108863 8 18 7 7 4 [288, 224, 24, 9, 7] :=
  @splitRule 26 67108863 8 17 7 7 4 [288, 224, 24, 9, 7] 528 (by decide +kernel) c624 c839

theorem c841 : goal 26 67108863 8 19 7 7 4 [224, 24, 9, 7] :=
  @splitRule 26 67108863 8 18 7 7 4 [224, 24, 9, 7] 288 (by decide +kernel) c536 c840

theorem c842 : goal 26 67108863 8 20 8 8 4 [24, 9, 7] :=
  @splitRule 26 67108863 8 19 8 8 4 [24, 9, 7] 224 (by decide +kernel) (expand (k' := 7) (z' := 8) (w' := 4) c463 (by decide) (by decide) (by decide)) c841

theorem c843 : goal 26 67092495 5 12 4 3 4 [9, 7] :=
  @splitRule 26 67092495 5 11 4 3 4 [9, 7] 16386 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p583 (by decide) (by decide) (by decide)) p584

theorem c844 : goal 26 67100687 6 13 4 3 4 [24576, 9, 7] :=
  @pairRule 26 67100687 5 12 4 3 4 [24576, 9, 7] 13 14 (by decide) rfl c843

theorem c845 : goal 26 67100687 6 14 4 3 4 [9, 7] :=
  @splitRule 26 67100687 6 13 4 3 4 [9, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p582 (by decide) (by decide) (by decide)) c844

theorem c846 : goal 26 67104783 5 11 3 3 4 [57344, 4098, 9, 7] :=
  @splitRule 26 67104783 5 10 3 3 4 [57344, 4098, 9, 7] 8196 (by decide +kernel) p587 (expand (k' := 3) (z' := 3) (w' := 4) p588 (by decide) (by decide) (by decide))

theorem c847 : goal 26 67104783 5 12 5 4 4 [4098, 9, 7] :=
  @splitRule 26 67104783 5 11 5 4 4 [4098, 9, 7] 57344 (by decide +kernel) p586 (expand (k' := 4) (z' := 3) (w' := 4) c846 (by decide) (by decide) (by decide))

theorem c848 : goal 26 67104783 5 13 5 4 4 [9, 7] :=
  @splitRule 26 67104783 5 12 5 4 4 [9, 7] 4098 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p585 (by decide) (by decide) (by decide)) c847

theorem c849 : goal 26 67106831 6 14 5 4 4 [6144, 9, 7] :=
  @pairRule 26 67106831 5 13 5 4 4 [6144, 9, 7] 11 12 (by decide) rfl c848

theorem c850 : goal 26 67106831 6 15 5 4 4 [9, 7] :=
  @splitRule 26 67106831 6 14 5 4 4 [9, 7] 6144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c845 (by decide) (by decide) (by decide)) c849

theorem c851 : goal 26 67107855 7 16 5 4 4 [3072, 9, 7] :=
  @pairRule 26 67107855 6 15 5 4 4 [3072, 9, 7] 10 11 (by decide) rfl c850

theorem c852 : goal 26 67107855 7 17 5 4 4 [9, 7] :=
  @splitRule 26 67107855 7 16 5 4 4 [9, 7] 3072 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) p581 (by decide) (by decide) (by decide)) c851

theorem c853 : goal 26 67092495 5 12 4 3 4 [9, 7] :=
  @splitRule 26 67092495 5 11 4 3 4 [9, 7] 16386 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p583 (by decide) (by decide) (by decide)) p589

theorem c854 : goal 26 67100687 6 13 4 3 4 [24576, 9, 7] :=
  @pairRule 26 67100687 5 12 4 3 4 [24576, 9, 7] 13 14 (by decide) rfl c853

theorem c855 : goal 26 67100687 6 14 4 3 4 [9, 7] :=
  @splitRule 26 67100687 6 13 4 3 4 [9, 7] 24576 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p582 (by decide) (by decide) (by decide)) c854

theorem c856 : goal 26 67096591 5 11 5 4 4 [53248, 9, 7] :=
  @splitRule 26 67096591 5 10 5 4 4 [53248, 9, 7] 69632 (by decide +kernel) p590 p591

theorem c857 : goal 26 67096591 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67096591 5 11 6 5 4 [9, 7] 53248 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p350 (by decide) (by decide) (by decide)) c856

theorem c858 : goal 26 67098639 6 13 6 5 4 [6656, 9, 7] :=
  @pairRule 26 67098639 5 12 6 5 4 [6656, 9, 7] 11 12 (by decide) rfl c857

theorem c859 : goal 26 66992655 6 9 3 2 4 [131076, 917504, 2050, 8704, 6656, 9, 7] :=
  @splitRule 26 66992655 6 8 3 2 4 [131076, 917504, 2050, 8704, 6656, 9, 7] 12288 (by decide +kernel) p595 (expand (k' := 3) (z' := 2) (w' := 4) p596 (by decide) (by decide) (by decide))

theorem c860 : goal 26 66992655 6 10 3 2 4 [917504, 2050, 8704, 6656, 9, 7] :=
  @splitRule 26 66992655 6 9 3 2 4 [917504, 2050, 8704, 6656, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p594 (by decide) (by decide) (by decide)) c859

theorem c861 : goal 26 66992655 6 11 4 3 4 [2050, 8704, 6656, 9, 7] :=
  @splitRule 26 66992655 6 10 4 3 4 [2050, 8704, 6656, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p593 (by decide) (by decide) (by decide)) c860

theorem c862 : goal 26 66992655 6 12 4 3 4 [8704, 6656, 9, 7] :=
  @splitRule 26 66992655 6 11 4 3 4 [8704, 6656, 9, 7] 2050 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p592 (by decide) (by decide) (by decide)) c861

theorem c863 : goal 26 67105286 5 10 4 3 4 [147456, 114688, 8704, 6656] :=
  @splitRule 26 67105286 5 9 4 3 4 [147456, 114688, 8704, 6656] 36864 (by decide +kernel) p598 (expand (k' := 4) (z' := 3) (w' := 4) p599 (by decide) (by decide) (by decide))

theorem c864 : goal 26 67105287 6 10 4 3 4 [147456, 114688, 8704, 6656, 9, 7] :=
  @pinRule 26 67105287 5 10 4 3 4 [147456, 114688, 8704, 6656, 9, 7] 0 rfl c863

theorem c865 : goal 26 67107343 6 9 4 3 4 [40960, 2056, 147456, 114688, 8704, 6656, 9, 7] :=
  @splitRule 26 67107343 6 8 4 3 4 [40960, 2056, 147456, 114688, 8704, 6656, 9, 7] 131074 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p601 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p602 (by decide) (by decide) (by decide))

theorem c866 : goal 26 67107343 6 10 4 3 4 [2056, 147456, 114688, 8704, 6656, 9, 7] :=
  @splitRule 26 67107343 6 9 4 3 4 [2056, 147456, 114688, 8704, 6656, 9, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p600 (by decide) (by decide) (by decide)) c865

theorem c867 : goal 26 67107343 6 11 4 3 4 [147456, 114688, 8704, 6656, 9, 7] :=
  @splitRule 26 67107343 6 10 4 3 4 [147456, 114688, 8704, 6656, 9, 7] 2056 (by decide +kernel) c864 c866

theorem c868 : goal 26 67107343 6 12 5 4 4 [114688, 8704, 6656, 9, 7] :=
  @splitRule 26 67107343 6 11 5 4 4 [114688, 8704, 6656, 9, 7] 147456 (by decide +kernel) p597 (expand (k' := 5) (z' := 4) (w' := 4) c867 (by decide) (by decide) (by decide))

theorem c869 : goal 26 67107343 6 13 6 5 4 [8704, 6656, 9, 7] :=
  @splitRule 26 67107343 6 12 6 5 4 [8704, 6656, 9, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c862 (by decide) (by decide) (by decide)) c868

theorem c870 : goal 26 67107343 6 14 6 5 4 [6656, 9, 7] :=
  @splitRule 26 67107343 6 13 6 5 4 [6656, 9, 7] 8704 (by decide +kernel) c858 c869

theorem c871 : goal 26 67107343 6 15 7 6 4 [9, 7] :=
  @splitRule 26 67107343 6 14 7 6 4 [9, 7] 6656 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c855 (by decide) (by decide) (by decide)) c870

theorem c872 : goal 26 67107599 7 16 7 6 4 [896, 9, 7] :=
  @pairRule 26 67107599 6 15 7 6 4 [896, 9, 7] 8 9 (by decide) rfl c871

theorem c873 : goal 26 67077773 6 12 3 3 4 [1152, 896, 9, 7] :=
  @splitRule 26 67077773 6 11 3 3 4 [1152, 896, 9, 7] 98304 (by decide +kernel) p604 (expand (k' := 3) (z' := 3) (w' := 4) p605 (by decide) (by decide) (by decide))

theorem c874 : goal 26 67094157 7 13 3 3 4 [49152, 1152, 896, 9, 7] :=
  @pairRule 26 67094157 6 12 3 3 4 [49152, 1152, 896, 9, 7] 14 15 (by decide) rfl c873

theorem c875 : goal 26 67094157 7 14 3 3 4 [1152, 896, 9, 7] :=
  @splitRule 26 67094157 7 13 3 3 4 [1152, 896, 9, 7] 49152 (by decide +kernel) p603 c874

theorem c876 : goal 26 66993805 7 9 2 1 4 [524296, 4608, 264192, 131076, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 66993805 7 8 2 1 4 [524296, 4608, 264192, 131076, 14336, 1152, 896, 9, 7] 9216 (by decide +kernel) p610 p611

theorem c877 : goal 26 66993805 7 10 2 2 4 [4608, 264192, 131076, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 66993805 7 9 2 2 4 [4608, 264192, 131076, 14336, 1152, 896, 9, 7] 524296 (by decide +kernel) p609 (expand (k' := 2) (z' := 2) (w' := 4) c876 (by decide) (by decide) (by decide))

theorem c878 : goal 26 66993805 7 11 3 3 4 [264192, 131076, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 66993805 7 10 3 3 4 [264192, 131076, 14336, 1152, 896, 9, 7] 4608 (by decide +kernel) p608 (expand (k' := 3) (z' := 3) (w' := 4) c877 (by decide) (by decide) (by decide))

theorem c879 : goal 26 66993805 7 12 3 3 4 [131076, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 66993805 7 11 3 3 4 [131076, 14336, 1152, 896, 9, 7] 264192 (by decide +kernel) p607 c878

theorem c880 : goal 26 66993805 7 13 3 3 4 [14336, 1152, 896, 9, 7] :=
  @splitRule 26 66993805 7 12 3 3 4 [14336, 1152, 896, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p606 (by decide) (by decide) (by decide)) c879

theorem c881 : goal 26 66715272 6 10 2 1 4 [526336, 520, 114688, 14336, 1152, 896] :=
  @splitRule 26 66715272 6 9 2 1 4 [526336, 520, 114688, 14336, 1152, 896] 1064960 (by decide +kernel) p614 p615

theorem c882 : goal 26 66715272 6 11 2 1 4 [520, 114688, 14336, 1152, 896] :=
  @splitRule 26 66715272 6 10 2 1 4 [520, 114688, 14336, 1152, 896] 526336 (by decide +kernel) p613 c881

theorem c883 : goal 26 66715272 6 12 2 1 4 [114688, 14336, 1152, 896] :=
  @splitRule 26 66715272 6 11 2 1 4 [114688, 14336, 1152, 896] 520 (by decide +kernel) (expand (k' := 2) (z' := 1) (w' := 4) p612 (by decide) (by decide) (by decide)) c882

theorem c884 : goal 26 66715273 7 12 2 1 4 [114688, 14336, 1152, 896, 9, 7] :=
  @pinRule 26 66715273 6 12 2 1 4 [114688, 14336, 1152, 896, 9, 7] 0 rfl c883

theorem c885 : goal 26 65404557 7 10 2 2 4 [2097160, 393220, 114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 65404557 7 9 2 2 4 [2097160, 393220, 114688, 14336, 1152, 896, 9, 7] 262656 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p617 (by decide) (by decide) (by decide)) p618

theorem c886 : goal 26 65404557 7 11 2 2 4 [393220, 114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 65404557 7 10 2 2 4 [393220, 114688, 14336, 1152, 896, 9, 7] 2097160 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p616 (by decide) (by decide) (by decide)) c885

theorem c887 : goal 26 67101709 5 9 3 3 4 [1703936, 393220, 114688, 9, 7] :=
  @splitRule 26 67101709 5 8 3 3 4 [1703936, 393220, 114688, 9, 7] 1028 (by decide +kernel) p619 (expand (k' := 3) (z' := 3) (w' := 4) p620 (by decide) (by decide) (by decide))

theorem c888 : goal 26 67105805 6 10 3 3 4 [1703936, 393220, 114688, 14336, 9, 7] :=
  @pairRule 26 67105805 5 9 3 3 4 [1703936, 393220, 114688, 14336, 9, 7] 12 13 (by decide) rfl c887

theorem c889 : goal 26 67105933 7 10 3 3 4 [1703936, 393220, 114688, 14336, 1152, 896, 9, 7] :=
  @pinRule 26 67105933 6 10 3 3 4 [1703936, 393220, 114688, 14336, 1152, 896, 9, 7] 7 rfl c888

theorem c890 : goal 26 67108493 7 9 3 2 4 [20480, 2560, 1703936, 393220, 114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 8 3 2 4 [20480, 2560, 1703936, 393220, 114688, 14336, 1152, 896, 9, 7] 262148 (by decide +kernel) p622 p623

theorem c891 : goal 26 67108493 7 10 3 3 4 [2560, 1703936, 393220, 114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 9 3 3 4 [2560, 1703936, 393220, 114688, 14336, 1152, 896, 9, 7] 20480 (by decide +kernel) p621 (expand (k' := 3) (z' := 3) (w' := 4) c890 (by decide) (by decide) (by decide))

theorem c892 : goal 26 67108493 7 11 3 3 4 [1703936, 393220, 114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 10 3 3 4 [1703936, 393220, 114688, 14336, 1152, 896, 9, 7] 2560 (by decide +kernel) c889 c891

theorem c893 : goal 26 67108493 7 12 4 4 4 [393220, 114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 11 4 4 4 [393220, 114688, 14336, 1152, 896, 9, 7] 1703936 (by decide +kernel) (expand (k' := 3) (z' := 4) (w' := 4) c886 (by decide) (by decide) (by decide)) c892

theorem c894 : goal 26 67108493 7 13 5 5 4 [114688, 14336, 1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 12 5 5 4 [114688, 14336, 1152, 896, 9, 7] 393220 (by decide +kernel) (expand (k' := 4) (z' := 5) (w' := 4) c884 (by decide) (by decide) (by decide)) c893

theorem c895 : goal 26 67108493 7 14 6 6 4 [14336, 1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 13 6 6 4 [14336, 1152, 896, 9, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 6) (w' := 4) c880 (by decide) (by decide) (by decide)) c894

theorem c896 : goal 26 67108493 7 15 7 7 4 [1152, 896, 9, 7] :=
  @splitRule 26 67108493 7 14 7 7 4 [1152, 896, 9, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 7) (w' := 4) c875 (by decide) (by decide) (by decide)) c895

theorem c897 : goal 26 66848655 6 11 3 3 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 66848655 6 10 3 3 4 [258, 1152, 896, 9, 7] 8 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p625 (by decide) (by decide) (by decide)) p626

theorem c898 : goal 26 66979727 7 12 3 3 4 [393216, 258, 1152, 896, 9, 7] :=
  @pairRule 26 66979727 6 11 3 3 4 [393216, 258, 1152, 896, 9, 7] 17 18 (by decide) rfl c897

theorem c899 : goal 26 66979727 7 13 3 3 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 66979727 7 12 3 3 4 [258, 1152, 896, 9, 7] 393216 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p624 (by decide) (by decide) (by decide)) c898

theorem c900 : goal 26 66914191 6 9 3 2 4 [65540, 851968, 258, 1152, 896, 9, 7] :=
  @splitRule 26 66914191 6 8 3 2 4 [65540, 851968, 258, 1152, 896, 9, 7] 1536 (by decide +kernel) p629 (expand (k' := 3) (z' := 2) (w' := 4) p630 (by decide) (by decide) (by decide))

theorem c901 : goal 26 66914191 6 10 3 2 4 [851968, 258, 1152, 896, 9, 7] :=
  @splitRule 26 66914191 6 9 3 2 4 [851968, 258, 1152, 896, 9, 7] 65540 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p628 (by decide) (by decide) (by decide)) c900

theorem c902 : goal 26 66914191 6 11 4 3 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 66914191 6 10 4 3 4 [258, 1152, 896, 9, 7] 851968 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p627 (by decide) (by decide) (by decide)) c901

theorem c903 : goal 26 66946959 7 12 4 3 4 [114688, 258, 1152, 896, 9, 7] :=
  @pairRule 26 66946959 6 11 4 3 4 [114688, 258, 1152, 896, 9, 7] 15 16 (by decide) rfl c902

theorem c904 : goal 26 66979727 6 9 3 2 4 [131076, 917504, 258, 1152, 896, 9, 7] :=
  @splitRule 26 66979727 6 8 3 2 4 [131076, 917504, 258, 1152, 896, 9, 7] 1536 (by decide +kernel) p632 (expand (k' := 3) (z' := 2) (w' := 4) p633 (by decide) (by decide) (by decide))

theorem c905 : goal 26 66979727 6 10 3 2 4 [917504, 258, 1152, 896, 9, 7] :=
  @splitRule 26 66979727 6 9 3 2 4 [917504, 258, 1152, 896, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p631 (by decide) (by decide) (by decide)) c904

theorem c906 : goal 26 66979727 6 11 4 3 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 66979727 6 10 4 3 4 [258, 1152, 896, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p627 (by decide) (by decide) (by decide)) c905

theorem c907 : goal 26 66996111 7 11 4 3 4 [147456, 114688, 258, 1152, 896, 9, 7] :=
  @pinRule 26 66996111 6 11 4 3 4 [147456, 114688, 258, 1152, 896, 9, 7] 14 rfl c906

theorem c908 : goal 26 67045263 5 9 4 3 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 67045263 5 8 4 3 4 [258, 1152, 896, 9, 7] 520 (by decide +kernel) p634 (expand (k' := 4) (z' := 3) (w' := 4) p635 (by decide) (by decide) (by decide))

theorem c909 : goal 26 67061647 6 10 4 3 4 [147456, 258, 1152, 896, 9, 7] :=
  @pairRule 26 67061647 5 9 4 3 4 [147456, 258, 1152, 896, 9, 7] 14 17 (by decide) rfl c908

theorem c910 : goal 26 67094415 7 11 4 3 4 [98304, 147456, 114688, 258, 1152, 896, 9, 7] :=
  @pairRule 26 67094415 6 10 4 3 4 [98304, 147456, 114688, 258, 1152, 896, 9, 7] 15 16 (by decide) rfl c909

theorem c911 : goal 26 67094415 7 12 4 3 4 [147456, 114688, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67094415 7 11 4 3 4 [147456, 114688, 258, 1152, 896, 9, 7] 98304 (by decide +kernel) c907 c910

theorem c912 : goal 26 67094415 7 13 4 3 4 [114688, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67094415 7 12 4 3 4 [114688, 258, 1152, 896, 9, 7] 147456 (by decide +kernel) c903 c911

theorem c913 : goal 26 67094415 7 14 5 4 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 67094415 7 13 5 4 4 [258, 1152, 896, 9, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c899 (by decide) (by decide) (by decide)) c912

theorem c914 : goal 26 67045259 6 10 2 2 4 [65544, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67045259 6 9 2 2 4 [65544, 258, 1152, 896, 9, 7] 196608 (by decide +kernel) p637 p638

theorem c915 : goal 26 67045259 6 11 2 2 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 67045259 6 10 2 2 4 [258, 1152, 896, 9, 7] 65544 (by decide +kernel) p636 c914

theorem c916 : goal 26 67086223 6 9 4 2 4 [65538, 1536, 40964, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67086223 6 8 4 2 4 [65538, 1536, 40964, 258, 1152, 896, 9, 7] 131200 (by decide +kernel) (expand (k' := 4) (z' := 2) (w' := 4) p641 (by decide) (by decide) (by decide)) p642

theorem c917 : goal 26 67086223 6 10 4 3 4 [1536, 40964, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67086223 6 9 4 3 4 [1536, 40964, 258, 1152, 896, 9, 7] 65538 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p640 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) c916 (by decide) (by decide) (by decide))

theorem c918 : goal 26 67086223 6 11 5 4 4 [40964, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67086223 6 10 5 4 4 [40964, 258, 1152, 896, 9, 7] 1536 (by decide +kernel) p639 (expand (k' := 5) (z' := 4) (w' := 4) c917 (by decide) (by decide) (by decide))

theorem c919 : goal 26 67086223 6 12 6 5 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 67086223 6 11 6 5 4 [258, 1152, 896, 9, 7] 40964 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c915 (by decide) (by decide) (by decide)) c918

theorem c920 : goal 26 67090319 7 13 6 5 4 [14336, 258, 1152, 896, 9, 7] :=
  @pairRule 26 67090319 6 12 6 5 4 [14336, 258, 1152, 896, 9, 7] 12 13 (by decide) rfl c919

theorem c921 : goal 26 67094402 5 10 3 2 4 [114688, 258, 1152, 896] :=
  @splitRule 26 67094402 5 9 3 2 4 [114688, 258, 1152, 896] 147456 (by decide +kernel) p644 p645

theorem c922 : goal 26 67094402 5 11 4 3 4 [258, 1152, 896] :=
  @splitRule 26 67094402 5 10 4 3 4 [258, 1152, 896] 114688 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p643 (by decide) (by decide) (by decide)) c921

theorem c923 : goal 26 67096450 6 11 4 3 4 [18432, 14336, 258, 1152, 896] :=
  @pinRule 26 67096450 5 11 4 3 4 [18432, 14336, 258, 1152, 896] 11 rfl c922

theorem c924 : goal 26 67108738 6 12 5 3 4 [18432, 14336, 258, 1152, 896] :=
  @splitRule 26 67108738 6 11 5 3 4 [18432, 14336, 258, 1152, 896] 12288 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) c923 (by decide) (by decide) (by decide)) p646

theorem c925 : goal 26 67108739 7 12 5 3 4 [18432, 14336, 258, 1152, 896, 9, 7] :=
  @pinRule 26 67108739 6 12 5 3 4 [18432, 14336, 258, 1152, 896, 9, 7] 0 rfl c924

theorem c926 : goal 26 66979215 6 10 3 3 4 [12, 258, 1152, 896, 9, 7] :=
  @splitRule 26 66979215 6 9 3 3 4 [12, 258, 1152, 896, 9, 7] 1 (by decide +kernel) p647 p648

theorem c927 : goal 26 67061647 6 9 2 2 4 [132096, 82432, 12, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67061647 6 8 2 2 4 [132096, 82432, 12, 258, 1152, 896, 9, 7] 16512 (by decide +kernel) p650 p651

theorem c928 : goal 26 67061647 6 10 2 2 4 [82432, 12, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67061647 6 9 2 2 4 [82432, 12, 258, 1152, 896, 9, 7] 132096 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p649 (by decide) (by decide) (by decide)) c927

theorem c929 : goal 26 67061647 6 11 4 3 4 [12, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67061647 6 10 4 3 4 [12, 258, 1152, 896, 9, 7] 82432 (by decide +kernel) c926 (expand (k' := 3) (z' := 2) (w' := 4) c928 (by decide) (by decide) (by decide))

theorem c930 : goal 26 67063695 7 11 4 3 4 [12, 18432, 14336, 258, 1152, 896, 9, 7] :=
  @pinRule 26 67063695 6 11 4 3 4 [12, 18432, 14336, 258, 1152, 896, 9, 7] 11 rfl c929

theorem c931 : goal 26 67024783 6 10 4 3 4 [45056, 12, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67024783 6 9 4 3 4 [45056, 12, 258, 1152, 896, 9, 7] 513 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p652 (by decide) (by decide) (by decide)) p653

theorem c932 : goal 26 67026831 7 10 4 3 4 [45056, 12, 18432, 14336, 258, 1152, 896, 9, 7] :=
  @pinRule 26 67026831 6 10 4 3 4 [45056, 12, 18432, 14336, 258, 1152, 896, 9, 7] 11 rfl c931

theorem c933 : goal 26 67108751 7 10 4 3 4 [81920, 45056, 12, 18432, 14336, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 9 4 3 4 [81920, 45056, 12, 18432, 14336, 258, 1152, 896, 9, 7] 2049 (by decide +kernel) p654 (expand (k' := 4) (z' := 3) (w' := 4) p655 (by decide) (by decide) (by decide))

theorem c934 : goal 26 67108751 7 11 4 3 4 [45056, 12, 18432, 14336, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 10 4 3 4 [45056, 12, 18432, 14336, 258, 1152, 896, 9, 7] 81920 (by decide +kernel) c932 c933

theorem c935 : goal 26 67108751 7 12 5 4 4 [12, 18432, 14336, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 11 5 4 4 [12, 18432, 14336, 258, 1152, 896, 9, 7] 45056 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) c930 (by decide) (by decide) (by decide)) c934

theorem c936 : goal 26 67108751 7 13 5 4 4 [18432, 14336, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 12 5 4 4 [18432, 14336, 258, 1152, 896, 9, 7] 12 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c925 (by decide) (by decide) (by decide)) c935

theorem c937 : goal 26 67108751 7 14 6 5 4 [14336, 258, 1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 13 6 5 4 [14336, 258, 1152, 896, 9, 7] 18432 (by decide +kernel) c920 (expand (k' := 6) (z' := 5) (w' := 4) c936 (by decide) (by decide) (by decide))

theorem c938 : goal 26 67108751 7 15 7 6 4 [258, 1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 14 7 6 4 [258, 1152, 896, 9, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c913 (by decide) (by decide) (by decide)) c937

theorem c939 : goal 26 67108751 7 16 7 7 4 [1152, 896, 9, 7] :=
  @splitRule 26 67108751 7 15 7 7 4 [1152, 896, 9, 7] 258 (by decide +kernel) c896 (expand (k' := 7) (z' := 7) (w' := 4) c938 (by decide) (by decide) (by decide))

theorem c940 : goal 26 67108751 7 17 7 7 4 [896, 9, 7] :=
  @splitRule 26 67108751 7 16 7 7 4 [896, 9, 7] 1152 (by decide +kernel) (expand (k' := 7) (z' := 7) (w' := 4) c872 (by decide) (by decide) (by decide)) c939

theorem c941 : goal 26 67108751 7 18 8 8 4 [9, 7] :=
  @splitRule 26 67108751 7 17 8 8 4 [9, 7] 896 (by decide +kernel) (expand (k' := 7) (z' := 8) (w' := 4) c852 (by decide) (by decide) (by decide)) c940

theorem c942 : goal 26 67108767 8 18 8 8 4 [48, 24, 9, 7] :=
  @pinRule 26 67108767 7 18 8 8 4 [48, 24, 9, 7] 4 rfl c941

theorem c943 : goal 26 67106847 7 16 5 4 4 [24, 9, 7] :=
  @splitRule 26 67106847 7 15 5 4 4 [24, 9, 7] 6144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c422 (by decide) (by decide) (by decide)) c472

theorem c944 : goal 26 67084319 5 10 5 4 4 [106496, 24, 9, 7] :=
  @splitRule 26 67084319 5 9 5 4 4 [106496, 24, 9, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p656 (by decide) (by decide) (by decide)) p657

theorem c945 : goal 26 67084319 5 11 6 5 4 [24, 9, 7] :=
  @splitRule 26 67084319 5 10 6 5 4 [24, 9, 7] 106496 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c414 (by decide) (by decide) (by decide)) c944

theorem c946 : goal 26 67088415 6 12 6 5 4 [13312, 24, 9, 7] :=
  @pairRule 26 67088415 5 11 6 5 4 [13312, 24, 9, 7] 12 13 (by decide) rfl c945

theorem c947 : goal 26 67093535 6 11 6 5 4 [17408, 13312, 24, 9, 7] :=
  @pinRule 26 67093535 5 11 6 5 4 [17408, 13312, 24, 9, 7] 10 rfl c514

theorem c948 : goal 26 67101727 5 10 6 4 4 [17408, 24, 9, 7] :=
  @pairRule 26 67101727 4 9 6 4 4 [17408, 24, 9, 7] 10 14 (by decide) rfl c519

theorem c949 : goal 26 67105823 6 11 6 4 4 [12288, 17408, 13312, 24, 9, 7] :=
  @pairRule 26 67105823 5 10 6 4 4 [12288, 17408, 13312, 24, 9, 7] 12 13 (by decide) rfl c948

theorem c950 : goal 26 67105823 6 12 6 5 4 [17408, 13312, 24, 9, 7] :=
  @splitRule 26 67105823 6 11 6 5 4 [17408, 13312, 24, 9, 7] 12288 (by decide +kernel) c947 (expand (k' := 6) (z' := 5) (w' := 4) c949 (by decide) (by decide) (by decide))

theorem c951 : goal 26 67105823 6 13 6 5 4 [13312, 24, 9, 7] :=
  @splitRule 26 67105823 6 12 6 5 4 [13312, 24, 9, 7] 17408 (by decide +kernel) c946 c950

theorem c952 : goal 26 67105823 6 14 7 6 4 [24, 9, 7] :=
  @splitRule 26 67105823 6 13 7 6 4 [24, 9, 7] 13312 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c467 (by decide) (by decide) (by decide)) c951

theorem c953 : goal 26 67106335 7 15 7 6 4 [1792, 24, 9, 7] :=
  @pairRule 26 67106335 6 14 7 6 4 [1792, 24, 9, 7] 9 10 (by decide) rfl c952

theorem c954 : goal 26 67096324 5 11 5 4 4 [49156, 2304, 1792] :=
  @splitRule 26 67096324 5 10 5 4 4 [49156, 2304, 1792] 65540 (by decide +kernel) p659 p660

theorem c955 : goal 26 67096324 5 12 6 5 4 [2304, 1792] :=
  @splitRule 26 67096324 5 11 6 5 4 [2304, 1792] 49156 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p658 (by decide) (by decide) (by decide)) c954

theorem c956 : goal 26 67096326 6 13 6 5 4 [2304, 1792, 7] :=
  @pairRule 26 67096326 5 12 6 5 4 [2304, 1792, 7] 1 2 (by decide) rfl c955

theorem c957 : goal 26 66989831 6 9 3 2 4 [131076, 917504, 514, 8193, 2304, 1792, 7] :=
  @splitRule 26 66989831 6 8 3 2 4 [131076, 917504, 514, 8193, 2304, 1792, 7] 3072 (by decide +kernel) p664 (expand (k' := 3) (z' := 2) (w' := 4) p665 (by decide) (by decide) (by decide))

theorem c958 : goal 26 66989831 6 10 3 2 4 [917504, 514, 8193, 2304, 1792, 7] :=
  @splitRule 26 66989831 6 9 3 2 4 [917504, 514, 8193, 2304, 1792, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p663 (by decide) (by decide) (by decide)) c957

theorem c959 : goal 26 66989831 6 11 4 3 4 [514, 8193, 2304, 1792, 7] :=
  @splitRule 26 66989831 6 10 4 3 4 [514, 8193, 2304, 1792, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p662 (by decide) (by decide) (by decide)) c958

theorem c960 : goal 26 66989831 6 12 4 3 4 [8193, 2304, 1792, 7] :=
  @splitRule 26 66989831 6 11 4 3 4 [8193, 2304, 1792, 7] 514 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p661 (by decide) (by decide) (by decide)) c959

theorem c961 : goal 26 67102469 6 10 4 3 4 [147456, 114688, 8193, 2304, 1792, 7] :=
  @pinRule 26 67102469 5 10 4 3 4 [147456, 114688, 8193, 2304, 1792, 7] 8 rfl c501

theorem c962 : goal 26 67104519 6 9 4 3 4 [40960, 2050, 147456, 114688, 8193, 2304, 1792, 7] :=
  @splitRule 26 67104519 6 8 4 3 4 [40960, 2050, 147456, 114688, 8193, 2304, 1792, 7] 131584 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p668 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p669 (by decide) (by decide) (by decide))

theorem c963 : goal 26 67104519 6 10 4 3 4 [2050, 147456, 114688, 8193, 2304, 1792, 7] :=
  @splitRule 26 67104519 6 9 4 3 4 [2050, 147456, 114688, 8193, 2304, 1792, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p667 (by decide) (by decide) (by decide)) c962

theorem c964 : goal 26 67104519 6 11 4 3 4 [147456, 114688, 8193, 2304, 1792, 7] :=
  @splitRule 26 67104519 6 10 4 3 4 [147456, 114688, 8193, 2304, 1792, 7] 2050 (by decide +kernel) c961 c963

theorem c965 : goal 26 67104519 6 12 5 4 4 [114688, 8193, 2304, 1792, 7] :=
  @splitRule 26 67104519 6 11 5 4 4 [114688, 8193, 2304, 1792, 7] 147456 (by decide +kernel) p666 (expand (k' := 5) (z' := 4) (w' := 4) c964 (by decide) (by decide) (by decide))

theorem c966 : goal 26 67104519 6 13 6 5 4 [8193, 2304, 1792, 7] :=
  @splitRule 26 67104519 6 12 6 5 4 [8193, 2304, 1792, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c960 (by decide) (by decide) (by decide)) c965

theorem c967 : goal 26 67104519 6 14 6 5 4 [2304, 1792, 7] :=
  @splitRule 26 67104519 6 13 6 5 4 [2304, 1792, 7] 8193 (by decide +kernel) c956 c966

theorem c968 : goal 26 67104527 7 14 6 5 4 [2304, 1792, 24, 9, 7] :=
  @pinRule 26 67104527 6 14 6 5 4 [2304, 1792, 24, 9, 7] 3 rfl c967

theorem c969 : goal 26 67100687 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67100687 5 11 6 5 4 [9, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p670 (by decide) (by decide) (by decide)) c510

theorem c970 : goal 26 67100703 6 12 6 5 4 [4112, 24, 9, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [4112, 24, 9, 7] 4 rfl c969

theorem c971 : goal 26 67092511 5 10 5 4 4 [114688, 24, 9, 7] :=
  @splitRule 26 67092511 5 9 5 4 4 [114688, 24, 9, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p331 (by decide) (by decide) (by decide)) p354

theorem c972 : goal 26 67092511 5 11 6 5 4 [24, 9, 7] :=
  @splitRule 26 67092511 5 10 6 5 4 [24, 9, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c414 (by decide) (by decide) (by decide)) c971

theorem c973 : goal 26 67096607 6 11 6 5 4 [6144, 4112, 24, 9, 7] :=
  @pinRule 26 67096607 5 11 6 5 4 [6144, 4112, 24, 9, 7] 12 rfl c972

theorem c974 : goal 26 67106847 6 12 6 5 4 [6144, 4112, 24, 9, 7] :=
  @splitRule 26 67106847 6 11 6 5 4 [6144, 4112, 24, 9, 7] 10240 (by decide +kernel) c973 (expand (k' := 6) (z' := 5) (w' := 4) c522 (by decide) (by decide) (by decide))

theorem c975 : goal 26 67106847 6 13 6 5 4 [4112, 24, 9, 7] :=
  @splitRule 26 67106847 6 12 6 5 4 [4112, 24, 9, 7] 6144 (by decide +kernel) c970 c974

theorem c976 : goal 26 67107103 7 13 6 5 4 [4112, 2304, 1792, 24, 9, 7] :=
  @pinRule 26 67107103 6 13 6 5 4 [4112, 2304, 1792, 24, 9, 7] 8 rfl c975

theorem c977 : goal 26 67107871 5 10 6 4 4 [27648, 4112, 24, 9, 7] :=
  @splitRule 26 67107871 5 9 6 4 4 [27648, 4112, 24, 9, 7] 10 (by decide +kernel) p671 (expand (k' := 6) (z' := 4) (w' := 4) c527 (by decide) (by decide) (by decide))

theorem c978 : goal 26 67107871 5 11 7 5 4 [4112, 24, 9, 7] :=
  @splitRule 26 67107871 5 10 7 5 4 [4112, 24, 9, 7] 27648 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c526 (by decide) (by decide) (by decide)) c977

theorem c979 : goal 26 67108127 6 12 7 5 4 [4112, 2304, 24, 9, 7] :=
  @pairRule 26 67108127 5 11 7 5 4 [4112, 2304, 24, 9, 7] 8 11 (by decide) rfl c978

theorem c980 : goal 26 67108639 7 13 7 5 4 [1536, 4112, 2304, 1792, 24, 9, 7] :=
  @pairRule 26 67108639 6 12 7 5 4 [1536, 4112, 2304, 1792, 24, 9, 7] 9 10 (by decide) rfl c979

theorem c981 : goal 26 67108639 7 14 7 5 4 [4112, 2304, 1792, 24, 9, 7] :=
  @splitRule 26 67108639 7 13 7 5 4 [4112, 2304, 1792, 24, 9, 7] 1536 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c976 (by decide) (by decide) (by decide)) c980

theorem c982 : goal 26 67108639 7 15 7 5 4 [2304, 1792, 24, 9, 7] :=
  @splitRule 26 67108639 7 14 7 5 4 [2304, 1792, 24, 9, 7] 4112 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c968 (by decide) (by decide) (by decide)) c981

theorem c983 : goal 26 67108639 7 16 7 6 4 [1792, 24, 9, 7] :=
  @splitRule 26 67108639 7 15 7 6 4 [1792, 24, 9, 7] 2304 (by decide +kernel) c953 (expand (k' := 7) (z' := 6) (w' := 4) c982 (by decide) (by decide) (by decide))

theorem c984 : goal 26 67108639 7 17 8 7 4 [24, 9, 7] :=
  @splitRule 26 67108639 7 16 8 7 4 [24, 9, 7] 1792 (by decide +kernel) (expand (k' := 7) (z' := 7) (w' := 4) c943 (by decide) (by decide) (by decide)) c983

theorem c985 : goal 26 67108671 8 17 8 7 4 [96, 48, 24, 9, 7] :=
  @pinRule 26 67108671 7 17 8 7 4 [96, 48, 24, 9, 7] 5 rfl c984

theorem c986 : goal 26 67096591 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67096591 5 11 6 5 4 [9, 7] 53248 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p670 (by decide) (by decide) (by decide)) c856

theorem c987 : goal 26 67098639 6 13 6 5 4 [7168, 9, 7] :=
  @pairRule 26 67098639 5 12 6 5 4 [7168, 9, 7] 11 12 (by decide) rfl c986

theorem c988 : goal 26 66993167 6 9 3 2 4 [131076, 917504, 2050, 9216, 7168, 9, 7] :=
  @splitRule 26 66993167 6 8 3 2 4 [131076, 917504, 2050, 9216, 7168, 9, 7] 12288 (by decide +kernel) p675 (expand (k' := 3) (z' := 2) (w' := 4) p676 (by decide) (by decide) (by decide))

theorem c989 : goal 26 66993167 6 10 3 2 4 [917504, 2050, 9216, 7168, 9, 7] :=
  @splitRule 26 66993167 6 9 3 2 4 [917504, 2050, 9216, 7168, 9, 7] 131076 (by decide +kernel) (expand (k' := 3) (z' := 2) (w' := 4) p674 (by decide) (by decide) (by decide)) c988

theorem c990 : goal 26 66993167 6 11 4 3 4 [2050, 9216, 7168, 9, 7] :=
  @splitRule 26 66993167 6 10 4 3 4 [2050, 9216, 7168, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p673 (by decide) (by decide) (by decide)) c989

theorem c991 : goal 26 66993167 6 12 4 3 4 [9216, 7168, 9, 7] :=
  @splitRule 26 66993167 6 11 4 3 4 [9216, 7168, 9, 7] 2050 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p672 (by decide) (by decide) (by decide)) c990

theorem c992 : goal 26 67105798 5 10 4 3 4 [147456, 114688, 9216, 7168] :=
  @splitRule 26 67105798 5 9 4 3 4 [147456, 114688, 9216, 7168] 36864 (by decide +kernel) p678 (expand (k' := 4) (z' := 3) (w' := 4) p679 (by decide) (by decide) (by decide))

theorem c993 : goal 26 67105799 6 10 4 3 4 [147456, 114688, 9216, 7168, 9, 7] :=
  @pinRule 26 67105799 5 10 4 3 4 [147456, 114688, 9216, 7168, 9, 7] 0 rfl c992

theorem c994 : goal 26 67107855 6 9 4 3 4 [40960, 2056, 147456, 114688, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 6 8 4 3 4 [40960, 2056, 147456, 114688, 9216, 7168, 9, 7] 131074 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p681 (by decide) (by decide) (by decide)) (expand (k' := 4) (z' := 3) (w' := 4) p682 (by decide) (by decide) (by decide))

theorem c995 : goal 26 67107855 6 10 4 3 4 [2056, 147456, 114688, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 6 9 4 3 4 [2056, 147456, 114688, 9216, 7168, 9, 7] 40960 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p680 (by decide) (by decide) (by decide)) c994

theorem c996 : goal 26 67107855 6 11 4 3 4 [147456, 114688, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 6 10 4 3 4 [147456, 114688, 9216, 7168, 9, 7] 2056 (by decide +kernel) c993 c995

theorem c997 : goal 26 67107855 6 12 5 4 4 [114688, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 6 11 5 4 4 [114688, 9216, 7168, 9, 7] 147456 (by decide +kernel) p677 (expand (k' := 5) (z' := 4) (w' := 4) c996 (by decide) (by decide) (by decide))

theorem c998 : goal 26 67107855 6 13 6 5 4 [9216, 7168, 9, 7] :=
  @splitRule 26 67107855 6 12 6 5 4 [9216, 7168, 9, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c991 (by decide) (by decide) (by decide)) c997

theorem c999 : goal 26 67107855 6 14 6 5 4 [7168, 9, 7] :=
  @splitRule 26 67107855 6 13 6 5 4 [7168, 9, 7] 9216 (by decide +kernel) c987 c998

theorem c1000 : goal 26 67107855 6 15 7 6 4 [9, 7] :=
  @splitRule 26 67107855 6 14 7 6 4 [9, 7] 7168 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c845 (by decide) (by decide) (by decide)) c999

theorem c1001 : goal 26 67107871 7 15 7 6 4 [48, 24, 9, 7] :=
  @pinRule 26 67107871 6 15 7 6 4 [48, 24, 9, 7] 4 rfl c1000

theorem c1002 : goal 26 67084319 5 10 5 4 4 [106496, 24, 9, 7] :=
  @splitRule 26 67084319 5 9 5 4 4 [106496, 24, 9, 7] 393218 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p328 (by decide) (by decide) (by decide)) p657

theorem c1003 : goal 26 67084319 5 11 6 5 4 [24, 9, 7] :=
  @splitRule 26 67084319 5 10 6 5 4 [24, 9, 7] 106496 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c414 (by decide) (by decide) (by decide)) c1002

theorem c1004 : goal 26 67088415 6 12 6 5 4 [14336, 24, 9, 7] :=
  @pairRule 26 67088415 5 11 6 5 4 [14336, 24, 9, 7] 12 13 (by decide) rfl c1003

theorem c1005 : goal 26 67094559 6 11 6 5 4 [18432, 14336, 24, 9, 7] :=
  @pinRule 26 67094559 5 11 6 5 4 [18432, 14336, 24, 9, 7] 11 rfl c972

theorem c1006 : goal 26 67102751 5 10 6 4 4 [18432, 24, 9, 7] :=
  @pairRule 26 67102751 4 9 6 4 4 [18432, 24, 9, 7] 11 14 (by decide) rfl c519

theorem c1007 : goal 26 67106847 6 11 6 4 4 [12288, 18432, 14336, 24, 9, 7] :=
  @pairRule 26 67106847 5 10 6 4 4 [12288, 18432, 14336, 24, 9, 7] 12 13 (by decide) rfl c1006

theorem c1008 : goal 26 67106847 6 12 6 5 4 [18432, 14336, 24, 9, 7] :=
  @splitRule 26 67106847 6 11 6 5 4 [18432, 14336, 24, 9, 7] 12288 (by decide +kernel) c1005 (expand (k' := 6) (z' := 5) (w' := 4) c1007 (by decide) (by decide) (by decide))

theorem c1009 : goal 26 67106847 6 13 6 5 4 [14336, 24, 9, 7] :=
  @splitRule 26 67106847 6 12 6 5 4 [14336, 24, 9, 7] 18432 (by decide +kernel) c1004 c1008

theorem c1010 : goal 26 67106847 6 14 7 6 4 [24, 9, 7] :=
  @splitRule 26 67106847 6 13 7 6 4 [24, 9, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c420 (by decide) (by decide) (by decide)) c1009

theorem c1011 : goal 26 67106879 7 14 7 6 4 [544, 48, 24, 9, 7] :=
  @pinRule 26 67106879 6 14 7 6 4 [544, 48, 24, 9, 7] 5 rfl c1010

theorem c1012 : goal 26 67100687 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67100687 5 11 6 5 4 [9, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p683 (by decide) (by decide) (by decide)) c510

theorem c1013 : goal 26 67100703 6 12 6 5 4 [48, 24, 9, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [48, 24, 9, 7] 4 rfl c1012

theorem c1014 : goal 26 67092543 6 11 6 5 4 [4128, 48, 24, 9, 7] :=
  @pinRule 26 67092543 5 11 6 5 4 [4128, 48, 24, 9, 7] 5 rfl c972

theorem c1015 : goal 26 67104783 5 10 6 4 4 [12288, 4128, 9, 7] :=
  @pinRule 26 67104783 4 10 6 4 4 [12288, 4128, 9, 7] 12 rfl c516

theorem c1016 : goal 26 67104799 6 10 6 4 4 [12288, 4128, 48, 24, 9, 7] :=
  @pinRule 26 67104799 5 10 6 4 4 [12288, 4128, 48, 24, 9, 7] 4 rfl c1015

theorem c1017 : goal 26 67104799 5 10 6 4 4 [12288, 24, 9, 7] :=
  @pairRule 26 67104799 4 9 6 4 4 [12288, 24, 9, 7] 12 13 (by decide) rfl c519

theorem c1018 : goal 26 67104831 6 10 6 4 4 [32, 12288, 4128, 48, 24, 9, 7] :=
  @pinRule 26 67104831 5 10 6 4 4 [32, 12288, 4128, 48, 24, 9, 7] 5 rfl c1017

theorem c1019 : goal 26 67104831 6 11 6 4 4 [12288, 4128, 48, 24, 9, 7] :=
  @splitRule 26 67104831 6 10 6 4 4 [12288, 4128, 48, 24, 9, 7] 32 (by decide +kernel) c1016 c1018

theorem c1020 : goal 26 67104831 6 12 6 5 4 [4128, 48, 24, 9, 7] :=
  @splitRule 26 67104831 6 11 6 5 4 [4128, 48, 24, 9, 7] 12288 (by decide +kernel) c1014 (expand (k' := 6) (z' := 5) (w' := 4) c1019 (by decide) (by decide) (by decide))

theorem c1021 : goal 26 67104831 6 13 6 5 4 [48, 24, 9, 7] :=
  @splitRule 26 67104831 6 12 6 5 4 [48, 24, 9, 7] 4128 (by decide +kernel) c1013 c1020

theorem c1022 : goal 26 67105343 7 13 6 5 4 [1536, 544, 48, 24, 9, 7] :=
  @pinRule 26 67105343 6 13 6 5 4 [1536, 544, 48, 24, 9, 7] 9 rfl c1021

theorem c1023 : goal 26 67106847 5 9 4 3 4 [2052, 49154, 14336, 24, 9, 7] :=
  @splitRule 26 67106847 5 8 4 3 4 [2052, 49154, 14336, 24, 9, 7] 4097 (by decide +kernel) p686 (expand (k' := 4) (z' := 3) (w' := 4) p687 (by decide) (by decide) (by decide))

theorem c1024 : goal 26 67106847 5 10 4 3 4 [49154, 14336, 24, 9, 7] :=
  @splitRule 26 67106847 5 9 4 3 4 [49154, 14336, 24, 9, 7] 2052 (by decide +kernel) p685 c1023

theorem c1025 : goal 26 67106847 5 11 5 4 4 [14336, 24, 9, 7] :=
  @splitRule 26 67106847 5 10 5 4 4 [14336, 24, 9, 7] 49154 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p684 (by decide) (by decide) (by decide)) c1024

theorem c1026 : goal 26 67106847 5 12 7 5 4 [24, 9, 7] :=
  @splitRule 26 67106847 5 11 7 5 4 [24, 9, 7] 14336 (by decide +kernel) c972 (expand (k' := 6) (z' := 4) (w' := 4) c1025 (by decide) (by decide) (by decide))

theorem c1027 : goal 26 67107871 6 12 7 5 4 [3072, 1536, 24, 9, 7] :=
  @pinRule 26 67107871 5 12 7 5 4 [3072, 1536, 24, 9, 7] 10 rfl c1026

theorem c1028 : goal 26 67107903 7 12 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] :=
  @pinRule 26 67107903 6 12 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] 5 rfl c1027

theorem c1029 : goal 26 67076159 5 10 5 4 4 [48, 24, 9, 7] :=
  @splitRule 26 67076159 5 9 5 4 4 [48, 24, 9, 7] 32800 (by decide +kernel) p688 p689

theorem c1030 : goal 26 67106879 5 9 5 3 4 [10, 30720, 48, 24, 9, 7] :=
  @splitRule 26 67106879 5 8 5 3 4 [10, 30720, 48, 24, 9, 7] 2052 (by decide +kernel) p691 (expand (k' := 5) (z' := 3) (w' := 4) p692 (by decide) (by decide) (by decide))

theorem c1031 : goal 26 67106879 5 10 6 4 4 [30720, 48, 24, 9, 7] :=
  @splitRule 26 67106879 5 9 6 4 4 [30720, 48, 24, 9, 7] 10 (by decide +kernel) p690 (expand (k' := 6) (z' := 4) (w' := 4) c1030 (by decide) (by decide) (by decide))

theorem c1032 : goal 26 67106879 5 11 7 5 4 [48, 24, 9, 7] :=
  @splitRule 26 67106879 5 10 7 5 4 [48, 24, 9, 7] 30720 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c1029 (by decide) (by decide) (by decide)) c1031

theorem c1033 : goal 26 67107903 6 12 7 5 4 [3072, 48, 24, 9, 7] :=
  @pairRule 26 67107903 5 11 7 5 4 [3072, 48, 24, 9, 7] 10 11 (by decide) rfl c1032

theorem c1034 : goal 26 67108415 7 12 7 5 4 [512, 3072, 1536, 544, 48, 24, 9, 7] :=
  @pinRule 26 67108415 6 12 7 5 4 [512, 3072, 1536, 544, 48, 24, 9, 7] 9 rfl c1033

theorem c1035 : goal 26 67108415 7 13 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 7 12 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] 512 (by decide +kernel) c1028 c1034

theorem c1036 : goal 26 67108415 7 14 7 5 4 [1536, 544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 7 13 7 5 4 [1536, 544, 48, 24, 9, 7] 3072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1022 (by decide) (by decide) (by decide)) c1035

theorem c1037 : goal 26 67108415 7 15 7 6 4 [544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 7 14 7 6 4 [544, 48, 24, 9, 7] 1536 (by decide +kernel) c1011 (expand (k' := 7) (z' := 6) (w' := 4) c1036 (by decide) (by decide) (by decide))

theorem c1038 : goal 26 67108415 7 16 7 6 4 [48, 24, 9, 7] :=
  @splitRule 26 67108415 7 15 7 6 4 [48, 24, 9, 7] 544 (by decide +kernel) c1001 c1037

theorem c1039 : goal 26 67108479 8 16 7 6 4 [192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108479 7 16 7 6 4 [192, 96, 48, 24, 9, 7] 6 rfl c1038

theorem c1040 : goal 26 67106879 7 14 7 6 4 [96, 48, 24, 9, 7] :=
  @pinRule 26 67106879 6 14 7 6 4 [96, 48, 24, 9, 7] 5 rfl c1010

theorem c1041 : goal 26 67104895 7 13 6 5 4 [1088, 96, 48, 24, 9, 7] :=
  @pinRule 26 67104895 6 13 6 5 4 [1088, 96, 48, 24, 9, 7] 6 rfl c1021

theorem c1042 : goal 26 67107871 6 12 7 5 4 [3072, 1088, 24, 9, 7] :=
  @pinRule 26 67107871 5 12 7 5 4 [3072, 1088, 24, 9, 7] 10 rfl c1026

theorem c1043 : goal 26 67107903 7 12 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] :=
  @pinRule 26 67107903 6 12 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] 5 rfl c1042

theorem c1044 : goal 26 67107967 7 12 7 5 4 [64, 3072, 1088, 96, 48, 24, 9, 7] :=
  @pinRule 26 67107967 6 12 7 5 4 [64, 3072, 1088, 96, 48, 24, 9, 7] 6 rfl c1033

theorem c1045 : goal 26 67107967 7 13 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 7 12 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] 64 (by decide +kernel) c1043 c1044

theorem c1046 : goal 26 67107967 7 14 7 5 4 [1088, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 7 13 7 5 4 [1088, 96, 48, 24, 9, 7] 3072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1041 (by decide) (by decide) (by decide)) c1045

theorem c1047 : goal 26 67107967 7 15 7 6 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 7 14 7 6 4 [96, 48, 24, 9, 7] 1088 (by decide +kernel) c1040 (expand (k' := 7) (z' := 6) (w' := 4) c1046 (by decide) (by decide) (by decide))

theorem c1048 : goal 26 67108095 8 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108095 7 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] 7 rfl c1047

theorem c1049 : goal 26 67096591 4 10 6 4 4 [9, 7] :=
  @splitRule 26 67096591 4 9 6 4 4 [9, 7] 53248 (by decide +kernel) p355 (expand (k' := 5) (z' := 3) (w' := 4) p693 (by decide) (by decide) (by decide))

theorem c1050 : goal 26 67098639 5 11 6 4 4 [7168, 9, 7] :=
  @pairRule 26 67098639 4 10 6 4 4 [7168, 9, 7] 11 12 (by decide) rfl c1049

theorem c1051 : goal 26 67107855 5 9 4 3 4 [20482, 2056, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 8 4 3 4 [20482, 2056, 9216, 7168, 9, 7] 8196 (by decide +kernel) p696 (expand (k' := 4) (z' := 3) (w' := 4) p697 (by decide) (by decide) (by decide))

theorem c1052 : goal 26 67107855 5 10 5 4 4 [2056, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 9 5 4 4 [2056, 9216, 7168, 9, 7] 20482 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p695 (by decide) (by decide) (by decide)) c1051

theorem c1053 : goal 26 67107855 5 11 5 4 4 [9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 10 5 4 4 [9216, 7168, 9, 7] 2056 (by decide +kernel) p694 c1052

theorem c1054 : goal 26 67107855 5 12 6 4 4 [7168, 9, 7] :=
  @splitRule 26 67107855 5 11 6 4 4 [7168, 9, 7] 9216 (by decide +kernel) c1050 (expand (k' := 6) (z' := 4) (w' := 4) c1053 (by decide) (by decide) (by decide))

theorem c1055 : goal 26 67107855 5 13 7 5 4 [9, 7] :=
  @splitRule 26 67107855 5 12 7 5 4 [9, 7] 7168 (by decide +kernel) c969 c1054

theorem c1056 : goal 26 67107871 6 13 7 5 4 [48, 24, 9, 7] :=
  @pinRule 26 67107871 5 13 7 5 4 [48, 24, 9, 7] 4 rfl c1055

theorem c1057 : goal 26 67107844 3 10 7 5 4 [] :=
  @splitRule 26 67107844 3 9 7 5 4 [] 7172 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) p566 (by decide) (by decide) (by decide)) p698

theorem c1058 : goal 26 67107846 4 11 7 5 4 [7] :=
  @pairRule 26 67107846 3 10 7 5 4 [7] 1 2 (by decide) rfl c1057

theorem c1059 : goal 26 67092999 4 10 5 4 4 [513, 7] :=
  @splitRule 26 67092999 4 9 5 4 4 [513, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p699 (by decide) (by decide) (by decide)) p700

theorem c1060 : goal 26 67108359 4 10 5 3 4 [15360, 513, 7] :=
  @splitRule 26 67108359 4 9 5 3 4 [15360, 513, 7] 1536 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p701 (by decide) (by decide) (by decide)) p702

theorem c1061 : goal 26 67108359 4 11 6 4 4 [513, 7] :=
  @splitRule 26 67108359 4 10 6 4 4 [513, 7] 15360 (by decide +kernel) c1059 c1060

theorem c1062 : goal 26 67108359 4 12 7 5 4 [7] :=
  @splitRule 26 67108359 4 11 7 5 4 [7] 513 (by decide +kernel) c1058 (expand (k' := 7) (z' := 5) (w' := 4) c1061 (by decide) (by decide) (by decide))

theorem c1063 : goal 26 67108391 5 12 7 5 4 [544, 48, 7] :=
  @pinRule 26 67108391 4 12 7 5 4 [544, 48, 7] 5 rfl c1062

theorem c1064 : goal 26 67108399 6 12 7 5 4 [544, 48, 24, 9, 7] :=
  @pinRule 26 67108399 5 12 7 5 4 [544, 48, 24, 9, 7] 3 rfl c1063

theorem c1065 : goal 26 67108367 4 10 6 4 4 [7680, 9, 7] :=
  @splitRule 26 67108367 4 9 6 4 4 [7680, 9, 7] 520 (by decide +kernel) p703 (expand (k' := 6) (z' := 4) (w' := 4) p704 (by decide) (by decide) (by decide))

theorem c1066 : goal 26 67108367 4 11 7 5 4 [9, 7] :=
  @splitRule 26 67108367 4 10 7 5 4 [9, 7] 7680 (by decide +kernel) (expand (k' := 6) (z' := 5) (w' := 4) c516 (by decide) (by decide) (by decide)) c1065

theorem c1067 : goal 26 67108399 5 12 7 5 4 [544, 9, 7] :=
  @pairRule 26 67108399 4 11 7 5 4 [544, 9, 7] 5 9 (by decide) rfl c1066

theorem c1068 : goal 26 67108415 6 12 7 5 4 [16, 544, 48, 24, 9, 7] :=
  @pinRule 26 67108415 5 12 7 5 4 [16, 544, 48, 24, 9, 7] 4 rfl c1067

theorem c1069 : goal 26 67108415 6 13 7 5 4 [544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 6 12 7 5 4 [544, 48, 24, 9, 7] 16 (by decide +kernel) c1064 c1068

theorem c1070 : goal 26 67108415 6 14 7 5 4 [48, 24, 9, 7] :=
  @splitRule 26 67108415 6 13 7 5 4 [48, 24, 9, 7] 544 (by decide +kernel) c1056 c1069

theorem c1071 : goal 26 67108671 7 14 7 5 4 [768, 384, 48, 24, 9, 7] :=
  @pinRule 26 67108671 6 14 7 5 4 [768, 384, 48, 24, 9, 7] 8 rfl c1070

theorem c1072 : goal 26 67108735 8 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108735 7 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] 6 rfl c1071

theorem c1073 : goal 26 67092543 6 11 6 5 4 [96, 48, 24, 9, 7] :=
  @pinRule 26 67092543 5 11 6 5 4 [96, 48, 24, 9, 7] 5 rfl c972

theorem c1074 : goal 26 67100751 5 10 6 4 4 [8256, 96, 9, 7] :=
  @pinRule 26 67100751 4 10 6 4 4 [8256, 96, 9, 7] 6 rfl c516

theorem c1075 : goal 26 67100767 6 10 6 4 4 [8256, 96, 48, 24, 9, 7] :=
  @pinRule 26 67100767 5 10 6 4 4 [8256, 96, 48, 24, 9, 7] 4 rfl c1074

theorem c1076 : goal 26 67100767 5 10 6 4 4 [8256, 24, 9, 7] :=
  @pairRule 26 67100767 4 9 6 4 4 [8256, 24, 9, 7] 6 13 (by decide) rfl c519

theorem c1077 : goal 26 67100799 6 10 6 4 4 [32, 8256, 96, 48, 24, 9, 7] :=
  @pinRule 26 67100799 5 10 6 4 4 [32, 8256, 96, 48, 24, 9, 7] 5 rfl c1076

theorem c1078 : goal 26 67100799 6 11 6 4 4 [8256, 96, 48, 24, 9, 7] :=
  @splitRule 26 67100799 6 10 6 4 4 [8256, 96, 48, 24, 9, 7] 32 (by decide +kernel) c1075 c1077

theorem c1079 : goal 26 67100799 6 12 6 5 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67100799 6 11 6 5 4 [96, 48, 24, 9, 7] 8256 (by decide +kernel) c1073 (expand (k' := 6) (z' := 5) (w' := 4) c1078 (by decide) (by decide) (by decide))

theorem c1080 : goal 26 67083384 5 10 5 4 4 [7680, 96, 48, 24] :=
  @splitRule 26 67083384 5 9 5 4 4 [7680, 96, 48, 24] 32776 (by decide +kernel) p705 (expand (k' := 5) (z' := 4) (w' := 4) p706 (by decide) (by decide) (by decide))

theorem c1081 : goal 26 67083385 6 10 5 4 4 [7680, 96, 48, 24, 9, 7] :=
  @pinRule 26 67083385 5 10 5 4 4 [7680, 96, 48, 24, 9, 7] 0 rfl c1080

theorem c1082 : goal 26 67075141 4 9 5 3 4 [24580, 7680, 7] :=
  @splitRule 26 67075141 4 8 5 3 4 [24580, 7680, 7] 9216 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p707 (by decide) (by decide) (by decide)) p708

theorem c1083 : goal 26 67075173 5 9 5 3 4 [24580, 7680, 96, 48, 7] :=
  @pinRule 26 67075173 4 9 5 3 4 [24580, 7680, 96, 48, 7] 5 rfl c1082

theorem c1084 : goal 26 67075181 6 9 5 3 4 [24580, 7680, 96, 48, 24, 9, 7] :=
  @pinRule 26 67075181 5 9 5 3 4 [24580, 7680, 96, 48, 24, 9, 7] 3 rfl c1083

theorem c1085 : goal 26 67107965 6 9 5 3 4 [32784, 24580, 7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107965 6 8 5 3 4 [32784, 24580, 7680, 96, 48, 24, 9, 7] 65600 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p709 (by decide) (by decide) (by decide)) p710

theorem c1086 : goal 26 67107965 6 10 5 3 4 [24580, 7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107965 6 9 5 3 4 [24580, 7680, 96, 48, 24, 9, 7] 32784 (by decide +kernel) c1084 c1085

theorem c1087 : goal 26 67107965 6 11 6 4 4 [7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107965 6 10 6 4 4 [7680, 96, 48, 24, 9, 7] 24580 (by decide +kernel) c1081 c1086

theorem c1088 : goal 26 67100278 5 9 5 3 4 [1028, 514, 7680, 96, 48, 7] :=
  @splitRule 26 67100278 5 8 5 3 4 [1028, 514, 7680, 96, 48, 7] 512 (by decide +kernel) p712 p713

theorem c1089 : goal 26 67100278 5 10 5 3 4 [514, 7680, 96, 48, 7] :=
  @splitRule 26 67100278 5 9 5 3 4 [514, 7680, 96, 48, 7] 1028 (by decide +kernel) (expand (k' := 5) (z' := 3) (w' := 4) p711 (by decide) (by decide) (by decide)) c1088

theorem c1090 : goal 26 67100286 6 10 5 3 4 [514, 7680, 96, 48, 24, 9, 7] :=
  @pinRule 26 67100286 5 10 5 3 4 [514, 7680, 96, 48, 24, 9, 7] 3 rfl c1089

theorem c1091 : goal 26 67108479 6 9 5 3 4 [12, 8193, 514, 7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108479 6 8 5 3 4 [12, 8193, 514, 7680, 96, 48, 24, 9, 7] 8208 (by decide +kernel) p715 (expand (k' := 5) (z' := 3) (w' := 4) p716 (by decide) (by decide) (by decide))

theorem c1092 : goal 26 67108479 6 10 5 3 4 [8193, 514, 7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108479 6 9 5 3 4 [8193, 514, 7680, 96, 48, 24, 9, 7] 12 (by decide +kernel) p714 c1091

theorem c1093 : goal 26 67108479 6 11 5 3 4 [514, 7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108479 6 10 5 3 4 [514, 7680, 96, 48, 24, 9, 7] 8193 (by decide +kernel) c1090 c1092

theorem c1094 : goal 26 67108479 6 12 6 4 4 [7680, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108479 6 11 6 4 4 [7680, 96, 48, 24, 9, 7] 514 (by decide +kernel) c1087 (expand (k' := 6) (z' := 4) (w' := 4) c1093 (by decide) (by decide) (by decide))

theorem c1095 : goal 26 67108479 6 13 7 5 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67108479 6 12 7 5 4 [96, 48, 24, 9, 7] 7680 (by decide +kernel) c1079 c1094

theorem c1096 : goal 26 67108735 7 14 7 5 4 [768, 96, 48, 24, 9, 7] :=
  @pairRule 26 67108735 6 13 7 5 4 [768, 96, 48, 24, 9, 7] 8 9 (by decide) rfl c1095

theorem c1097 : goal 26 67108863 8 14 7 5 4 [128, 768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108863 7 14 7 5 4 [128, 768, 384, 192, 96, 48, 24, 9, 7] 7 rfl c1096

theorem c1098 : goal 26 67108863 8 15 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] 128 (by decide +kernel) c1072 c1097

theorem c1099 : goal 26 67108863 8 16 7 6 4 [384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] 768 (by decide +kernel) c1048 (expand (k' := 7) (z' := 6) (w' := 4) c1098 (by decide) (by decide) (by decide))

theorem c1100 : goal 26 67108863 8 17 7 6 4 [192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 16 7 6 4 [192, 96, 48, 24, 9, 7] 384 (by decide +kernel) c1039 c1099

theorem c1101 : goal 26 67108863 8 18 8 7 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 17 8 7 4 [96, 48, 24, 9, 7] 192 (by decide +kernel) c985 (expand (k' := 8) (z' := 7) (w' := 4) c1100 (by decide) (by decide) (by decide))

theorem c1102 : goal 26 67108863 8 19 8 8 4 [48, 24, 9, 7] :=
  @splitRule 26 67108863 8 18 8 8 4 [48, 24, 9, 7] 96 (by decide +kernel) c942 (expand (k' := 8) (z' := 8) (w' := 4) c1101 (by decide) (by decide) (by decide))

theorem c1103 : goal 26 67100703 7 14 2 2 4 [24576, 24, 9, 7] :=
  @pairRule 26 67100703 6 13 2 2 4 [24576, 24, 9, 7] 13 14 (by decide) rfl c477

theorem c1104 : goal 26 67100703 7 15 2 2 4 [24, 9, 7] :=
  @splitRule 26 67100703 7 14 2 2 4 [24, 9, 7] 24576 (by decide +kernel) (expand (k' := 2) (z' := 2) (w' := 4) p288 (by decide) (by decide) (by decide)) c1103

theorem c1105 : goal 26 67106847 7 16 5 4 4 [24, 9, 7] :=
  @splitRule 26 67106847 7 15 5 4 4 [24, 9, 7] 6144 (by decide +kernel) (expand (k' := 5) (z' := 4) (w' := 4) c1104 (by decide) (by decide) (by decide)) c472

theorem c1106 : goal 26 67076127 5 10 2 2 4 [32770, 24, 9, 7] :=
  @splitRule 26 67076127 5 9 2 2 4 [32770, 24, 9, 7] 65552 (by decide +kernel) p717 p324

theorem c1107 : goal 26 67076127 5 11 2 2 4 [24, 9, 7] :=
  @splitRule 26 67076127 5 10 2 2 4 [24, 9, 7] 32770 (by decide +kernel) p292 c1106

theorem c1108 : goal 26 67092511 6 12 2 2 4 [49152, 24, 9, 7] :=
  @pairRule 26 67092511 5 11 2 2 4 [49152, 24, 9, 7] 14 15 (by decide) rfl c1107

theorem c1109 : goal 26 67092511 6 13 2 2 4 [24, 9, 7] :=
  @splitRule 26 67092511 6 12 2 2 4 [24, 9, 7] 49152 (by decide +kernel) c416 c1108

theorem c1110 : goal 26 67088415 6 12 6 5 4 [13312, 24, 9, 7] :=
  @pairRule 26 67088415 5 11 6 5 4 [13312, 24, 9, 7] 12 13 (by decide) rfl c1003

theorem c1111 : goal 26 67093535 6 11 6 5 4 [17408, 13312, 24, 9, 7] :=
  @pinRule 26 67093535 5 11 6 5 4 [17408, 13312, 24, 9, 7] 10 rfl c972

theorem c1112 : goal 26 67105823 6 12 6 5 4 [17408, 13312, 24, 9, 7] :=
  @splitRule 26 67105823 6 11 6 5 4 [17408, 13312, 24, 9, 7] 12288 (by decide +kernel) c1111 (expand (k' := 6) (z' := 5) (w' := 4) c949 (by decide) (by decide) (by decide))

theorem c1113 : goal 26 67105823 6 13 6 5 4 [13312, 24, 9, 7] :=
  @splitRule 26 67105823 6 12 6 5 4 [13312, 24, 9, 7] 17408 (by decide +kernel) c1110 c1112

theorem c1114 : goal 26 67105823 6 14 7 6 4 [24, 9, 7] :=
  @splitRule 26 67105823 6 13 7 6 4 [24, 9, 7] 13312 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c1109 (by decide) (by decide) (by decide)) c1113

theorem c1115 : goal 26 67106335 7 15 7 6 4 [1792, 24, 9, 7] :=
  @pairRule 26 67106335 6 14 7 6 4 [1792, 24, 9, 7] 9 10 (by decide) rfl c1114

theorem c1116 : goal 26 67096324 5 12 6 5 4 [2304, 1792] :=
  @splitRule 26 67096324 5 11 6 5 4 [2304, 1792] 49156 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p718 (by decide) (by decide) (by decide)) c954

theorem c1117 : goal 26 67096326 6 13 6 5 4 [2304, 1792, 7] :=
  @pairRule 26 67096326 5 12 6 5 4 [2304, 1792, 7] 1 2 (by decide) rfl c1116

theorem c1118 : goal 26 67104519 6 14 6 5 4 [2304, 1792, 7] :=
  @splitRule 26 67104519 6 13 6 5 4 [2304, 1792, 7] 8193 (by decide +kernel) c1117 c966

theorem c1119 : goal 26 67104527 7 14 6 5 4 [2304, 1792, 24, 9, 7] :=
  @pinRule 26 67104527 6 14 6 5 4 [2304, 1792, 24, 9, 7] 3 rfl c1118

theorem c1120 : goal 26 67100687 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67100687 5 11 6 5 4 [9, 7] 57344 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p719 (by decide) (by decide) (by decide)) c510

theorem c1121 : goal 26 67100703 6 12 6 5 4 [4112, 24, 9, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [4112, 24, 9, 7] 4 rfl c1120

theorem c1122 : goal 26 67106847 6 13 6 5 4 [4112, 24, 9, 7] :=
  @splitRule 26 67106847 6 12 6 5 4 [4112, 24, 9, 7] 6144 (by decide +kernel) c1121 c974

theorem c1123 : goal 26 67107103 7 13 6 5 4 [4112, 2304, 1792, 24, 9, 7] :=
  @pinRule 26 67107103 6 13 6 5 4 [4112, 2304, 1792, 24, 9, 7] 8 rfl c1122

theorem c1124 : goal 26 67108639 7 14 7 5 4 [4112, 2304, 1792, 24, 9, 7] :=
  @splitRule 26 67108639 7 13 7 5 4 [4112, 2304, 1792, 24, 9, 7] 1536 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1123 (by decide) (by decide) (by decide)) c980

theorem c1125 : goal 26 67108639 7 15 7 5 4 [2304, 1792, 24, 9, 7] :=
  @splitRule 26 67108639 7 14 7 5 4 [2304, 1792, 24, 9, 7] 4112 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1119 (by decide) (by decide) (by decide)) c1124

theorem c1126 : goal 26 67108639 7 16 7 6 4 [1792, 24, 9, 7] :=
  @splitRule 26 67108639 7 15 7 6 4 [1792, 24, 9, 7] 2304 (by decide +kernel) c1115 (expand (k' := 7) (z' := 6) (w' := 4) c1125 (by decide) (by decide) (by decide))

theorem c1127 : goal 26 67108639 7 17 8 7 4 [24, 9, 7] :=
  @splitRule 26 67108639 7 16 8 7 4 [24, 9, 7] 1792 (by decide +kernel) (expand (k' := 7) (z' := 7) (w' := 4) c1105 (by decide) (by decide) (by decide)) c1126

theorem c1128 : goal 26 67108671 8 17 8 7 4 [96, 48, 24, 9, 7] :=
  @pinRule 26 67108671 7 17 8 7 4 [96, 48, 24, 9, 7] 5 rfl c1127

theorem c1129 : goal 26 67096591 5 12 6 5 4 [9, 7] :=
  @splitRule 26 67096591 5 11 6 5 4 [9, 7] 53248 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) p719 (by decide) (by decide) (by decide)) c856

theorem c1130 : goal 26 67098639 6 13 6 5 4 [7168, 9, 7] :=
  @pairRule 26 67098639 5 12 6 5 4 [7168, 9, 7] 11 12 (by decide) rfl c1129

theorem c1131 : goal 26 67107855 6 14 6 5 4 [7168, 9, 7] :=
  @splitRule 26 67107855 6 13 6 5 4 [7168, 9, 7] 9216 (by decide +kernel) c1130 c998

theorem c1132 : goal 26 67107855 6 15 7 6 4 [9, 7] :=
  @splitRule 26 67107855 6 14 7 6 4 [9, 7] 7168 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c845 (by decide) (by decide) (by decide)) c1131

theorem c1133 : goal 26 67107871 7 15 7 6 4 [48, 24, 9, 7] :=
  @pinRule 26 67107871 6 15 7 6 4 [48, 24, 9, 7] 4 rfl c1132

theorem c1134 : goal 26 67106847 6 14 7 6 4 [24, 9, 7] :=
  @splitRule 26 67106847 6 13 7 6 4 [24, 9, 7] 14336 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c477 (by decide) (by decide) (by decide)) c1009

theorem c1135 : goal 26 67106879 7 14 7 6 4 [544, 48, 24, 9, 7] :=
  @pinRule 26 67106879 6 14 7 6 4 [544, 48, 24, 9, 7] 5 rfl c1134

theorem c1136 : goal 26 67100703 6 12 6 5 4 [48, 24, 9, 7] :=
  @pinRule 26 67100703 5 12 6 5 4 [48, 24, 9, 7] 4 rfl c511

theorem c1137 : goal 26 67104831 6 13 6 5 4 [48, 24, 9, 7] :=
  @splitRule 26 67104831 6 12 6 5 4 [48, 24, 9, 7] 4128 (by decide +kernel) c1136 c1020

theorem c1138 : goal 26 67105343 7 13 6 5 4 [1536, 544, 48, 24, 9, 7] :=
  @pinRule 26 67105343 6 13 6 5 4 [1536, 544, 48, 24, 9, 7] 9 rfl c1137

theorem c1139 : goal 26 67106847 5 10 4 3 4 [49154, 14336, 24, 9, 7] :=
  @splitRule 26 67106847 5 9 4 3 4 [49154, 14336, 24, 9, 7] 2052 (by decide +kernel) p720 p721

theorem c1140 : goal 26 67106847 5 11 5 4 4 [14336, 24, 9, 7] :=
  @splitRule 26 67106847 5 10 5 4 4 [14336, 24, 9, 7] 49154 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p684 (by decide) (by decide) (by decide)) c1139

theorem c1141 : goal 26 67106847 5 12 7 5 4 [24, 9, 7] :=
  @splitRule 26 67106847 5 11 7 5 4 [24, 9, 7] 14336 (by decide +kernel) c972 (expand (k' := 6) (z' := 4) (w' := 4) c1140 (by decide) (by decide) (by decide))

theorem c1142 : goal 26 67107871 6 12 7 5 4 [3072, 1536, 24, 9, 7] :=
  @pinRule 26 67107871 5 12 7 5 4 [3072, 1536, 24, 9, 7] 10 rfl c1141

theorem c1143 : goal 26 67107903 7 12 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] :=
  @pinRule 26 67107903 6 12 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] 5 rfl c1142

theorem c1144 : goal 26 67108415 7 13 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 7 12 7 5 4 [3072, 1536, 544, 48, 24, 9, 7] 512 (by decide +kernel) c1143 c1034

theorem c1145 : goal 26 67108415 7 14 7 5 4 [1536, 544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 7 13 7 5 4 [1536, 544, 48, 24, 9, 7] 3072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1138 (by decide) (by decide) (by decide)) c1144

theorem c1146 : goal 26 67108415 7 15 7 6 4 [544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 7 14 7 6 4 [544, 48, 24, 9, 7] 1536 (by decide +kernel) c1135 (expand (k' := 7) (z' := 6) (w' := 4) c1145 (by decide) (by decide) (by decide))

theorem c1147 : goal 26 67108415 7 16 7 6 4 [48, 24, 9, 7] :=
  @splitRule 26 67108415 7 15 7 6 4 [48, 24, 9, 7] 544 (by decide +kernel) c1133 c1146

theorem c1148 : goal 26 67108479 8 16 7 6 4 [192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108479 7 16 7 6 4 [192, 96, 48, 24, 9, 7] 6 rfl c1147

theorem c1149 : goal 26 67106879 7 14 7 6 4 [96, 48, 24, 9, 7] :=
  @pinRule 26 67106879 6 14 7 6 4 [96, 48, 24, 9, 7] 5 rfl c1134

theorem c1150 : goal 26 67104895 7 13 6 5 4 [1088, 96, 48, 24, 9, 7] :=
  @pinRule 26 67104895 6 13 6 5 4 [1088, 96, 48, 24, 9, 7] 6 rfl c1137

theorem c1151 : goal 26 67107871 6 12 7 5 4 [3072, 1088, 24, 9, 7] :=
  @pinRule 26 67107871 5 12 7 5 4 [3072, 1088, 24, 9, 7] 10 rfl c1141

theorem c1152 : goal 26 67107903 7 12 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] :=
  @pinRule 26 67107903 6 12 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] 5 rfl c1151

theorem c1153 : goal 26 67107967 7 13 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 7 12 7 5 4 [3072, 1088, 96, 48, 24, 9, 7] 64 (by decide +kernel) c1152 c1044

theorem c1154 : goal 26 67107967 7 14 7 5 4 [1088, 96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 7 13 7 5 4 [1088, 96, 48, 24, 9, 7] 3072 (by decide +kernel) (expand (k' := 7) (z' := 5) (w' := 4) c1150 (by decide) (by decide) (by decide)) c1153

theorem c1155 : goal 26 67107967 7 15 7 6 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67107967 7 14 7 6 4 [96, 48, 24, 9, 7] 1088 (by decide +kernel) c1149 (expand (k' := 7) (z' := 6) (w' := 4) c1154 (by decide) (by decide) (by decide))

theorem c1156 : goal 26 67108095 8 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108095 7 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] 7 rfl c1155

theorem c1157 : goal 26 67107855 5 9 4 3 4 [20482, 2056, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 8 4 3 4 [20482, 2056, 9216, 7168, 9, 7] 8196 (by decide +kernel) p723 (expand (k' := 4) (z' := 3) (w' := 4) p697 (by decide) (by decide) (by decide))

theorem c1158 : goal 26 67107855 5 10 5 4 4 [2056, 9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 9 5 4 4 [2056, 9216, 7168, 9, 7] 20482 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p695 (by decide) (by decide) (by decide)) c1157

theorem c1159 : goal 26 67107855 5 11 5 4 4 [9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 10 5 4 4 [9216, 7168, 9, 7] 2056 (by decide +kernel) p722 c1158

theorem c1160 : goal 26 67107855 5 12 6 4 4 [7168, 9, 7] :=
  @splitRule 26 67107855 5 11 6 4 4 [7168, 9, 7] 9216 (by decide +kernel) c1050 (expand (k' := 6) (z' := 4) (w' := 4) c1159 (by decide) (by decide) (by decide))

theorem c1161 : goal 26 67107855 5 13 7 5 4 [9, 7] :=
  @splitRule 26 67107855 5 12 7 5 4 [9, 7] 7168 (by decide +kernel) c1120 c1160

theorem c1162 : goal 26 67107871 6 13 7 5 4 [48, 24, 9, 7] :=
  @pinRule 26 67107871 5 13 7 5 4 [48, 24, 9, 7] 4 rfl c1161

theorem c1163 : goal 26 67092999 4 10 5 4 4 [513, 7] :=
  @splitRule 26 67092999 4 9 5 4 4 [513, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p724 (by decide) (by decide) (by decide)) p700

theorem c1164 : goal 26 67108359 4 11 6 4 4 [513, 7] :=
  @splitRule 26 67108359 4 10 6 4 4 [513, 7] 15360 (by decide +kernel) c1163 c1060

theorem c1165 : goal 26 67108359 4 12 7 5 4 [7] :=
  @splitRule 26 67108359 4 11 7 5 4 [7] 513 (by decide +kernel) c1058 (expand (k' := 7) (z' := 5) (w' := 4) c1164 (by decide) (by decide) (by decide))

theorem c1166 : goal 26 67108391 5 12 7 5 4 [544, 48, 7] :=
  @pinRule 26 67108391 4 12 7 5 4 [544, 48, 7] 5 rfl c1165

theorem c1167 : goal 26 67108399 6 12 7 5 4 [544, 48, 24, 9, 7] :=
  @pinRule 26 67108399 5 12 7 5 4 [544, 48, 24, 9, 7] 3 rfl c1166

theorem c1168 : goal 26 67108415 6 13 7 5 4 [544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 6 12 7 5 4 [544, 48, 24, 9, 7] 16 (by decide +kernel) c1167 c1068

theorem c1169 : goal 26 67108415 6 14 7 5 4 [48, 24, 9, 7] :=
  @splitRule 26 67108415 6 13 7 5 4 [48, 24, 9, 7] 544 (by decide +kernel) c1162 c1168

theorem c1170 : goal 26 67108671 7 14 7 5 4 [768, 384, 48, 24, 9, 7] :=
  @pinRule 26 67108671 6 14 7 5 4 [768, 384, 48, 24, 9, 7] 8 rfl c1169

theorem c1171 : goal 26 67108735 8 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108735 7 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] 6 rfl c1170

theorem c1172 : goal 26 67108863 8 15 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] 128 (by decide +kernel) c1171 c1097

theorem c1173 : goal 26 67108863 8 16 7 6 4 [384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] 768 (by decide +kernel) c1156 (expand (k' := 7) (z' := 6) (w' := 4) c1172 (by decide) (by decide) (by decide))

theorem c1174 : goal 26 67108863 8 17 7 6 4 [192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 16 7 6 4 [192, 96, 48, 24, 9, 7] 384 (by decide +kernel) c1148 c1173

theorem c1175 : goal 26 67108863 8 18 8 7 4 [96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 17 8 7 4 [96, 48, 24, 9, 7] 192 (by decide +kernel) c1128 (expand (k' := 8) (z' := 7) (w' := 4) c1174 (by decide) (by decide) (by decide))

theorem c1176 : goal 26 67098639 6 13 6 5 4 [7168, 9, 7] :=
  @pairRule 26 67098639 5 12 6 5 4 [7168, 9, 7] 11 12 (by decide) rfl c857

theorem c1177 : goal 26 66993167 6 11 4 3 4 [2050, 9216, 7168, 9, 7] :=
  @splitRule 26 66993167 6 10 4 3 4 [2050, 9216, 7168, 9, 7] 917504 (by decide +kernel) (expand (k' := 3) (z' := 3) (w' := 4) p725 (by decide) (by decide) (by decide)) c989

theorem c1178 : goal 26 66993167 6 12 4 3 4 [9216, 7168, 9, 7] :=
  @splitRule 26 66993167 6 11 4 3 4 [9216, 7168, 9, 7] 2050 (by decide +kernel) (expand (k' := 4) (z' := 3) (w' := 4) p672 (by decide) (by decide) (by decide)) c1177

theorem c1179 : goal 26 67107855 6 13 6 5 4 [9216, 7168, 9, 7] :=
  @splitRule 26 67107855 6 12 6 5 4 [9216, 7168, 9, 7] 114688 (by decide +kernel) (expand (k' := 5) (z' := 5) (w' := 4) c1178 (by decide) (by decide) (by decide)) c997

theorem c1180 : goal 26 67107855 6 14 6 5 4 [7168, 9, 7] :=
  @splitRule 26 67107855 6 13 6 5 4 [7168, 9, 7] 9216 (by decide +kernel) c1176 c1179

theorem c1181 : goal 26 67107855 6 15 7 6 4 [9, 7] :=
  @splitRule 26 67107855 6 14 7 6 4 [9, 7] 7168 (by decide +kernel) (expand (k' := 6) (z' := 6) (w' := 4) c845 (by decide) (by decide) (by decide)) c1180

theorem c1182 : goal 26 67107871 7 15 7 6 4 [48, 24, 9, 7] :=
  @pinRule 26 67107871 6 15 7 6 4 [48, 24, 9, 7] 4 rfl c1181

theorem c1183 : goal 26 67108415 7 16 7 6 4 [48, 24, 9, 7] :=
  @splitRule 26 67108415 7 15 7 6 4 [48, 24, 9, 7] 544 (by decide +kernel) c1182 c1146

theorem c1184 : goal 26 67108479 8 16 7 6 4 [192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108479 7 16 7 6 4 [192, 96, 48, 24, 9, 7] 6 rfl c1183

theorem c1185 : goal 26 67107855 5 11 5 4 4 [9216, 7168, 9, 7] :=
  @splitRule 26 67107855 5 10 5 4 4 [9216, 7168, 9, 7] 2056 (by decide +kernel) p694 c1158

theorem c1186 : goal 26 67107855 5 12 6 4 4 [7168, 9, 7] :=
  @splitRule 26 67107855 5 11 6 4 4 [7168, 9, 7] 9216 (by decide +kernel) c1050 (expand (k' := 6) (z' := 4) (w' := 4) c1185 (by decide) (by decide) (by decide))

theorem c1187 : goal 26 67107855 5 13 7 5 4 [9, 7] :=
  @splitRule 26 67107855 5 12 7 5 4 [9, 7] 7168 (by decide +kernel) c511 c1186

theorem c1188 : goal 26 67107871 6 13 7 5 4 [48, 24, 9, 7] :=
  @pinRule 26 67107871 5 13 7 5 4 [48, 24, 9, 7] 4 rfl c1187

theorem c1189 : goal 26 67092999 4 10 5 4 4 [513, 7] :=
  @splitRule 26 67092999 4 9 5 4 4 [513, 7] 114688 (by decide +kernel) (expand (k' := 4) (z' := 4) (w' := 4) p726 (by decide) (by decide) (by decide)) p700

theorem c1190 : goal 26 67108359 4 11 6 4 4 [513, 7] :=
  @splitRule 26 67108359 4 10 6 4 4 [513, 7] 15360 (by decide +kernel) c1189 c1060

theorem c1191 : goal 26 67108359 4 12 7 5 4 [7] :=
  @splitRule 26 67108359 4 11 7 5 4 [7] 513 (by decide +kernel) c1058 (expand (k' := 7) (z' := 5) (w' := 4) c1190 (by decide) (by decide) (by decide))

theorem c1192 : goal 26 67108391 5 12 7 5 4 [544, 48, 7] :=
  @pinRule 26 67108391 4 12 7 5 4 [544, 48, 7] 5 rfl c1191

theorem c1193 : goal 26 67108399 6 12 7 5 4 [544, 48, 24, 9, 7] :=
  @pinRule 26 67108399 5 12 7 5 4 [544, 48, 24, 9, 7] 3 rfl c1192

theorem c1194 : goal 26 67108415 6 13 7 5 4 [544, 48, 24, 9, 7] :=
  @splitRule 26 67108415 6 12 7 5 4 [544, 48, 24, 9, 7] 16 (by decide +kernel) c1193 c1068

theorem c1195 : goal 26 67108415 6 14 7 5 4 [48, 24, 9, 7] :=
  @splitRule 26 67108415 6 13 7 5 4 [48, 24, 9, 7] 544 (by decide +kernel) c1188 c1194

theorem c1196 : goal 26 67108671 7 14 7 5 4 [768, 384, 48, 24, 9, 7] :=
  @pinRule 26 67108671 6 14 7 5 4 [768, 384, 48, 24, 9, 7] 8 rfl c1195

theorem c1197 : goal 26 67108735 8 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] :=
  @pinRule 26 67108735 7 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] 6 rfl c1196

theorem c1198 : goal 26 67108863 8 15 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 14 7 5 4 [768, 384, 192, 96, 48, 24, 9, 7] 128 (by decide +kernel) c1197 c1097

theorem c1199 : goal 26 67108863 8 16 7 6 4 [384, 192, 96, 48, 24, 9, 7] :=
  @splitRule 26 67108863 8 15 7 6 4 [384, 192, 96, 48, 24, 9, 7] 768 (by decide +kernel) c1156 (expand (k' := 7) (z' := 6) (w' := 4) c1198 (by decide) (by decide) (by decide))

end HHW.Budget.Joint.TightProof
