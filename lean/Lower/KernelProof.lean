import Lower.Data
import Lower.KernelBlocks

namespace HHW.Lower.Kernel

/- Each block verifies additional rows of the same certificate directly
   in the Lean kernel. The block sizes merely limit peak memory. -/
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private structure CheckedPrefix (n : Nat) : Prop where
  valid : Proven (history certificate n)

private theorem extend {i k : Nat} (prev : CheckedPrefix i)
    (proof : block certificate i k = true) : CheckedPrefix (i+k) :=
  ⟨block_sound prev.valid proof⟩

private theorem done0 : CheckedPrefix 0 := ⟨start_sound certificate⟩

private theorem step0 : block certificate 0 24 = true := by decide +kernel
private theorem done24 : CheckedPrefix 24 :=
  extend done0 step0

private theorem step24 : block certificate 24 16 = true := by decide +kernel
private theorem done40 : CheckedPrefix 40 :=
  extend done24 step24

private theorem step40 : block certificate 40 22 = true := by decide +kernel
private theorem done62 : CheckedPrefix 62 :=
  extend done40 step40

private theorem step62 : block certificate 62 12 = true := by decide +kernel
private theorem done74 : CheckedPrefix 74 :=
  extend done62 step62

private theorem step74 : block certificate 74 10 = true := by decide +kernel
private theorem done84 : CheckedPrefix 84 :=
  extend done74 step74

private theorem step84 : block certificate 84 6 = true := by decide +kernel
private theorem done90 : CheckedPrefix 90 :=
  extend done84 step84

private theorem step90 : block certificate 90 12 = true := by decide +kernel
private theorem done102 : CheckedPrefix 102 :=
  extend done90 step90

private theorem step102 : block certificate 102 11 = true := by decide +kernel
private theorem done113 : CheckedPrefix 113 :=
  extend done102 step102

private theorem step113 : block certificate 113 8 = true := by decide +kernel
private theorem done121 : CheckedPrefix 121 :=
  extend done113 step113

private theorem step121 : block certificate 121 3 = true := by decide +kernel
private theorem done124 : CheckedPrefix 124 :=
  extend done121 step121

private theorem step124 : block certificate 124 3 = true := by decide +kernel
private theorem done127 : CheckedPrefix 127 :=
  extend done124 step124

private theorem step127 : block certificate 127 2 = true := by decide +kernel
private theorem done129 : CheckedPrefix 129 :=
  extend done127 step127

private theorem step129 : block certificate 129 2 = true := by decide +kernel
private theorem done131 : CheckedPrefix 131 :=
  extend done129 step129

private theorem step131 : block certificate 131 20 = true := by decide +kernel
private theorem done151 : CheckedPrefix 151 :=
  extend done131 step131

private theorem step151 : block certificate 151 8 = true := by decide +kernel
private theorem done159 : CheckedPrefix 159 :=
  extend done151 step151

private theorem step159 : block certificate 159 9 = true := by decide +kernel
private theorem done168 : CheckedPrefix 168 :=
  extend done159 step159

private theorem step168 : block certificate 168 6 = true := by decide +kernel
private theorem done174 : CheckedPrefix 174 :=
  extend done168 step168

private theorem step174 : block certificate 174 21 = true := by decide +kernel
private theorem done195 : CheckedPrefix 195 :=
  extend done174 step174

private theorem step195 : block certificate 195 15 = true := by decide +kernel
private theorem done210 : CheckedPrefix 210 :=
  extend done195 step195

private theorem step210 : block certificate 210 14 = true := by decide +kernel
private theorem done224 : CheckedPrefix 224 :=
  extend done210 step210

private theorem step224 : block certificate 224 7 = true := by decide +kernel
private theorem done231 : CheckedPrefix 231 :=
  extend done224 step224

private theorem step231 : block certificate 231 3 = true := by decide +kernel
private theorem done234 : CheckedPrefix 234 :=
  extend done231 step231

private theorem step234 : block certificate 234 4 = true := by decide +kernel
private theorem done238 : CheckedPrefix 238 :=
  extend done234 step234

private theorem step238 : block certificate 238 7 = true := by decide +kernel
private theorem done245 : CheckedPrefix 245 :=
  extend done238 step238

private theorem step245 : block certificate 245 21 = true := by decide +kernel
private theorem done266 : CheckedPrefix 266 :=
  extend done245 step245

private theorem step266 : block certificate 266 10 = true := by decide +kernel
private theorem done276 : CheckedPrefix 276 :=
  extend done266 step266

private theorem step276 : block certificate 276 7 = true := by decide +kernel
private theorem done283 : CheckedPrefix 283 :=
  extend done276 step276

private theorem step283 : block certificate 283 8 = true := by decide +kernel
private theorem done291 : CheckedPrefix 291 :=
  extend done283 step283

private theorem step291 : block certificate 291 5 = true := by decide +kernel
private theorem done296 : CheckedPrefix 296 :=
  extend done291 step291

private theorem step296 : block certificate 296 6 = true := by decide +kernel
private theorem done302 : CheckedPrefix 302 :=
  extend done296 step296

private theorem step302 : block certificate 302 3 = true := by decide +kernel
private theorem done305 : CheckedPrefix 305 :=
  extend done302 step302

private theorem step305 : block certificate 305 4 = true := by decide +kernel
private theorem done309 : CheckedPrefix 309 :=
  extend done305 step305

private theorem step309 : block certificate 309 4 = true := by decide +kernel
private theorem done313 : CheckedPrefix 313 :=
  extend done309 step309

private theorem step313 : block certificate 313 3 = true := by decide +kernel
private theorem done316 : CheckedPrefix 316 :=
  extend done313 step313

private theorem step316 : block certificate 316 14 = true := by decide +kernel
private theorem done330 : CheckedPrefix 330 :=
  extend done316 step316

private theorem step330 : block certificate 330 4 = true := by decide +kernel
private theorem done334 : CheckedPrefix 334 :=
  extend done330 step330

private theorem step334 : block certificate 334 4 = true := by decide +kernel
private theorem done338 : CheckedPrefix 338 :=
  extend done334 step334

private theorem step338 : block certificate 338 4 = true := by decide +kernel
private theorem done342 : CheckedPrefix 342 :=
  extend done338 step338

private theorem step342 : block certificate 342 11 = true := by decide +kernel
private theorem done353 : CheckedPrefix 353 :=
  extend done342 step342

private theorem step353 : block certificate 353 8 = true := by decide +kernel
private theorem done361 : CheckedPrefix 361 :=
  extend done353 step353

private theorem step361 : block certificate 361 8 = true := by decide +kernel
private theorem done369 : CheckedPrefix 369 :=
  extend done361 step361

private theorem step369 : block certificate 369 2 = true := by decide +kernel
private theorem done371 : CheckedPrefix 371 :=
  extend done369 step369

private theorem step371 : block certificate 371 2 = true := by decide +kernel
private theorem done373 : CheckedPrefix 373 :=
  extend done371 step371

private theorem step373 : block certificate 373 2 = true := by decide +kernel
private theorem done375 : CheckedPrefix 375 :=
  extend done373 step373

private theorem step375 : block certificate 375 13 = true := by decide +kernel
private theorem done388 : CheckedPrefix 388 :=
  extend done375 step375

private theorem step388 : block certificate 388 8 = true := by decide +kernel
private theorem done396 : CheckedPrefix 396 :=
  extend done388 step388

private theorem step396 : block certificate 396 3 = true := by decide +kernel
private theorem done399 : CheckedPrefix 399 :=
  extend done396 step396

private theorem step399 : block certificate 399 6 = true := by decide +kernel
private theorem done405 : CheckedPrefix 405 :=
  extend done399 step399

private theorem step405 : block certificate 405 4 = true := by decide +kernel
private theorem done409 : CheckedPrefix 409 :=
  extend done405 step405

private theorem step409 : block certificate 409 6 = true := by decide +kernel
private theorem done415 : CheckedPrefix 415 :=
  extend done409 step409

private theorem step415 : block certificate 415 9 = true := by decide +kernel
private theorem done424 : CheckedPrefix 424 :=
  extend done415 step415

private theorem step424 : block certificate 424 9 = true := by decide +kernel
private theorem done433 : CheckedPrefix 433 :=
  extend done424 step424

private theorem step433 : block certificate 433 24 = true := by decide +kernel
private theorem done457 : CheckedPrefix 457 :=
  extend done433 step433

private theorem step457 : block certificate 457 14 = true := by decide +kernel
private theorem done471 : CheckedPrefix 471 :=
  extend done457 step457

private theorem step471 : block certificate 471 5 = true := by decide +kernel
private theorem done476 : CheckedPrefix 476 :=
  extend done471 step471

private theorem step476 : block certificate 476 2 = true := by decide +kernel
private theorem done478 : CheckedPrefix 478 :=
  extend done476 step476

private theorem step478 : block certificate 478 5 = true := by decide +kernel
private theorem done483 : CheckedPrefix 483 :=
  extend done478 step478

private theorem step483 : block certificate 483 2 = true := by decide +kernel
private theorem done485 : CheckedPrefix 485 :=
  extend done483 step483

private theorem step485 : block certificate 485 2 = true := by decide +kernel
private theorem done487 : CheckedPrefix 487 :=
  extend done485 step485

private theorem step487 : block certificate 487 5 = true := by decide +kernel
private theorem done492 : CheckedPrefix 492 :=
  extend done487 step487

private theorem step492 : block certificate 492 3 = true := by decide +kernel
private theorem done495 : CheckedPrefix 495 :=
  extend done492 step492

private theorem step495 : block certificate 495 8 = true := by decide +kernel
private theorem done503 : CheckedPrefix 503 :=
  extend done495 step495

private theorem step503 : block certificate 503 16 = true := by decide +kernel
private theorem done519 : CheckedPrefix 519 :=
  extend done503 step503

private theorem step519 : block certificate 519 11 = true := by decide +kernel
private theorem done530 : CheckedPrefix 530 :=
  extend done519 step519

private theorem step530 : block certificate 530 7 = true := by decide +kernel
private theorem done537 : CheckedPrefix 537 :=
  extend done530 step530

private theorem step537 : block certificate 537 5 = true := by decide +kernel
private theorem done542 : CheckedPrefix 542 :=
  extend done537 step537

private theorem step542 : block certificate 542 4 = true := by decide +kernel
private theorem done546 : CheckedPrefix 546 :=
  extend done542 step542

private theorem step546 : block certificate 546 4 = true := by decide +kernel
private theorem done550 : CheckedPrefix 550 :=
  extend done546 step546

private theorem step550 : block certificate 550 4 = true := by decide +kernel
private theorem done554 : CheckedPrefix 554 :=
  extend done550 step550

private theorem step554 : block certificate 554 6 = true := by decide +kernel
private theorem done560 : CheckedPrefix 560 :=
  extend done554 step554

private theorem step560 : block certificate 560 3 = true := by decide +kernel
private theorem done563 : CheckedPrefix 563 :=
  extend done560 step560

private theorem step563 : block certificate 563 4 = true := by decide +kernel
private theorem done567 : CheckedPrefix 567 :=
  extend done563 step563

private theorem step567 : block certificate 567 3 = true := by decide +kernel
private theorem done570 : CheckedPrefix 570 :=
  extend done567 step567

private theorem step570 : block certificate 570 3 = true := by decide +kernel
private theorem done573 : CheckedPrefix 573 :=
  extend done570 step570

private theorem step573 : block certificate 573 3 = true := by decide +kernel
private theorem done576 : CheckedPrefix 576 :=
  extend done573 step573

private theorem step576 : block certificate 576 2 = true := by decide +kernel
private theorem done578 : CheckedPrefix 578 :=
  extend done576 step576

private theorem step578 : block certificate 578 2 = true := by decide +kernel
private theorem done580 : CheckedPrefix 580 :=
  extend done578 step578

private theorem step580 : block certificate 580 1 = true := by decide +kernel
private theorem done581 : CheckedPrefix 581 :=
  extend done580 step580

private theorem step581 : block certificate 581 2 = true := by decide +kernel
private theorem done583 : CheckedPrefix 583 :=
  extend done581 step581

private theorem step583 : block certificate 583 3 = true := by decide +kernel
private theorem done586 : CheckedPrefix 586 :=
  extend done583 step583

private theorem step586 : block certificate 586 2 = true := by decide +kernel
private theorem done588 : CheckedPrefix 588 :=
  extend done586 step586

private theorem step588 : block certificate 588 1 = true := by decide +kernel
private theorem done589 : CheckedPrefix 589 :=
  extend done588 step588

private theorem step589 : block certificate 589 19 = true := by decide +kernel
private theorem done608 : CheckedPrefix 608 :=
  extend done589 step589

private theorem step608 : block certificate 608 12 = true := by decide +kernel
private theorem done620 : CheckedPrefix 620 :=
  extend done608 step608

private theorem step620 : block certificate 620 9 = true := by decide +kernel
private theorem done629 : CheckedPrefix 629 :=
  extend done620 step620

private theorem step629 : block certificate 629 8 = true := by decide +kernel
private theorem done637 : CheckedPrefix 637 :=
  extend done629 step629

private theorem step637 : block certificate 637 23 = true := by decide +kernel
private theorem done660 : CheckedPrefix 660 :=
  extend done637 step637

private theorem step660 : block certificate 660 24 = true := by decide +kernel
private theorem done684 : CheckedPrefix 684 :=
  extend done660 step660

private theorem step684 : block certificate 684 12 = true := by decide +kernel
private theorem done696 : CheckedPrefix 696 :=
  extend done684 step684

theorem verified : Proven (history certificate 696) := done696.valid

end HHW.Lower.Kernel
