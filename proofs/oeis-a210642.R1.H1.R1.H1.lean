import OMAReductions.R_oeis_a210642_R1_H1_R1

/-! For each even n from 8 to 1024, record a modulus and the residue of n!.
Check the residues of 1!, ..., n! by successive modular multiplications. -/

private def checkRun (m target : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, value => value == target
  | left + 1, j, value =>
    decide (value ≠ target) && checkRun m target left (j + 1) (value * (j + 1) % m)

private theorem checkRun_sound {m target : ℕ} (len j : ℕ)
    (h : checkRun m target len j (j.factorial % m) = true) :
    (j + len).factorial % m = target ∧
    ∀ k, j ≤ k → k < j + len → k.factorial % m ≠ target := by
  induction len generalizing j with
  | zero => exact ⟨by simpa [checkRun] using h, by intro k h₁ h₂; omega⟩
  | succ len ih =>
    obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp h
    have nextStep := ih (j + 1) (by
      simpa [Nat.factorial_succ, Nat.mul_comm, Nat.mod_mul_mod] using hrest)
    constructor
    · simpa only [Nat.add_right_comm j 1, Nat.add_assoc, Nat.add_comm 1] using nextStep.1
    · intro k hj hend
      rcases hj.eq_or_lt with rfl | hj
      · exact of_decide_eq_true hfirst
      · exact nextStep.2 k (by omega) (by omega)

private def table : Array (ℕ × ℕ) := #[
  (13, 7), (17, 14), (13, 12), (19, 15), (17, 16), (29, 28), (23, 11),
  (31, 17), (41, 36), (29, 14), (37, 26), (31, 30), (37, 20), (41, 16),
  (37, 36), (59, 34), (41, 40), (59, 48), (67, 57), (53, 41), (53, 11),
  (59, 41), (53, 52), (79, 56), (59, 29), (73, 8), (67, 4), (89, 37),
  (71, 7), (97, 59), (71, 35), (79, 50), (73, 72), (89, 5), (101, 28),
  (97, 82), (83, 41), (89, 11), (101, 97), (89, 44), (89, 88), (97, 26),
  (103, 44), (107, 92), (97, 96), (103, 30), (101, 100), (127, 54), (109, 59),
  (107, 106), (131, 13), (113, 56), (113, 112), (137, 7), (131, 102), (137, 30),
  (139, 5), (127, 37), (137, 114), (137, 115), (163, 55), (139, 125), (157, 68),
  (149, 130), (139, 69), (167, 79), (157, 75), (163, 114), (163, 125), (167, 40),
  (163, 3), (151, 150), (167, 47), (179, 163), (157, 156), (163, 129), (167, 61),
  (173, 155), (173, 110), (167, 166), (173, 36), (179, 175), (173, 172), (181, 136),
  (193, 155), (193, 144), (181, 180), (193, 124), (199, 150), (191, 183), (227, 33),
  (223, 205), (197, 41), (211, 83), (197, 196), (223, 174), (223, 158), (211, 111),
  (263, 229), (263, 160), (223, 133), (211, 210), (227, 41), (223, 83), (223, 188),
  (233, 112), (223, 111), (223, 222), (229, 124), (251, 88), (229, 228), (233, 116),
  (241, 33), (251, 231), (251, 220), (251, 131), (241, 240), (251, 80), (257, 123),
  (257, 45), (257, 195), (263, 64), (257, 182), (257, 128), (263, 61), (263, 252),
  (269, 9), (269, 235), (271, 102), (269, 134), (281, 35), (277, 5), (277, 150),
  (293, 163), (281, 199), (283, 224), (281, 280), (283, 282), (307, 87), (337, 104),
  (313, 203), (311, 168), (307, 176), (307, 104), (307, 220), (313, 78), (313, 111),
  (337, 333), (331, 26), (317, 204), (359, 315), (347, 149), (313, 312), (349, 311),
  (347, 106), (331, 74), (349, 52), (331, 315), (331, 97), (337, 316), (337, 132),
  (331, 330), (367, 33), (337, 168), (337, 336), (359, 271), (347, 40), (359, 296),
  (379, 35), (367, 174), (349, 348), (353, 176), (353, 352), (367, 70), (383, 318),
  (367, 345), (373, 42), (379, 267), (373, 259), (397, 333), (373, 202), (373, 186),
  (373, 372), (379, 300), (409, 219), (409, 69), (389, 123), (389, 275), (389, 81),
  (389, 194), (401, 17), (401, 239), (397, 215), (397, 198), (419, 188), (401, 200),
  (419, 231), (419, 294), (421, 318), (457, 325), (409, 408), (419, 48), (421, 364),
  (449, 114), (443, 158), (431, 275), (421, 420), (433, 428), (431, 258), (431, 413),
  (433, 18), (443, 418), (433, 432), (439, 128), (457, 55), (439, 438), (463, 273),
  (449, 280), (461, 293), (457, 27), (457, 145), (457, 351), (457, 19), (499, 490),
  (457, 456), (467, 133), (479, 357), (479, 30), (499, 265), (491, 204), (479, 152),
  (491, 9), (479, 159), (479, 459), (491, 133), (499, 214), (487, 232), (487, 142),
  (499, 18), (487, 486), (499, 298), (509, 27), (499, 429), (521, 484), (523, 256),
  (509, 249), (521, 462), (521, 504), (523, 454), (563, 422), (509, 508), (521, 387),
  (547, 26), (547, 181), (557, 508), (521, 260), (541, 273), (571, 297), (557, 305),
  (547, 81), (541, 165), (541, 140), (547, 230), (577, 37), (563, 30), (541, 270),
  (541, 540), (557, 533), (577, 31), (547, 546), (569, 348), (577, 126), (569, 436),
  (563, 159), (577, 340), (563, 258), (569, 533), (571, 540), (571, 548), (601, 423),
  (593, 72), (577, 347), (593, 76), (617, 449), (593, 394), (587, 417), (587, 459),
  (607, 108), (587, 293), (587, 586), (593, 420), (613, 423), (599, 99), (601, 101),
  (601, 25), (607, 567), (607, 188), (607, 177), (613, 422), (643, 177), (613, 332),
  (643, 489), (641, 499), (617, 308), (617, 616), (631, 18), (659, 567), (647, 142),
  (641, 392), (643, 41), (647, 280), (643, 125), (641, 407), (659, 244), (641, 454),
  (653, 101), (643, 321), (643, 642), (647, 323), (653, 614), (719, 416), (659, 354),
  (653, 652), (673, 57), (659, 329), (659, 658), (673, 275), (673, 631), (683, 583),
  (673, 315), (673, 28), (673, 336), (683, 65), (677, 338), (677, 676), (701, 307),
  (719, 477), (727, 148), (701, 377), (691, 547), (709, 446), (751, 468), (739, 393),
  (709, 633), (709, 348), (719, 25), (701, 700), (719, 83), (709, 384), (719, 242),
  (719, 308), (733, 728), (719, 718), (727, 709), (733, 317), (739, 78), (739, 80),
  (727, 212), (733, 293), (733, 282), (733, 397), (761, 137), (743, 62), (743, 379),
  (743, 420), (751, 498), (757, 214), (761, 609), (769, 528), (787, 95), (751, 375),
  (751, 750), (787, 103), (761, 297), (757, 756), (761, 380), (761, 760), (787, 751),
  (797, 652), (773, 598), (769, 768), (773, 386), (773, 772), (787, 116), (829, 16),
  (787, 43), (797, 210), (811, 86), (797, 127), (797, 27), (823, 125), (797, 590),
  (797, 166), (829, 726), (809, 511), (809, 305), (821, 396), (809, 100), (811, 508),
  (809, 404), (821, 603), (823, 89), (823, 226), (821, 252), (823, 8), (829, 385),
  (821, 820), (827, 379), (827, 413), (827, 826), (853, 154), (877, 816), (839, 698),
  (853, 74), (853, 466), (883, 301), (853, 594), (857, 416), (853, 704), (859, 368),
  (863, 709), (857, 563), (859, 309), (857, 428), (887, 540), (859, 858), (883, 136),
  (877, 560), (881, 255), (877, 260), (877, 598), (877, 162), (881, 680), (877, 438),
  (877, 876), (919, 287), (883, 441), (887, 850), (911, 448), (937, 109), (907, 515),
  (929, 482), (907, 607), (919, 702), (919, 605), (907, 306), (919, 375), (971, 172),
  (911, 849), (911, 873), (967, 569), (911, 910), (941, 17), (937, 907), (929, 320),
  (929, 435), (929, 132), (941, 570), (947, 277), (953, 232), (929, 928), (967, 274),
  (937, 39), (953, 132), (937, 936), (953, 164), (941, 940), (947, 434), (967, 845),
  (983, 649), (967, 730), (953, 476), (991, 259), (967, 495), (971, 639), (977, 83),
  (971, 797), (967, 282), (967, 483), (977, 22), (971, 485), (971, 970), (977, 692),
  (1009, 426), (977, 976), (983, 942), (991, 86), (1031, 150), (1009, 71), (997, 381),
  (1093, 17), (997, 18), (997, 540), (997, 498), (997, 996), (1009, 928), (1019, 464),
  (1021, 288), (1031, 100), (1009, 504), (1009, 1008), (1039, 738), (1013, 1012), (1019, 467),
  (1049, 666), (1031, 133), (1031, 29), (1061, 301), (1033, 313)]

private def valid (i : ℕ) : Bool :=
  let n := 8 + 2*i
  let (m,r) := table[i]!
  decide (1 < m ∧ m < 2*n) && checkRun m r (n - 1) 1 (1 % m)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block0 : ∀ i : Fin 32, valid (0 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block1 : ∀ i : Fin 32, valid (32 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block2 : ∀ i : Fin 32, valid (64 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block3 : ∀ i : Fin 32, valid (96 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block4 : ∀ i : Fin 32, valid (128 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block5 : ∀ i : Fin 32, valid (160 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block6 : ∀ i : Fin 32, valid (192 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block7 : ∀ i : Fin 32, valid (224 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block8 : ∀ i : Fin 32, valid (256 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block9 : ∀ i : Fin 32, valid (288 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block10 : ∀ i : Fin 32, valid (320 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block11 : ∀ i : Fin 32, valid (352 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block12 : ∀ i : Fin 32, valid (384 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block13 : ∀ i : Fin 32, valid (416 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block14 : ∀ i : Fin 32, valid (448 + i.val) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block15 : ∀ i : Fin 29, valid (480 + i.val) = true := by decide

private theorem checked (i : ℕ) (hi : i < 509) : valid i = true := by
  by_cases h : i < 32
  · have := block0 ⟨i - 0, by omega⟩
    simpa only [show 0 + (i - 0) = i by omega] using this
  by_cases h : i < 64
  · have := block1 ⟨i - 32, by omega⟩
    simpa only [show 32 + (i - 32) = i by omega] using this
  by_cases h : i < 96
  · have := block2 ⟨i - 64, by omega⟩
    simpa only [show 64 + (i - 64) = i by omega] using this
  by_cases h : i < 128
  · have := block3 ⟨i - 96, by omega⟩
    simpa only [show 96 + (i - 96) = i by omega] using this
  by_cases h : i < 160
  · have := block4 ⟨i - 128, by omega⟩
    simpa only [show 128 + (i - 128) = i by omega] using this
  by_cases h : i < 192
  · have := block5 ⟨i - 160, by omega⟩
    simpa only [show 160 + (i - 160) = i by omega] using this
  by_cases h : i < 224
  · have := block6 ⟨i - 192, by omega⟩
    simpa only [show 192 + (i - 192) = i by omega] using this
  by_cases h : i < 256
  · have := block7 ⟨i - 224, by omega⟩
    simpa only [show 224 + (i - 224) = i by omega] using this
  by_cases h : i < 288
  · have := block8 ⟨i - 256, by omega⟩
    simpa only [show 256 + (i - 256) = i by omega] using this
  by_cases h : i < 320
  · have := block9 ⟨i - 288, by omega⟩
    simpa only [show 288 + (i - 288) = i by omega] using this
  by_cases h : i < 352
  · have := block10 ⟨i - 320, by omega⟩
    simpa only [show 320 + (i - 320) = i by omega] using this
  by_cases h : i < 384
  · have := block11 ⟨i - 352, by omega⟩
    simpa only [show 352 + (i - 352) = i by omega] using this
  by_cases h : i < 416
  · have := block12 ⟨i - 384, by omega⟩
    simpa only [show 384 + (i - 384) = i by omega] using this
  by_cases h : i < 448
  · have := block13 ⟨i - 416, by omega⟩
    simpa only [show 416 + (i - 416) = i by omega] using this
  by_cases h : i < 480
  · have := block14 ⟨i - 448, by omega⟩
    simpa only [show 448 + (i - 448) = i by omega] using this
  have := block15 ⟨i - 480, by omega⟩
  simpa only [show 480 + (i - 480) = i by omega] using this

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a210642_R1_H1_R1.H1 := by
  intro n hlo hhi heven
  obtain ⟨d, rfl⟩ := heven
  let i := d - 4
  have hn : 8 + 2 * i = d + d := by dsimp [i]; omega
  let w := table[i]!
  have cert : decide (1 < w.1 ∧ w.1 < 2 * (d+d)) &&
      checkRun w.1 w.2 (d+d-1) 1 (1 % w.1) = true := by
    simpa [valid, w, hn] using checked i (by dsimp [i]; omega)
  obtain ⟨bounds, test⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨hm, hlt⟩ := of_decide_eq_true bounds
  have result := checkRun_sound (m := w.1) (target := w.2) (d+d-1) 1 (by simpa using test)
  rw [show 1 + (d + d - 1) = d + d by omega] at result
  refine ⟨w.1, hm, hlt, ?_⟩
  intro k hk hk' heq
  change k.factorial % w.1 = (d + d).factorial % w.1 at heq
  exact result.2 k hk hk' (heq.trans result.1)
