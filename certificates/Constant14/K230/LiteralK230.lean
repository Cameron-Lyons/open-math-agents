import StreamMachine

/-! K230 at upstream commit a8312f0ca703bc81baac16695a437a7d3788f690.
The packed words come from machine/k230.tm (encoding used in desk note #560311);
the separate Boolean instruction pairs come from coq/tm/Table230.v.
The kernel checks equality of all 460 decoded entries before using the
general trace comparison. -/

namespace K230Trace
open Turing Turing.BusyBeaver StreamMachine

deriving instance DecidableEq for Action

def words : Array ℕ := #[
  379, 3, 4, 10, 12, 10, 20, 10, 27, 16, 36, 10, 25, 41, 45, 51,
  57, 55, 60, 10, 64, 41, 104, 75, 77, 83, 364, 126, 44, 89, 92, 10,
  6, 4, 97, 129, 105, 108, 113, 119, 121, 127, 97, 241, 133, 91, 136, 10,
  140, 1, 145, 103, 149, 155, 157, 160, 165, 171, 173, 179, 181, 187, 85, 191,
  193, 131, 129, 135, 200, 10, 143, 6, 205, 147, 69, 211, 53, 215, 44, 145,
  16, 218, 97, 101, 53, 64, 225, 231, 233, 239, 97, 221, 245, 251, 253, 64,
  101, 195, 140, 257, 300, 10, 65, 207, 269, 108, 273, 279, 160, 218, 89, 223,
  44, 205, 245, 64, 281, 287, 249, 291, 221, 243, 197, 101, 112, 294, 197, 221,
  297, 259, 457, 51, 795, 218, 305, 919, 309, 923, 312, 127, 165, 319, 85, 323,
  225, 326, 329, 335, 3, 259, 301, 339, 341, 347, 349, 355, 357, 363, 329, 251,
  365, 168, 368, 231, 197, 133, 373, 168, 381, 387, 77, 263, 361, 399, 85, 411,
  181, 415, 417, 327, 421, 427, 329, 327, 417, 431, 433, 439, 265, 1, 109, 443,
  445, 451, 454, 390, 77, 459, 245, 247, 613, 467, 613, 683, 481, 487, 489, 208,
  493, 499, 289, 239, 233, 503, 85, 507, 85, 160, 249, 171, 509, 35, 417, 515,
  369, 519, 160, 388, 521, 431, 277, 527, 689, 771, 745, 695, 621, 695, 609, 407,
  181, 40, 125, 255, 548, 4, 157, 295, 249, 555, 249, 559, 561, 64, 57, 555,
  85, 567, 569, 575, 577, 82, 581, 587, 589, 654, 305, 751, 729, 735, 765, 403,
  49, 471, 121, 283, 157, 522, 641, 64, 197, 193, 645, 64, 69, 651, 653, 659,
  97, 193, 661, 315, 393, 363, 393, 667, 545, 619, 49, 667, 361, 363, 361, 675,
  621, 687, 345, 690, 633, 687, 341, 703, 685, 707, 361, 347, 709, 707, 665, 475,
  397, 399, 197, 129, 29, 108, 585, 115, 309, 395, 665, 79, 77, 719, 689, 723,
  709, 727, 397, 595, 677, 631, 733, 599, 737, 743, 613, 731, 605, 479, 304, 247,
  753, 703, 665, 755, 757, 759, 777, 515, 737, 615, 397, 707, 305, 247, 601, 395,
  701, 363, 361, 739, 589, 347, 745, 735, 524, 762, 597, 626, 49, 759, 665, 731,
  689, 779, 781, 787, 69, 550, 785, 791, 309, 491, 437, 523, 794, 454, 721, 667,
  629, 671, 597, 603, 805, 607, 529, 811, 461, 815, 397, 539, 745, 799, 821, 827,
  729, 799, 533, 835, 697, 839, 829, 843, 665, 759, 761, 591, 361, 855, 589, 635,
  629, 715, 865, 671, 861, 871, 857, 875, 801, 803, 629, 883, 877, 887, 849, 891,
  621, 639, 541, 775, 897, 903, 893, 907, 845, 911, 817, 915]

def rows : Array (Action 230 × Action 230) := #[
  (⟨true, .right, 94⟩, ⟨true, .right, 0⟩),
  (⟨false, .left, 1⟩, ⟨true, .left, 2⟩),
  (⟨false, .left, 3⟩, ⟨true, .left, 2⟩),
  (⟨false, .left, 5⟩, ⟨true, .left, 2⟩),
  (⟨true, .right, 6⟩, ⟨false, .left, 4⟩),
  (⟨false, .left, 9⟩, ⟨true, .left, 2⟩),
  (⟨false, .right, 6⟩, ⟨false, .right, 10⟩),
  (⟨false, .right, 11⟩, ⟨true, .right, 12⟩),
  (⟨false, .right, 14⟩, ⟨true, .right, 13⟩),
  (⟨false, .left, 15⟩, ⟨true, .left, 2⟩),
  (⟨false, .left, 16⟩, ⟨false, .right, 10⟩),
  (⟨false, .left, 26⟩, ⟨true, .right, 18⟩),
  (⟨false, .right, 19⟩, ⟨true, .right, 20⟩),
  (⟨false, .left, 91⟩, ⟨true, .left, 31⟩),
  (⟨false, .left, 11⟩, ⟨false, .right, 22⟩),
  (⟨false, .left, 23⟩, ⟨true, .left, 2⟩),
  (⟨true, .left, 1⟩, ⟨false, .left, 1⟩),
  (⟨false, .right, 24⟩, ⟨false, .right, 32⟩),
  (⟨false, .right, 26⟩, ⟨false, .left, 27⟩),
  (⟨false, .right, 28⟩, ⟨true, .right, 29⟩),
  (⟨false, .right, 30⟩, ⟨true, .right, 31⟩),
  (⟨false, .right, 24⟩, ⟨false, .right, 60⟩),
  (⟨false, .right, 33⟩, ⟨true, .right, 22⟩),
  (⟨false, .left, 34⟩, ⟨true, .left, 2⟩),
  (⟨false, .left, 35⟩, ⟨false, .right, 0⟩),
  (⟨false, .right, 36⟩, ⟨true, .right, 25⟩),
  (⟨false, .right, 37⟩, ⟨true, .right, 38⟩),
  (⟨false, .right, 39⟩, ⟨false, .left, 40⟩),
  (⟨false, .right, 41⟩, ⟨true, .right, 42⟩),
  (⟨false, .right, 43⟩, ⟨true, .right, 44⟩),
  (⟨false, .right, 45⟩, ⟨true, .right, 46⟩),
  (⟨false, .right, 21⟩, ⟨true, .right, 47⟩),
  (⟨false, .right, 48⟩, ⟨true, .right, 32⟩),
  (⟨false, .right, 32⟩, ⟨true, .right, 33⟩),
  (⟨false, .left, 50⟩, ⟨true, .left, 2⟩),
  (⟨true, .right, 35⟩, ⟨true, .left, 1⟩),
  (⟨false, .right, 51⟩, ⟨true, .right, 36⟩),
  (⟨false, .right, 17⟩, ⟨true, .right, 52⟩),
  (⟨false, .right, 13⟩, ⟨true, .right, 53⟩),
  (⟨false, .left, 11⟩, ⟨false, .right, 36⟩),
  (⟨false, .left, 4⟩, ⟨true, .left, 54⟩),
  (⟨false, .right, 24⟩, ⟨false, .right, 25⟩),
  (⟨false, .right, 13⟩, ⟨false, .left, 16⟩),
  (⟨false, .right, 56⟩, ⟨true, .right, 57⟩),
  (⟨false, .right, 58⟩, ⟨true, .right, 59⟩),
  (⟨false, .right, 24⟩, ⟨false, .right, 55⟩),
  (⟨false, .right, 61⟩, ⟨true, .right, 62⟩),
  (⟨false, .right, 63⟩, ⟨false, .left, 16⟩),
  (⟨false, .right, 25⟩, ⟨true, .right, 48⟩),
  (⟨false, .left, 35⟩, ⟨false, .right, 64⟩),
  (⟨false, .left, 75⟩, ⟨true, .left, 2⟩),
  (⟨false, .right, 16⟩, ⟨true, .right, 51⟩),
  (⟨false, .right, 67⟩, ⟨false, .left, 27⟩),
  (⟨false, .right, 68⟩, ⟨true, .right, 69⟩),
  (⟨false, .left, 40⟩, ⟨true, .left, 54⟩),
  (⟨false, .right, 22⟩, ⟨true, .right, 55⟩),
  (⟨false, .left, 11⟩, ⟨false, .right, 51⟩),
  (⟨false, .right, 61⟩, ⟨false, .left, 16⟩),
  (⟨false, .right, 70⟩, ⟨true, .right, 71⟩),
  (⟨false, .right, 62⟩, ⟨true, .right, 72⟩),
  (⟨false, .right, 55⟩, ⟨true, .right, 60⟩),
  (⟨false, .right, 49⟩, ⟨false, .right, 25⟩),
  (⟨false, .left, 28⟩, ⟨true, .left, 73⟩),
  (⟨false, .right, 49⟩, ⟨false, .right, 55⟩),
  (⟨false, .right, 74⟩, ⟨true, .right, 64⟩),
  (⟨false, .right, 114⟩, ⟨true, .right, 12⟩),
  (⟨true, .right, 198⟩, ⟨true, .left, 54⟩),
  (⟨false, .right, 76⟩, ⟨true, .right, 229⟩),
  (⟨false, .right, 77⟩, ⟨true, .right, 230⟩),
  (⟨false, .left, 78⟩, ⟨true, .right, 31⟩),
  (⟨false, .right, 41⟩, ⟨true, .right, 79⟩),
  (⟨false, .right, 21⟩, ⟨true, .right, 80⟩),
  (⟨false, .right, 56⟩, ⟨true, .left, 81⟩),
  (⟨false, .right, 82⟩, ⟨true, .right, 83⟩),
  (⟨true, .right, 0⟩, ⟨true, .right, 64⟩),
  (⟨false, .right, 75⟩, ⟨true, .right, 84⟩),
  (⟨false, .right, 85⟩, ⟨true, .right, 86⟩),
  (⟨false, .right, 87⟩, ⟨true, .right, 88⟩),
  (⟨false, .right, 89⟩, ⟨true, .right, 90⟩),
  (⟨false, .right, 82⟩, ⟨true, .right, 62⟩),
  (⟨false, .right, 91⟩, ⟨false, .left, 42⟩),
  (⟨false, .left, 92⟩, ⟨true, .right, 57⟩),
  (⟨false, .right, 49⟩, ⟨false, .right, 33⟩),
  (⟨false, .right, 93⟩, ⟨false, .left, 42⟩),
  (⟨false, .right, 95⟩, ⟨true, .right, 96⟩),
  (⟨false, .right, 19⟩, ⟨true, .right, 65⟩),
  (⟨false, .right, 90⟩, ⟨true, .right, 99⟩),
  (⟨false, .right, 21⟩, ⟨true, .right, 102⟩),
  (⟨false, .right, 45⟩, ⟨true, .right, 103⟩),
  (⟨false, .right, 104⟩, ⟨true, .right, 81⟩),
  (⟨false, .right, 105⟩, ⟨true, .right, 106⟩),
  (⟨false, .right, 82⟩, ⟨true, .right, 81⟩),
  (⟨false, .right, 104⟩, ⟨true, .right, 107⟩),
  (⟨false, .right, 108⟩, ⟨true, .right, 109⟩),
  (⟨false, .right, 66⟩, ⟨false, .right, 0⟩),
  (⟨false, .right, 27⟩, ⟨true, .right, 110⟩),
  (⟨false, .right, 111⟩, ⟨true, .right, 112⟩),
  (⟨true, .left, 113⟩, ⟨true, .left, 97⟩),
  (⟨false, .right, 19⟩, ⟨true, .right, 114⟩),
  (⟨false, .right, 61⟩, ⟨true, .right, 61⟩),
  (⟨false, .right, 153⟩, ⟨true, .right, 116⟩),
  (⟨false, .right, 153⟩, ⟨true, .right, 170⟩),
  (⟨false, .right, 120⟩, ⟨true, .right, 121⟩),
  (⟨false, .right, 122⟩, ⟨false, .left, 52⟩),
  (⟨false, .right, 123⟩, ⟨true, .right, 124⟩),
  (⟨false, .right, 72⟩, ⟨true, .right, 59⟩),
  (⟨false, .right, 58⟩, ⟨true, .right, 125⟩),
  (⟨false, .right, 21⟩, ⟨true, .right, 126⟩),
  (⟨false, .right, 21⟩, ⟨false, .left, 40⟩),
  (⟨false, .right, 62⟩, ⟨true, .right, 42⟩),
  (⟨false, .right, 127⟩, ⟨true, .right, 8⟩),
  (⟨false, .right, 104⟩, ⟨true, .right, 128⟩),
  (⟨false, .right, 92⟩, ⟨true, .right, 129⟩),
  (⟨false, .left, 40⟩, ⟨false, .left, 97⟩),
  (⟨false, .right, 130⟩, ⟨true, .right, 107⟩),
  (⟨false, .right, 69⟩, ⟨true, .right, 131⟩),
  (⟨false, .right, 172⟩, ⟨true, .right, 192⟩),
  (⟨false, .right, 186⟩, ⟨true, .right, 173⟩),
  (⟨false, .right, 155⟩, ⟨true, .right, 173⟩),
  (⟨false, .right, 152⟩, ⟨true, .right, 101⟩),
  (⟨false, .right, 45⟩, ⟨false, .left, 10⟩),
  (⟨false, .right, 31⟩, ⟨true, .right, 63⟩),
  (⟨false, .left, 137⟩, ⟨false, .left, 1⟩),
  (⟨false, .right, 39⟩, ⟨true, .right, 73⟩),
  (⟨false, .right, 62⟩, ⟨true, .right, 138⟩),
  (⟨false, .right, 62⟩, ⟨true, .right, 139⟩),
  (⟨false, .right, 140⟩, ⟨false, .left, 16⟩),
  (⟨false, .right, 14⟩, ⟨true, .right, 138⟩),
  (⟨false, .right, 21⟩, ⟨true, .right, 141⟩),
  (⟨false, .right, 142⟩, ⟨true, .right, 143⟩),
  (⟨false, .right, 144⟩, ⟨true, .left, 20⟩),
  (⟨false, .right, 145⟩, ⟨true, .right, 146⟩),
  (⟨false, .right, 147⟩, ⟨true, .left, 163⟩),
  (⟨false, .right, 76⟩, ⟨true, .right, 187⟩),
  (⟨false, .right, 182⟩, ⟨true, .right, 183⟩),
  (⟨false, .right, 191⟩, ⟨true, .right, 100⟩),
  (⟨false, .right, 12⟩, ⟨true, .right, 117⟩),
  (⟨false, .right, 30⟩, ⟨true, .right, 70⟩),
  (⟨false, .right, 39⟩, ⟨true, .left, 130⟩),
  (⟨false, .right, 160⟩, ⟨false, .left, 16⟩),
  (⟨false, .right, 49⟩, ⟨false, .right, 48⟩),
  (⟨false, .right, 161⟩, ⟨false, .left, 16⟩),
  (⟨false, .right, 17⟩, ⟨true, .right, 162⟩),
  (⟨false, .right, 163⟩, ⟨true, .right, 164⟩),
  (⟨false, .right, 24⟩, ⟨false, .right, 48⟩),
  (⟨false, .right, 165⟩, ⟨true, .right, 78⟩),
  (⟨false, .right, 98⟩, ⟨true, .right, 90⟩),
  (⟨false, .right, 98⟩, ⟨true, .right, 166⟩),
  (⟨false, .right, 136⟩, ⟨true, .right, 154⟩),
  (⟨false, .right, 12⟩, ⟨true, .right, 166⟩),
  (⟨false, .right, 90⟩, ⟨true, .right, 90⟩),
  (⟨false, .right, 90⟩, ⟨true, .right, 168⟩),
  (⟨false, .right, 155⟩, ⟨true, .right, 171⟩),
  (⟨false, .right, 86⟩, ⟨true, .left, 172⟩),
  (⟨false, .right, 158⟩, ⟨true, .right, 171⟩),
  (⟨false, .right, 85⟩, ⟨true, .right, 175⟩),
  (⟨false, .right, 171⟩, ⟨true, .right, 176⟩),
  (⟨false, .right, 90⟩, ⟨true, .right, 86⟩),
  (⟨false, .right, 177⟩, ⟨true, .right, 176⟩),
  (⟨false, .right, 166⟩, ⟨true, .right, 118⟩),
  (⟨false, .right, 99⟩, ⟨true, .right, 99⟩),
  (⟨false, .right, 49⟩, ⟨false, .right, 32⟩),
  (⟨false, .right, 7⟩, ⟨false, .left, 27⟩),
  (⟨false, .right, 146⟩, ⟨true, .right, 28⟩),
  (⟨false, .right, 77⟩, ⟨true, .right, 98⟩),
  (⟨false, .right, 166⟩, ⟨true, .right, 19⟩),
  (⟨false, .right, 19⟩, ⟨true, .right, 179⟩),
  (⟨false, .right, 172⟩, ⟨true, .right, 180⟩),
  (⟨false, .right, 177⟩, ⟨true, .right, 181⟩),
  (⟨false, .right, 99⟩, ⟨true, .right, 148⟩),
  (⟨false, .right, 169⟩, ⟨true, .right, 157⟩),
  (⟨false, .right, 183⟩, ⟨true, .right, 149⟩),
  (⟨false, .right, 184⟩, ⟨true, .right, 185⟩),
  (⟨false, .right, 153⟩, ⟨true, .right, 182⟩),
  (⟨false, .right, 151⟩, ⟨true, .right, 119⟩),
  (⟨false, .left, 76⟩, ⟨true, .right, 61⟩),
  (⟨false, .right, 188⟩, ⟨true, .right, 175⟩),
  (⟨false, .right, 166⟩, ⟨true, .right, 188⟩),
  (⟨false, .right, 189⟩, ⟨true, .right, 189⟩),
  (⟨false, .right, 194⟩, ⟨true, .right, 128⟩),
  (⟨false, .right, 184⟩, ⟨true, .right, 153⟩),
  (⟨false, .right, 99⟩, ⟨true, .right, 176⟩),
  (⟨false, .right, 76⟩, ⟨true, .right, 61⟩),
  (⟨false, .right, 150⟩, ⟨true, .right, 98⟩),
  (⟨false, .right, 175⟩, ⟨true, .right, 90⟩),
  (⟨false, .right, 90⟩, ⟨true, .right, 184⟩),
  (⟨false, .right, 147⟩, ⟨true, .right, 86⟩),
  (⟨false, .right, 186⟩, ⟨true, .right, 183⟩),
  (⟨false, .left, 131⟩, ⟨true, .left, 190⟩),
  (⟨false, .right, 149⟩, ⟨true, .left, 156⟩),
  (⟨false, .right, 12⟩, ⟨true, .right, 189⟩),
  (⟨false, .right, 166⟩, ⟨true, .right, 182⟩),
  (⟨false, .right, 172⟩, ⟨true, .right, 194⟩),
  (⟨false, .right, 195⟩, ⟨true, .right, 196⟩),
  (⟨false, .right, 17⟩, ⟨true, .left, 137⟩),
  (⟨false, .right, 196⟩, ⟨true, .right, 197⟩),
  (⟨false, .right, 77⟩, ⟨true, .right, 122⟩),
  (⟨false, .right, 109⟩, ⟨true, .right, 130⟩),
  (⟨true, .left, 198⟩, ⟨true, .left, 113⟩),
  (⟨false, .right, 180⟩, ⟨true, .right, 166⟩),
  (⟨false, .right, 157⟩, ⟨true, .right, 167⟩),
  (⟨false, .right, 149⟩, ⟨true, .right, 150⟩),
  (⟨false, .right, 201⟩, ⟨true, .right, 151⟩),
  (⟨false, .right, 132⟩, ⟨true, .right, 202⟩),
  (⟨false, .right, 115⟩, ⟨true, .right, 203⟩),
  (⟨false, .right, 99⟩, ⟨true, .right, 134⟩),
  (⟨false, .right, 186⟩, ⟨true, .right, 199⟩),
  (⟨false, .right, 205⟩, ⟨true, .right, 206⟩),
  (⟨false, .right, 182⟩, ⟨true, .right, 199⟩),
  (⟨false, .right, 133⟩, ⟨true, .right, 208⟩),
  (⟨false, .right, 174⟩, ⟨true, .right, 209⟩),
  (⟨false, .right, 207⟩, ⟨true, .right, 210⟩),
  (⟨false, .right, 166⟩, ⟨true, .right, 189⟩),
  (⟨false, .right, 190⟩, ⟨true, .right, 147⟩),
  (⟨false, .right, 90⟩, ⟨true, .right, 213⟩),
  (⟨false, .right, 147⟩, ⟨true, .right, 158⟩),
  (⟨false, .right, 157⟩, ⟨true, .right, 178⟩),
  (⟨false, .right, 216⟩, ⟨true, .right, 167⟩),
  (⟨false, .right, 215⟩, ⟨true, .right, 217⟩),
  (⟨false, .right, 214⟩, ⟨true, .right, 218⟩),
  (⟨false, .right, 200⟩, ⟨true, .right, 200⟩),
  (⟨false, .right, 157⟩, ⟨true, .right, 220⟩),
  (⟨false, .right, 219⟩, ⟨true, .right, 221⟩),
  (⟨false, .right, 212⟩, ⟨true, .right, 222⟩),
  (⟨false, .right, 155⟩, ⟨true, .right, 159⟩),
  (⟨false, .right, 135⟩, ⟨true, .right, 193⟩),
  (⟨false, .right, 224⟩, ⟨true, .right, 225⟩),
  (⟨false, .right, 223⟩, ⟨true, .right, 226⟩),
  (⟨false, .right, 211⟩, ⟨true, .right, 227⟩),
  (⟨false, .right, 204⟩, ⟨true, .right, 228⟩)]

def word (q : Fin 230) (b : Bool) : ℕ :=
  words[2*q.val + (if b then 1 else 0)]?.getD 0

def nativeTable (q : Fin 230) (b : Bool) : Action 230 :=
  let w := word q b
  ⟨decide (w / 2 % 2 = 1), if w % 2 = 0 then .left else .right, Fin.ofNat 231 (w/4)⟩

def rocqTable (q : Fin 230) (b : Bool) : Action 230 :=
  let blank : Action 230 := ⟨false,.left,0⟩
  let row := rows[q.val]?.getD (blank, blank)
  if b then row.2 else row.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem literal_check : words.size = 460 ∧ rows.size = 230 ∧
    ∀ (q : Fin 230) (b : Bool), word q b / 4 ≤ 230 ∧ nativeTable q b = rocqTable q b := by
  decide +kernel

theorem table_eq : nativeTable = rocqTable :=
  funext fun q => funext fun b => (literal_check.2.2 q b).2

/-- BusyCoq builds an exact-length run by adjoining a step at the front. -/
inductive Steps (t : Table 230) : ℕ → StreamCfg 230 → StreamCfg 230 → Prop
  | zero (c) : Steps t 0 c c
  | succ {k c u v} : next t c = some u → Steps t k u v → Steps t (k+1) c v

private theorem run_front (t : Table 230) (c : StreamCfg 230) (k : ℕ) :
    run t c (k+1) = (next t c).bind (fun u => run t u k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    change (run t c (k+1)).bind (next t) = _
    rw [ih]
    cases next t c <;> rfl

theorem steps_iff (t : Table 230) (c u : StreamCfg 230) (k : ℕ) :
    Steps t k c u ↔ run t c k = some u := by
  constructor
  · intro h
    induction h with
    | zero => rfl
    | succ hs _ ih => rw [run_front,hs]; exact ih
  · induction k generalizing c with
    | zero =>
      intro h
      have he : c = u := Option.some.inj h
      subst u
      exact .zero _
    | succ k ih =>
      rw [run_front]
      cases hs : next t c with
      | none => simp
      | some v => exact fun h => .succ hs (ih v h)

/-- Exact blank-input execution with the independently transcribed tables. -/
theorem exact_trace (k : ℕ) (u : StreamCfg 230) :
    Steps rocqTable k blank u ↔
      ((machine nativeTable).multiStep (Machine.init []) k).map encode = some u := by
  rw [steps_iff,traceCommutes,encodeBlank,table_eq]

/-- In the frozen Rocq machine, state 230 alone has no instruction row. -/
theorem halting_iff_terminal :
    (machine nativeTable).IsHalting ↔ ∃ k u, Steps rocqTable k blank u ∧ u.1 = Fin.last 230 := by
  rw [table_eq,halting_iff]
  unfold stops
  simp only [steps_iff]
  congr! 4 with k u
  simp [next,active,Fin.ext_iff]
  omega

#print axioms literal_check
#print axioms exact_trace
#print axioms halting_iff_terminal
end K230Trace
