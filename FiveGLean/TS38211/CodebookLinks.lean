/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Codebook
import FiveGLean.TS38211.Codebook3
import FiveGLean.TS38211.Codebook8
import FiveGLean.TS38211.Codebook8Sub

/-!
# TS 38.211 clause 6.3.1.5: requirement links of the encoded precoder codebooks

The converted tables of clause 6.3.1.5 yield one requirement per text fragment of a codeword
cell: the opening line `frac{1}{c}begin{bmatrix}` (the scale factor), one fragment per matrix
row line that contains `j` or a minus sign, and the closing line `end{bmatrix}`. Each declaration
below stands for at most four such fragments of one codeword: it returns the scale `s2` of the
codeword and the matrix rows named by the fragments, taken from the encoded table. The
assignment of fragments to codewords is by position in the table (checked against the
requirement list of the CI build: opening and closing fragments and rows with `j` match their
hashes exactly).
-/

namespace FiveGLean.TS38211.CodebookLinks

open Codebook

/-- The scale `s2` and the listed rows of codeword `i` of a table. -/
def part (t : List Cw) (i : Nat) (rows : List Nat) : Option (Nat × List (List Cx)) :=
  (t[i]?).map fun w => (w.s2, rows.map fun r => w.m.getD r [])

@[req "REQ-38211-6.3.1.5-035" "REQ-38211-6.3.1.5-036"]
def l1_0_0 := part FiveGLean.TS38211.Codebook.tbl1 0 []

@[req "REQ-38211-6.3.1.5-037" "REQ-38211-6.3.1.5-038"]
def l1_1_0 := part FiveGLean.TS38211.Codebook.tbl1 1 []

@[req "REQ-38211-6.3.1.5-043" "REQ-38211-6.3.1.5-044"]
def l2_0_0 := part FiveGLean.TS38211.Codebook.tbl2 0 []

@[req "REQ-38211-6.3.1.5-045" "REQ-38211-6.3.1.5-046"]
def l2_1_0 := part FiveGLean.TS38211.Codebook.tbl2 1 []

@[req "REQ-38211-6.3.1.5-047" "REQ-38211-6.3.1.5-048"]
def l2_2_0 := part FiveGLean.TS38211.Codebook.tbl2 2 []

@[req "REQ-38211-6.3.1.5-049" "REQ-38211-6.3.1.5-050"]
def l2_3_0 := part FiveGLean.TS38211.Codebook.tbl2 3 []

@[req "REQ-38211-6.3.1.5-051" "REQ-38211-6.3.1.5-052"]
def l2_4_0 := part FiveGLean.TS38211.Codebook.tbl2 4 []

@[req "REQ-38211-6.3.1.5-053" "REQ-38211-6.3.1.5-054"]
def l2_5_0 := part FiveGLean.TS38211.Codebook.tbl2 5 []

@[req "REQ-38211-6.3.1.5-055" "REQ-38211-6.3.1.5-057" "REQ-38211-6.3.1.5-056"]
def l2_6_0 := part FiveGLean.TS38211.Codebook.tbl2 6 [2]

@[req "REQ-38211-6.3.1.5-058" "REQ-38211-6.3.1.5-060" "REQ-38211-6.3.1.5-059"]
def l2_7_0 := part FiveGLean.TS38211.Codebook.tbl2 7 [2]

@[req "REQ-38211-6.3.1.5-061" "REQ-38211-6.3.1.5-062"]
def l2_8_0 := part FiveGLean.TS38211.Codebook.tbl2 8 []

@[req "REQ-38211-6.3.1.5-063" "REQ-38211-6.3.1.5-064"]
def l2_9_0 := part FiveGLean.TS38211.Codebook.tbl2 9 []

@[req "REQ-38211-6.3.1.5-065" "REQ-38211-6.3.1.5-067" "REQ-38211-6.3.1.5-066"]
def l2_10_0 := part FiveGLean.TS38211.Codebook.tbl2 10 [3]

@[req "REQ-38211-6.3.1.5-068" "REQ-38211-6.3.1.5-070" "REQ-38211-6.3.1.5-069"]
def l2_11_0 := part FiveGLean.TS38211.Codebook.tbl2 11 [3]

@[req "REQ-38211-6.3.1.5-071" "REQ-38211-6.3.1.5-072"]
def l2_12_0 := part FiveGLean.TS38211.Codebook.tbl2 12 []

@[req "REQ-38211-6.3.1.5-073" "REQ-38211-6.3.1.5-076" "REQ-38211-6.3.1.5-074" "REQ-38211-6.3.1.5-075"]
def l2_13_0 := part FiveGLean.TS38211.Codebook.tbl2 13 [2, 3]

@[req "REQ-38211-6.3.1.5-077" "REQ-38211-6.3.1.5-078"]
def l2_14_0 := part FiveGLean.TS38211.Codebook.tbl2 14 []

@[req "REQ-38211-6.3.1.5-079" "REQ-38211-6.3.1.5-082" "REQ-38211-6.3.1.5-080" "REQ-38211-6.3.1.5-081"]
def l2_15_0 := part FiveGLean.TS38211.Codebook.tbl2 15 [2, 3]

@[req "REQ-38211-6.3.1.5-083" "REQ-38211-6.3.1.5-086" "REQ-38211-6.3.1.5-084" "REQ-38211-6.3.1.5-085"]
def l2_16_0 := part FiveGLean.TS38211.Codebook.tbl2 16 [1, 3]

@[req "REQ-38211-6.3.1.5-087" "REQ-38211-6.3.1.5-090" "REQ-38211-6.3.1.5-088" "REQ-38211-6.3.1.5-089"]
def l2_17_0 := part FiveGLean.TS38211.Codebook.tbl2 17 [1, 2]

@[req "REQ-38211-6.3.1.5-091" "REQ-38211-6.3.1.5-094" "REQ-38211-6.3.1.5-092" "REQ-38211-6.3.1.5-093"]
def l2_18_0 := part FiveGLean.TS38211.Codebook.tbl2 18 [1, 3]

@[req "REQ-38211-6.3.1.5-095" "REQ-38211-6.3.1.5-098" "REQ-38211-6.3.1.5-096" "REQ-38211-6.3.1.5-097"]
def l2_19_0 := part FiveGLean.TS38211.Codebook.tbl2 19 [1, 2]

@[req "REQ-38211-6.3.1.5-099" "REQ-38211-6.3.1.5-100"]
def l2_20_0 := part FiveGLean.TS38211.Codebook.tbl2 20 []

@[req "REQ-38211-6.3.1.5-101" "REQ-38211-6.3.1.5-104" "REQ-38211-6.3.1.5-102" "REQ-38211-6.3.1.5-103"]
def l2_21_0 := part FiveGLean.TS38211.Codebook.tbl2 21 [2, 3]

@[req "REQ-38211-6.3.1.5-105" "REQ-38211-6.3.1.5-106"]
def l2_22_0 := part FiveGLean.TS38211.Codebook.tbl2 22 []

@[req "REQ-38211-6.3.1.5-107" "REQ-38211-6.3.1.5-110" "REQ-38211-6.3.1.5-108" "REQ-38211-6.3.1.5-109"]
def l2_23_0 := part FiveGLean.TS38211.Codebook.tbl2 23 [2, 3]

@[req "REQ-38211-6.3.1.5-111" "REQ-38211-6.3.1.5-114" "REQ-38211-6.3.1.5-112" "REQ-38211-6.3.1.5-113"]
def l2_24_0 := part FiveGLean.TS38211.Codebook.tbl2 24 [1, 3]

@[req "REQ-38211-6.3.1.5-115" "REQ-38211-6.3.1.5-118" "REQ-38211-6.3.1.5-116" "REQ-38211-6.3.1.5-117"]
def l2_25_0 := part FiveGLean.TS38211.Codebook.tbl2 25 [1, 2]

@[req "REQ-38211-6.3.1.5-119" "REQ-38211-6.3.1.5-122" "REQ-38211-6.3.1.5-120" "REQ-38211-6.3.1.5-121"]
def l2_26_0 := part FiveGLean.TS38211.Codebook.tbl2 26 [1, 3]

@[req "REQ-38211-6.3.1.5-123" "REQ-38211-6.3.1.5-126" "REQ-38211-6.3.1.5-124" "REQ-38211-6.3.1.5-125"]
def l2_27_0 := part FiveGLean.TS38211.Codebook.tbl2 27 [1, 2]

@[req "REQ-38211-6.3.1.5-131" "REQ-38211-6.3.1.5-132"]
def l3_0_0 := part FiveGLean.TS38211.Codebook.tbl3 0 []

@[req "REQ-38211-6.3.1.5-133" "REQ-38211-6.3.1.5-134"]
def l3_1_0 := part FiveGLean.TS38211.Codebook.tbl3 1 []

@[req "REQ-38211-6.3.1.5-135" "REQ-38211-6.3.1.5-136"]
def l3_2_0 := part FiveGLean.TS38211.Codebook.tbl3 2 []

@[req "REQ-38211-6.3.1.5-137" "REQ-38211-6.3.1.5-138"]
def l3_3_0 := part FiveGLean.TS38211.Codebook.tbl3 3 []

@[req "REQ-38211-6.3.1.5-139" "REQ-38211-6.3.1.5-140"]
def l3_4_0 := part FiveGLean.TS38211.Codebook.tbl3 4 []

@[req "REQ-38211-6.3.1.5-141" "REQ-38211-6.3.1.5-142"]
def l3_5_0 := part FiveGLean.TS38211.Codebook.tbl3 5 []

@[req "REQ-38211-6.3.1.5-143" "REQ-38211-6.3.1.5-145" "REQ-38211-6.3.1.5-144"]
def l3_6_0 := part FiveGLean.TS38211.Codebook.tbl3 6 [2]

@[req "REQ-38211-6.3.1.5-146" "REQ-38211-6.3.1.5-148" "REQ-38211-6.3.1.5-147"]
def l3_7_0 := part FiveGLean.TS38211.Codebook.tbl3 7 [2]

@[req "REQ-38211-6.3.1.5-149" "REQ-38211-6.3.1.5-150"]
def l3_8_0 := part FiveGLean.TS38211.Codebook.tbl3 8 []

@[req "REQ-38211-6.3.1.5-151" "REQ-38211-6.3.1.5-152"]
def l3_9_0 := part FiveGLean.TS38211.Codebook.tbl3 9 []

@[req "REQ-38211-6.3.1.5-153" "REQ-38211-6.3.1.5-155" "REQ-38211-6.3.1.5-154"]
def l3_10_0 := part FiveGLean.TS38211.Codebook.tbl3 10 [3]

@[req "REQ-38211-6.3.1.5-156" "REQ-38211-6.3.1.5-158" "REQ-38211-6.3.1.5-157"]
def l3_11_0 := part FiveGLean.TS38211.Codebook.tbl3 11 [3]

@[req "REQ-38211-6.3.1.5-159" "REQ-38211-6.3.1.5-160"]
def l3_12_0 := part FiveGLean.TS38211.Codebook.tbl3 12 []

@[req "REQ-38211-6.3.1.5-161" "REQ-38211-6.3.1.5-164" "REQ-38211-6.3.1.5-162" "REQ-38211-6.3.1.5-163"]
def l3_13_0 := part FiveGLean.TS38211.Codebook.tbl3 13 [2, 3]

@[req "REQ-38211-6.3.1.5-165" "REQ-38211-6.3.1.5-166"]
def l3_14_0 := part FiveGLean.TS38211.Codebook.tbl3 14 []

@[req "REQ-38211-6.3.1.5-167" "REQ-38211-6.3.1.5-170" "REQ-38211-6.3.1.5-168" "REQ-38211-6.3.1.5-169"]
def l3_15_0 := part FiveGLean.TS38211.Codebook.tbl3 15 [2, 3]

@[req "REQ-38211-6.3.1.5-171" "REQ-38211-6.3.1.5-174" "REQ-38211-6.3.1.5-172" "REQ-38211-6.3.1.5-173"]
def l3_16_0 := part FiveGLean.TS38211.Codebook.tbl3 16 [1, 3]

@[req "REQ-38211-6.3.1.5-175" "REQ-38211-6.3.1.5-178" "REQ-38211-6.3.1.5-176" "REQ-38211-6.3.1.5-177"]
def l3_17_0 := part FiveGLean.TS38211.Codebook.tbl3 17 [1, 2]

@[req "REQ-38211-6.3.1.5-179" "REQ-38211-6.3.1.5-182" "REQ-38211-6.3.1.5-180" "REQ-38211-6.3.1.5-181"]
def l3_18_0 := part FiveGLean.TS38211.Codebook.tbl3 18 [1, 3]

@[req "REQ-38211-6.3.1.5-183" "REQ-38211-6.3.1.5-186" "REQ-38211-6.3.1.5-184" "REQ-38211-6.3.1.5-185"]
def l3_19_0 := part FiveGLean.TS38211.Codebook.tbl3 19 [1, 2]

@[req "REQ-38211-6.3.1.5-187" "REQ-38211-6.3.1.5-188"]
def l3_20_0 := part FiveGLean.TS38211.Codebook.tbl3 20 []

@[req "REQ-38211-6.3.1.5-189" "REQ-38211-6.3.1.5-192" "REQ-38211-6.3.1.5-190" "REQ-38211-6.3.1.5-191"]
def l3_21_0 := part FiveGLean.TS38211.Codebook.tbl3 21 [2, 3]

@[req "REQ-38211-6.3.1.5-193" "REQ-38211-6.3.1.5-194"]
def l3_22_0 := part FiveGLean.TS38211.Codebook.tbl3 22 []

@[req "REQ-38211-6.3.1.5-195" "REQ-38211-6.3.1.5-198" "REQ-38211-6.3.1.5-196" "REQ-38211-6.3.1.5-197"]
def l3_23_0 := part FiveGLean.TS38211.Codebook.tbl3 23 [2, 3]

@[req "REQ-38211-6.3.1.5-199" "REQ-38211-6.3.1.5-202" "REQ-38211-6.3.1.5-200" "REQ-38211-6.3.1.5-201"]
def l3_24_0 := part FiveGLean.TS38211.Codebook.tbl3 24 [1, 3]

@[req "REQ-38211-6.3.1.5-203" "REQ-38211-6.3.1.5-206" "REQ-38211-6.3.1.5-204" "REQ-38211-6.3.1.5-205"]
def l3_25_0 := part FiveGLean.TS38211.Codebook.tbl3 25 [1, 2]

@[req "REQ-38211-6.3.1.5-207" "REQ-38211-6.3.1.5-210" "REQ-38211-6.3.1.5-208" "REQ-38211-6.3.1.5-209"]
def l3_26_0 := part FiveGLean.TS38211.Codebook.tbl3 26 [1, 3]

@[req "REQ-38211-6.3.1.5-211" "REQ-38211-6.3.1.5-214" "REQ-38211-6.3.1.5-212" "REQ-38211-6.3.1.5-213"]
def l3_27_0 := part FiveGLean.TS38211.Codebook.tbl3 27 [1, 2]

@[req "REQ-38211-6.3.1.5-219" "REQ-38211-6.3.1.5-220"]
def l4_0_0 := part FiveGLean.TS38211.Codebook.tbl4 0 []

@[req "REQ-38211-6.3.1.5-221" "REQ-38211-6.3.1.5-222"]
def l4_1_0 := part FiveGLean.TS38211.Codebook.tbl4 1 []

@[req "REQ-38211-6.3.1.5-223" "REQ-38211-6.3.1.5-225" "REQ-38211-6.3.1.5-224"]
def l4_2_0 := part FiveGLean.TS38211.Codebook.tbl4 2 [1]

@[req "REQ-38211-6.3.1.5-230" "REQ-38211-6.3.1.5-231"]
def l5_0_0 := part FiveGLean.TS38211.Codebook.tbl5 0 []

@[req "REQ-38211-6.3.1.5-232" "REQ-38211-6.3.1.5-233"]
def l5_1_0 := part FiveGLean.TS38211.Codebook.tbl5 1 []

@[req "REQ-38211-6.3.1.5-234" "REQ-38211-6.3.1.5-235"]
def l5_2_0 := part FiveGLean.TS38211.Codebook.tbl5 2 []

@[req "REQ-38211-6.3.1.5-236" "REQ-38211-6.3.1.5-237"]
def l5_3_0 := part FiveGLean.TS38211.Codebook.tbl5 3 []

@[req "REQ-38211-6.3.1.5-238" "REQ-38211-6.3.1.5-239"]
def l5_4_0 := part FiveGLean.TS38211.Codebook.tbl5 4 []

@[req "REQ-38211-6.3.1.5-240" "REQ-38211-6.3.1.5-241"]
def l5_5_0 := part FiveGLean.TS38211.Codebook.tbl5 5 []

@[req "REQ-38211-6.3.1.5-242" "REQ-38211-6.3.1.5-244" "REQ-38211-6.3.1.5-243"]
def l5_6_0 := part FiveGLean.TS38211.Codebook.tbl5 6 [3]

@[req "REQ-38211-6.3.1.5-245" "REQ-38211-6.3.1.5-247" "REQ-38211-6.3.1.5-246"]
def l5_7_0 := part FiveGLean.TS38211.Codebook.tbl5 7 [3]

@[req "REQ-38211-6.3.1.5-248" "REQ-38211-6.3.1.5-250" "REQ-38211-6.3.1.5-249"]
def l5_8_0 := part FiveGLean.TS38211.Codebook.tbl5 8 [2]

@[req "REQ-38211-6.3.1.5-251" "REQ-38211-6.3.1.5-253" "REQ-38211-6.3.1.5-252"]
def l5_9_0 := part FiveGLean.TS38211.Codebook.tbl5 9 [2]

@[req "REQ-38211-6.3.1.5-254" "REQ-38211-6.3.1.5-256" "REQ-38211-6.3.1.5-255"]
def l5_10_0 := part FiveGLean.TS38211.Codebook.tbl5 10 [3]

@[req "REQ-38211-6.3.1.5-257" "REQ-38211-6.3.1.5-259" "REQ-38211-6.3.1.5-258"]
def l5_11_0 := part FiveGLean.TS38211.Codebook.tbl5 11 [3]

@[req "REQ-38211-6.3.1.5-260" "REQ-38211-6.3.1.5-262" "REQ-38211-6.3.1.5-261"]
def l5_12_0 := part FiveGLean.TS38211.Codebook.tbl5 12 [2]

@[req "REQ-38211-6.3.1.5-263" "REQ-38211-6.3.1.5-265" "REQ-38211-6.3.1.5-264"]
def l5_13_0 := part FiveGLean.TS38211.Codebook.tbl5 13 [2]

@[req "REQ-38211-6.3.1.5-266" "REQ-38211-6.3.1.5-267"]
def l5_14_0 := part FiveGLean.TS38211.Codebook.tbl5 14 []

@[req "REQ-38211-6.3.1.5-268" "REQ-38211-6.3.1.5-271" "REQ-38211-6.3.1.5-269" "REQ-38211-6.3.1.5-270"]
def l5_15_0 := part FiveGLean.TS38211.Codebook.tbl5 15 [2, 3]

@[req "REQ-38211-6.3.1.5-272" "REQ-38211-6.3.1.5-275" "REQ-38211-6.3.1.5-273" "REQ-38211-6.3.1.5-274"]
def l5_16_0 := part FiveGLean.TS38211.Codebook.tbl5 16 [1, 3]

@[req "REQ-38211-6.3.1.5-276" "REQ-38211-6.3.1.5-279" "REQ-38211-6.3.1.5-277" "REQ-38211-6.3.1.5-278"]
def l5_17_0 := part FiveGLean.TS38211.Codebook.tbl5 17 [1, 2]

@[req "REQ-38211-6.3.1.5-280" "REQ-38211-6.3.1.5-281"]
def l5_18_0 := part FiveGLean.TS38211.Codebook.tbl5 18 []

@[req "REQ-38211-6.3.1.5-282" "REQ-38211-6.3.1.5-285" "REQ-38211-6.3.1.5-283" "REQ-38211-6.3.1.5-284"]
def l5_19_0 := part FiveGLean.TS38211.Codebook.tbl5 19 [2, 3]

@[req "REQ-38211-6.3.1.5-286" "REQ-38211-6.3.1.5-289" "REQ-38211-6.3.1.5-287" "REQ-38211-6.3.1.5-288"]
def l5_20_0 := part FiveGLean.TS38211.Codebook.tbl5 20 [1, 3]

@[req "REQ-38211-6.3.1.5-290" "REQ-38211-6.3.1.5-293" "REQ-38211-6.3.1.5-291" "REQ-38211-6.3.1.5-292"]
def l5_21_0 := part FiveGLean.TS38211.Codebook.tbl5 21 [1, 2]

@[req "REQ-38211-6.3.1.5-298" "REQ-38211-6.3.1.5-299"]
def l6_0_0 := part FiveGLean.TS38211.Codebook.tbl6 0 []

@[req "REQ-38211-6.3.1.5-300" "REQ-38211-6.3.1.5-301"]
def l6_1_0 := part FiveGLean.TS38211.Codebook.tbl6 1 []

@[req "REQ-38211-6.3.1.5-302" "REQ-38211-6.3.1.5-303"]
def l6_2_0 := part FiveGLean.TS38211.Codebook.tbl6 2 []

@[req "REQ-38211-6.3.1.5-304" "REQ-38211-6.3.1.5-305"]
def l6_3_0 := part FiveGLean.TS38211.Codebook.tbl6 3 []

@[req "REQ-38211-6.3.1.5-306" "REQ-38211-6.3.1.5-309" "REQ-38211-6.3.1.5-307" "REQ-38211-6.3.1.5-308"]
def l6_4_0 := part FiveGLean.TS38211.Codebook.tbl6 4 [2, 3]

@[req "REQ-38211-6.3.1.5-310" "REQ-38211-6.3.1.5-311"]
def l6_5_0 := part FiveGLean.TS38211.Codebook.tbl6 5 []

@[req "REQ-38211-6.3.1.5-312" "REQ-38211-6.3.1.5-315" "REQ-38211-6.3.1.5-313" "REQ-38211-6.3.1.5-314"]
def l6_6_0 := part FiveGLean.TS38211.Codebook.tbl6 6 [2, 3]

@[req "REQ-38211-6.3.1.5-320" "REQ-38211-6.3.1.5-321"]
def l7_0_0 := part FiveGLean.TS38211.Codebook.tbl7 0 []

@[req "REQ-38211-6.3.1.5-322" "REQ-38211-6.3.1.5-323"]
def l7_1_0 := part FiveGLean.TS38211.Codebook.tbl7 1 []

@[req "REQ-38211-6.3.1.5-324" "REQ-38211-6.3.1.5-327" "REQ-38211-6.3.1.5-325" "REQ-38211-6.3.1.5-326"]
def l7_2_0 := part FiveGLean.TS38211.Codebook.tbl7 2 [2, 3]

@[req "REQ-38211-6.3.1.5-328" "REQ-38211-6.3.1.5-329"]
def l7_3_0 := part FiveGLean.TS38211.Codebook.tbl7 3 []

@[req "REQ-38211-6.3.1.5-330" "REQ-38211-6.3.1.5-333" "REQ-38211-6.3.1.5-331" "REQ-38211-6.3.1.5-332"]
def l7_4_0 := part FiveGLean.TS38211.Codebook.tbl7 4 [2, 3]

@[req "REQ-38211-6.3.1.5-352" "REQ-38211-6.3.1.5-353"]
def l9_0_0 := part FiveGLean.TS38211.Codebook8.tbl9 0 []

@[req "REQ-38211-6.3.1.5-354" "REQ-38211-6.3.1.5-359" "REQ-38211-6.3.1.5-355" "REQ-38211-6.3.1.5-356"]
def l9_1_0 := part FiveGLean.TS38211.Codebook8.tbl9 1 [4, 5]

@[req "REQ-38211-6.3.1.5-357" "REQ-38211-6.3.1.5-358"]
def l9_1_1 := part FiveGLean.TS38211.Codebook8.tbl9 1 [6, 7]

@[req "REQ-38211-6.3.1.5-360" "REQ-38211-6.3.1.5-365" "REQ-38211-6.3.1.5-361" "REQ-38211-6.3.1.5-362"]
def l9_2_0 := part FiveGLean.TS38211.Codebook8.tbl9 2 [4, 5]

@[req "REQ-38211-6.3.1.5-363" "REQ-38211-6.3.1.5-364"]
def l9_2_1 := part FiveGLean.TS38211.Codebook8.tbl9 2 [6, 7]

@[req "REQ-38211-6.3.1.5-366" "REQ-38211-6.3.1.5-371" "REQ-38211-6.3.1.5-367" "REQ-38211-6.3.1.5-368"]
def l9_3_0 := part FiveGLean.TS38211.Codebook8.tbl9 3 [4, 5]

@[req "REQ-38211-6.3.1.5-369" "REQ-38211-6.3.1.5-370"]
def l9_3_1 := part FiveGLean.TS38211.Codebook8.tbl9 3 [6, 7]

@[req "REQ-38211-6.3.1.5-372" "REQ-38211-6.3.1.5-379" "REQ-38211-6.3.1.5-373" "REQ-38211-6.3.1.5-374"]
def l9_4_0 := part FiveGLean.TS38211.Codebook8.tbl9 4 [1, 2]

@[req "REQ-38211-6.3.1.5-375" "REQ-38211-6.3.1.5-376" "REQ-38211-6.3.1.5-377" "REQ-38211-6.3.1.5-378"]
def l9_4_1 := part FiveGLean.TS38211.Codebook8.tbl9 4 [3, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-380" "REQ-38211-6.3.1.5-387" "REQ-38211-6.3.1.5-381" "REQ-38211-6.3.1.5-382"]
def l9_5_0 := part FiveGLean.TS38211.Codebook8.tbl9 5 [1, 2]

@[req "REQ-38211-6.3.1.5-383" "REQ-38211-6.3.1.5-384" "REQ-38211-6.3.1.5-385" "REQ-38211-6.3.1.5-386"]
def l9_5_1 := part FiveGLean.TS38211.Codebook8.tbl9 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-388" "REQ-38211-6.3.1.5-395" "REQ-38211-6.3.1.5-389" "REQ-38211-6.3.1.5-390"]
def l9_6_0 := part FiveGLean.TS38211.Codebook8.tbl9 6 [1, 2]

@[req "REQ-38211-6.3.1.5-391" "REQ-38211-6.3.1.5-392" "REQ-38211-6.3.1.5-393" "REQ-38211-6.3.1.5-394"]
def l9_6_1 := part FiveGLean.TS38211.Codebook8.tbl9 6 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-396" "REQ-38211-6.3.1.5-403" "REQ-38211-6.3.1.5-397" "REQ-38211-6.3.1.5-398"]
def l9_7_0 := part FiveGLean.TS38211.Codebook8.tbl9 7 [1, 2]

@[req "REQ-38211-6.3.1.5-399" "REQ-38211-6.3.1.5-400" "REQ-38211-6.3.1.5-401" "REQ-38211-6.3.1.5-402"]
def l9_7_1 := part FiveGLean.TS38211.Codebook8.tbl9 7 [3, 4, 6, 7]

@[req "REQ-38211-6.3.1.5-404" "REQ-38211-6.3.1.5-409" "REQ-38211-6.3.1.5-405" "REQ-38211-6.3.1.5-406"]
def l9_8_0 := part FiveGLean.TS38211.Codebook8.tbl9 8 [1, 3]

@[req "REQ-38211-6.3.1.5-407" "REQ-38211-6.3.1.5-408"]
def l9_8_1 := part FiveGLean.TS38211.Codebook8.tbl9 8 [5, 7]

@[req "REQ-38211-6.3.1.5-410" "REQ-38211-6.3.1.5-417" "REQ-38211-6.3.1.5-411" "REQ-38211-6.3.1.5-412"]
def l9_9_0 := part FiveGLean.TS38211.Codebook8.tbl9 9 [1, 3]

@[req "REQ-38211-6.3.1.5-413" "REQ-38211-6.3.1.5-414" "REQ-38211-6.3.1.5-415" "REQ-38211-6.3.1.5-416"]
def l9_9_1 := part FiveGLean.TS38211.Codebook8.tbl9 9 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-418" "REQ-38211-6.3.1.5-423" "REQ-38211-6.3.1.5-419" "REQ-38211-6.3.1.5-420"]
def l9_10_0 := part FiveGLean.TS38211.Codebook8.tbl9 10 [1, 3]

@[req "REQ-38211-6.3.1.5-421" "REQ-38211-6.3.1.5-422"]
def l9_10_1 := part FiveGLean.TS38211.Codebook8.tbl9 10 [4, 6]

@[req "REQ-38211-6.3.1.5-424" "REQ-38211-6.3.1.5-431" "REQ-38211-6.3.1.5-425" "REQ-38211-6.3.1.5-426"]
def l9_11_0 := part FiveGLean.TS38211.Codebook8.tbl9 11 [1, 3]

@[req "REQ-38211-6.3.1.5-427" "REQ-38211-6.3.1.5-428" "REQ-38211-6.3.1.5-429" "REQ-38211-6.3.1.5-430"]
def l9_11_1 := part FiveGLean.TS38211.Codebook8.tbl9 11 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-432" "REQ-38211-6.3.1.5-439" "REQ-38211-6.3.1.5-433" "REQ-38211-6.3.1.5-434"]
def l9_12_0 := part FiveGLean.TS38211.Codebook8.tbl9 12 [1, 2]

@[req "REQ-38211-6.3.1.5-435" "REQ-38211-6.3.1.5-436" "REQ-38211-6.3.1.5-437" "REQ-38211-6.3.1.5-438"]
def l9_12_1 := part FiveGLean.TS38211.Codebook8.tbl9 12 [3, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-440" "REQ-38211-6.3.1.5-447" "REQ-38211-6.3.1.5-441" "REQ-38211-6.3.1.5-442"]
def l9_13_0 := part FiveGLean.TS38211.Codebook8.tbl9 13 [1, 2]

@[req "REQ-38211-6.3.1.5-443" "REQ-38211-6.3.1.5-444" "REQ-38211-6.3.1.5-445" "REQ-38211-6.3.1.5-446"]
def l9_13_1 := part FiveGLean.TS38211.Codebook8.tbl9 13 [3, 4, 6, 7]

@[req "REQ-38211-6.3.1.5-448" "REQ-38211-6.3.1.5-455" "REQ-38211-6.3.1.5-449" "REQ-38211-6.3.1.5-450"]
def l9_14_0 := part FiveGLean.TS38211.Codebook8.tbl9 14 [1, 2]

@[req "REQ-38211-6.3.1.5-451" "REQ-38211-6.3.1.5-452" "REQ-38211-6.3.1.5-453" "REQ-38211-6.3.1.5-454"]
def l9_14_1 := part FiveGLean.TS38211.Codebook8.tbl9 14 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-456" "REQ-38211-6.3.1.5-463" "REQ-38211-6.3.1.5-457" "REQ-38211-6.3.1.5-458"]
def l9_15_0 := part FiveGLean.TS38211.Codebook8.tbl9 15 [1, 2]

@[req "REQ-38211-6.3.1.5-459" "REQ-38211-6.3.1.5-460" "REQ-38211-6.3.1.5-461" "REQ-38211-6.3.1.5-462"]
def l9_15_1 := part FiveGLean.TS38211.Codebook8.tbl9 15 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-467" "REQ-38211-6.3.1.5-472" "REQ-38211-6.3.1.5-468" "REQ-38211-6.3.1.5-469"]
def l10_0_0 := part FiveGLean.TS38211.Codebook8.tbl10 0 [4, 5]

@[req "REQ-38211-6.3.1.5-470" "REQ-38211-6.3.1.5-471"]
def l10_0_1 := part FiveGLean.TS38211.Codebook8.tbl10 0 [6, 7]

@[req "REQ-38211-6.3.1.5-473" "REQ-38211-6.3.1.5-478" "REQ-38211-6.3.1.5-474" "REQ-38211-6.3.1.5-475"]
def l10_1_0 := part FiveGLean.TS38211.Codebook8.tbl10 1 [4, 5]

@[req "REQ-38211-6.3.1.5-476" "REQ-38211-6.3.1.5-477"]
def l10_1_1 := part FiveGLean.TS38211.Codebook8.tbl10 1 [6, 7]

@[req "REQ-38211-6.3.1.5-479" "REQ-38211-6.3.1.5-486" "REQ-38211-6.3.1.5-480" "REQ-38211-6.3.1.5-481"]
def l10_2_0 := part FiveGLean.TS38211.Codebook8.tbl10 2 [1, 2]

@[req "REQ-38211-6.3.1.5-482" "REQ-38211-6.3.1.5-483" "REQ-38211-6.3.1.5-484" "REQ-38211-6.3.1.5-485"]
def l10_2_1 := part FiveGLean.TS38211.Codebook8.tbl10 2 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-487" "REQ-38211-6.3.1.5-495" "REQ-38211-6.3.1.5-488" "REQ-38211-6.3.1.5-489"]
def l10_3_0 := part FiveGLean.TS38211.Codebook8.tbl10 3 [1, 2]

@[req "REQ-38211-6.3.1.5-490" "REQ-38211-6.3.1.5-491" "REQ-38211-6.3.1.5-492" "REQ-38211-6.3.1.5-493"]
def l10_3_1 := part FiveGLean.TS38211.Codebook8.tbl10 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-494"]
def l10_3_2 := part FiveGLean.TS38211.Codebook8.tbl10 3 [7]

@[req "REQ-38211-6.3.1.5-496" "REQ-38211-6.3.1.5-501" "REQ-38211-6.3.1.5-497" "REQ-38211-6.3.1.5-498"]
def l10_4_0 := part FiveGLean.TS38211.Codebook8.tbl10 4 [1, 3]

@[req "REQ-38211-6.3.1.5-499" "REQ-38211-6.3.1.5-500"]
def l10_4_1 := part FiveGLean.TS38211.Codebook8.tbl10 4 [4, 6]

@[req "REQ-38211-6.3.1.5-502" "REQ-38211-6.3.1.5-509" "REQ-38211-6.3.1.5-503" "REQ-38211-6.3.1.5-504"]
def l10_5_0 := part FiveGLean.TS38211.Codebook8.tbl10 5 [1, 3]

@[req "REQ-38211-6.3.1.5-505" "REQ-38211-6.3.1.5-506" "REQ-38211-6.3.1.5-507" "REQ-38211-6.3.1.5-508"]
def l10_5_1 := part FiveGLean.TS38211.Codebook8.tbl10 5 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-510" "REQ-38211-6.3.1.5-517" "REQ-38211-6.3.1.5-511" "REQ-38211-6.3.1.5-512"]
def l10_6_0 := part FiveGLean.TS38211.Codebook8.tbl10 6 [1, 2]

@[req "REQ-38211-6.3.1.5-513" "REQ-38211-6.3.1.5-514" "REQ-38211-6.3.1.5-515" "REQ-38211-6.3.1.5-516"]
def l10_6_1 := part FiveGLean.TS38211.Codebook8.tbl10 6 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-518" "REQ-38211-6.3.1.5-526" "REQ-38211-6.3.1.5-519" "REQ-38211-6.3.1.5-520"]
def l10_7_0 := part FiveGLean.TS38211.Codebook8.tbl10 7 [1, 2]

@[req "REQ-38211-6.3.1.5-521" "REQ-38211-6.3.1.5-522" "REQ-38211-6.3.1.5-523" "REQ-38211-6.3.1.5-524"]
def l10_7_1 := part FiveGLean.TS38211.Codebook8.tbl10 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-525"]
def l10_7_2 := part FiveGLean.TS38211.Codebook8.tbl10 7 [7]

@[req "REQ-38211-6.3.1.5-527" "REQ-38211-6.3.1.5-535" "REQ-38211-6.3.1.5-528" "REQ-38211-6.3.1.5-529"]
def l10_8_0 := part FiveGLean.TS38211.Codebook8.tbl10 8 [1, 2]

@[req "REQ-38211-6.3.1.5-530" "REQ-38211-6.3.1.5-531" "REQ-38211-6.3.1.5-532" "REQ-38211-6.3.1.5-533"]
def l10_8_1 := part FiveGLean.TS38211.Codebook8.tbl10 8 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-534"]
def l10_8_2 := part FiveGLean.TS38211.Codebook8.tbl10 8 [7]

@[req "REQ-38211-6.3.1.5-536" "REQ-38211-6.3.1.5-544" "REQ-38211-6.3.1.5-537" "REQ-38211-6.3.1.5-538"]
def l10_9_0 := part FiveGLean.TS38211.Codebook8.tbl10 9 [1, 2]

@[req "REQ-38211-6.3.1.5-539" "REQ-38211-6.3.1.5-540" "REQ-38211-6.3.1.5-541" "REQ-38211-6.3.1.5-542"]
def l10_9_1 := part FiveGLean.TS38211.Codebook8.tbl10 9 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-543"]
def l10_9_2 := part FiveGLean.TS38211.Codebook8.tbl10 9 [7]

@[req "REQ-38211-6.3.1.5-545" "REQ-38211-6.3.1.5-553" "REQ-38211-6.3.1.5-546" "REQ-38211-6.3.1.5-547"]
def l10_10_0 := part FiveGLean.TS38211.Codebook8.tbl10 10 [1, 2]

@[req "REQ-38211-6.3.1.5-548" "REQ-38211-6.3.1.5-549" "REQ-38211-6.3.1.5-550" "REQ-38211-6.3.1.5-551"]
def l10_10_1 := part FiveGLean.TS38211.Codebook8.tbl10 10 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-552"]
def l10_10_2 := part FiveGLean.TS38211.Codebook8.tbl10 10 [7]

@[req "REQ-38211-6.3.1.5-554" "REQ-38211-6.3.1.5-562" "REQ-38211-6.3.1.5-555" "REQ-38211-6.3.1.5-556"]
def l10_11_0 := part FiveGLean.TS38211.Codebook8.tbl10 11 [1, 2]

@[req "REQ-38211-6.3.1.5-557" "REQ-38211-6.3.1.5-558" "REQ-38211-6.3.1.5-559" "REQ-38211-6.3.1.5-560"]
def l10_11_1 := part FiveGLean.TS38211.Codebook8.tbl10 11 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-561"]
def l10_11_2 := part FiveGLean.TS38211.Codebook8.tbl10 11 [7]

@[req "REQ-38211-6.3.1.5-563" "REQ-38211-6.3.1.5-571" "REQ-38211-6.3.1.5-564" "REQ-38211-6.3.1.5-565"]
def l10_12_0 := part FiveGLean.TS38211.Codebook8.tbl10 12 [1, 2]

@[req "REQ-38211-6.3.1.5-566" "REQ-38211-6.3.1.5-567" "REQ-38211-6.3.1.5-568" "REQ-38211-6.3.1.5-569"]
def l10_12_1 := part FiveGLean.TS38211.Codebook8.tbl10 12 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-570"]
def l10_12_2 := part FiveGLean.TS38211.Codebook8.tbl10 12 [7]

@[req "REQ-38211-6.3.1.5-572" "REQ-38211-6.3.1.5-579" "REQ-38211-6.3.1.5-573" "REQ-38211-6.3.1.5-574"]
def l10_13_0 := part FiveGLean.TS38211.Codebook8.tbl10 13 [1, 2]

@[req "REQ-38211-6.3.1.5-575" "REQ-38211-6.3.1.5-576" "REQ-38211-6.3.1.5-577" "REQ-38211-6.3.1.5-578"]
def l10_13_1 := part FiveGLean.TS38211.Codebook8.tbl10 13 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-580" "REQ-38211-6.3.1.5-588" "REQ-38211-6.3.1.5-581" "REQ-38211-6.3.1.5-582"]
def l10_14_0 := part FiveGLean.TS38211.Codebook8.tbl10 14 [1, 2]

@[req "REQ-38211-6.3.1.5-583" "REQ-38211-6.3.1.5-584" "REQ-38211-6.3.1.5-585" "REQ-38211-6.3.1.5-586"]
def l10_14_1 := part FiveGLean.TS38211.Codebook8.tbl10 14 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-587"]
def l10_14_2 := part FiveGLean.TS38211.Codebook8.tbl10 14 [7]

@[req "REQ-38211-6.3.1.5-589" "REQ-38211-6.3.1.5-597" "REQ-38211-6.3.1.5-590" "REQ-38211-6.3.1.5-591"]
def l10_15_0 := part FiveGLean.TS38211.Codebook8.tbl10 15 [1, 2]

@[req "REQ-38211-6.3.1.5-592" "REQ-38211-6.3.1.5-593" "REQ-38211-6.3.1.5-594" "REQ-38211-6.3.1.5-595"]
def l10_15_1 := part FiveGLean.TS38211.Codebook8.tbl10 15 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-596"]
def l10_15_2 := part FiveGLean.TS38211.Codebook8.tbl10 15 [7]

@[req "REQ-38211-6.3.1.5-598" "REQ-38211-6.3.1.5-605" "REQ-38211-6.3.1.5-599" "REQ-38211-6.3.1.5-600"]
def l10_16_0 := part FiveGLean.TS38211.Codebook8.tbl10 16 [1, 3]

@[req "REQ-38211-6.3.1.5-601" "REQ-38211-6.3.1.5-602" "REQ-38211-6.3.1.5-603" "REQ-38211-6.3.1.5-604"]
def l10_16_1 := part FiveGLean.TS38211.Codebook8.tbl10 16 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-606" "REQ-38211-6.3.1.5-613" "REQ-38211-6.3.1.5-607" "REQ-38211-6.3.1.5-608"]
def l10_17_0 := part FiveGLean.TS38211.Codebook8.tbl10 17 [1, 3]

@[req "REQ-38211-6.3.1.5-609" "REQ-38211-6.3.1.5-610" "REQ-38211-6.3.1.5-611" "REQ-38211-6.3.1.5-612"]
def l10_17_1 := part FiveGLean.TS38211.Codebook8.tbl10 17 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-614" "REQ-38211-6.3.1.5-621" "REQ-38211-6.3.1.5-615" "REQ-38211-6.3.1.5-616"]
def l10_18_0 := part FiveGLean.TS38211.Codebook8.tbl10 18 [1, 2]

@[req "REQ-38211-6.3.1.5-617" "REQ-38211-6.3.1.5-618" "REQ-38211-6.3.1.5-619" "REQ-38211-6.3.1.5-620"]
def l10_18_1 := part FiveGLean.TS38211.Codebook8.tbl10 18 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-622" "REQ-38211-6.3.1.5-630" "REQ-38211-6.3.1.5-623" "REQ-38211-6.3.1.5-624"]
def l10_19_0 := part FiveGLean.TS38211.Codebook8.tbl10 19 [1, 2]

@[req "REQ-38211-6.3.1.5-625" "REQ-38211-6.3.1.5-626" "REQ-38211-6.3.1.5-627" "REQ-38211-6.3.1.5-628"]
def l10_19_1 := part FiveGLean.TS38211.Codebook8.tbl10 19 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-629"]
def l10_19_2 := part FiveGLean.TS38211.Codebook8.tbl10 19 [7]

@[req "REQ-38211-6.3.1.5-631" "REQ-38211-6.3.1.5-638" "REQ-38211-6.3.1.5-632" "REQ-38211-6.3.1.5-633"]
def l10_20_0 := part FiveGLean.TS38211.Codebook8.tbl10 20 [1, 3]

@[req "REQ-38211-6.3.1.5-634" "REQ-38211-6.3.1.5-635" "REQ-38211-6.3.1.5-636" "REQ-38211-6.3.1.5-637"]
def l10_20_1 := part FiveGLean.TS38211.Codebook8.tbl10 20 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-639" "REQ-38211-6.3.1.5-646" "REQ-38211-6.3.1.5-640" "REQ-38211-6.3.1.5-641"]
def l10_21_0 := part FiveGLean.TS38211.Codebook8.tbl10 21 [1, 3]

@[req "REQ-38211-6.3.1.5-642" "REQ-38211-6.3.1.5-643" "REQ-38211-6.3.1.5-644" "REQ-38211-6.3.1.5-645"]
def l10_21_1 := part FiveGLean.TS38211.Codebook8.tbl10 21 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-647" "REQ-38211-6.3.1.5-654" "REQ-38211-6.3.1.5-648" "REQ-38211-6.3.1.5-649"]
def l10_22_0 := part FiveGLean.TS38211.Codebook8.tbl10 22 [1, 2]

@[req "REQ-38211-6.3.1.5-650" "REQ-38211-6.3.1.5-651" "REQ-38211-6.3.1.5-652" "REQ-38211-6.3.1.5-653"]
def l10_22_1 := part FiveGLean.TS38211.Codebook8.tbl10 22 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-655" "REQ-38211-6.3.1.5-663" "REQ-38211-6.3.1.5-656" "REQ-38211-6.3.1.5-657"]
def l10_23_0 := part FiveGLean.TS38211.Codebook8.tbl10 23 [1, 2]

@[req "REQ-38211-6.3.1.5-658" "REQ-38211-6.3.1.5-659" "REQ-38211-6.3.1.5-660" "REQ-38211-6.3.1.5-661"]
def l10_23_1 := part FiveGLean.TS38211.Codebook8.tbl10 23 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-662"]
def l10_23_2 := part FiveGLean.TS38211.Codebook8.tbl10 23 [7]

@[req "REQ-38211-6.3.1.5-664" "REQ-38211-6.3.1.5-672" "REQ-38211-6.3.1.5-665" "REQ-38211-6.3.1.5-666"]
def l10_24_0 := part FiveGLean.TS38211.Codebook8.tbl10 24 [1, 2]

@[req "REQ-38211-6.3.1.5-667" "REQ-38211-6.3.1.5-668" "REQ-38211-6.3.1.5-669" "REQ-38211-6.3.1.5-670"]
def l10_24_1 := part FiveGLean.TS38211.Codebook8.tbl10 24 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-671"]
def l10_24_2 := part FiveGLean.TS38211.Codebook8.tbl10 24 [7]

@[req "REQ-38211-6.3.1.5-673" "REQ-38211-6.3.1.5-681" "REQ-38211-6.3.1.5-674" "REQ-38211-6.3.1.5-675"]
def l10_25_0 := part FiveGLean.TS38211.Codebook8.tbl10 25 [1, 2]

@[req "REQ-38211-6.3.1.5-676" "REQ-38211-6.3.1.5-677" "REQ-38211-6.3.1.5-678" "REQ-38211-6.3.1.5-679"]
def l10_25_1 := part FiveGLean.TS38211.Codebook8.tbl10 25 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-680"]
def l10_25_2 := part FiveGLean.TS38211.Codebook8.tbl10 25 [7]

@[req "REQ-38211-6.3.1.5-682" "REQ-38211-6.3.1.5-690" "REQ-38211-6.3.1.5-683" "REQ-38211-6.3.1.5-684"]
def l10_26_0 := part FiveGLean.TS38211.Codebook8.tbl10 26 [1, 2]

@[req "REQ-38211-6.3.1.5-685" "REQ-38211-6.3.1.5-686" "REQ-38211-6.3.1.5-687" "REQ-38211-6.3.1.5-688"]
def l10_26_1 := part FiveGLean.TS38211.Codebook8.tbl10 26 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-689"]
def l10_26_2 := part FiveGLean.TS38211.Codebook8.tbl10 26 [7]

@[req "REQ-38211-6.3.1.5-691" "REQ-38211-6.3.1.5-699" "REQ-38211-6.3.1.5-692" "REQ-38211-6.3.1.5-693"]
def l10_27_0 := part FiveGLean.TS38211.Codebook8.tbl10 27 [1, 2]

@[req "REQ-38211-6.3.1.5-694" "REQ-38211-6.3.1.5-695" "REQ-38211-6.3.1.5-696" "REQ-38211-6.3.1.5-697"]
def l10_27_1 := part FiveGLean.TS38211.Codebook8.tbl10 27 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-698"]
def l10_27_2 := part FiveGLean.TS38211.Codebook8.tbl10 27 [7]

@[req "REQ-38211-6.3.1.5-700" "REQ-38211-6.3.1.5-708" "REQ-38211-6.3.1.5-701" "REQ-38211-6.3.1.5-702"]
def l10_28_0 := part FiveGLean.TS38211.Codebook8.tbl10 28 [1, 2]

@[req "REQ-38211-6.3.1.5-703" "REQ-38211-6.3.1.5-704" "REQ-38211-6.3.1.5-705" "REQ-38211-6.3.1.5-706"]
def l10_28_1 := part FiveGLean.TS38211.Codebook8.tbl10 28 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-707"]
def l10_28_2 := part FiveGLean.TS38211.Codebook8.tbl10 28 [7]

@[req "REQ-38211-6.3.1.5-709" "REQ-38211-6.3.1.5-716" "REQ-38211-6.3.1.5-710" "REQ-38211-6.3.1.5-711"]
def l10_29_0 := part FiveGLean.TS38211.Codebook8.tbl10 29 [1, 2]

@[req "REQ-38211-6.3.1.5-712" "REQ-38211-6.3.1.5-713" "REQ-38211-6.3.1.5-714" "REQ-38211-6.3.1.5-715"]
def l10_29_1 := part FiveGLean.TS38211.Codebook8.tbl10 29 [3, 4, 6, 7]

@[req "REQ-38211-6.3.1.5-717" "REQ-38211-6.3.1.5-725" "REQ-38211-6.3.1.5-718" "REQ-38211-6.3.1.5-719"]
def l10_30_0 := part FiveGLean.TS38211.Codebook8.tbl10 30 [1, 2]

@[req "REQ-38211-6.3.1.5-720" "REQ-38211-6.3.1.5-721" "REQ-38211-6.3.1.5-722" "REQ-38211-6.3.1.5-723"]
def l10_30_1 := part FiveGLean.TS38211.Codebook8.tbl10 30 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-724"]
def l10_30_2 := part FiveGLean.TS38211.Codebook8.tbl10 30 [7]

@[req "REQ-38211-6.3.1.5-726" "REQ-38211-6.3.1.5-734" "REQ-38211-6.3.1.5-727" "REQ-38211-6.3.1.5-728"]
def l10_31_0 := part FiveGLean.TS38211.Codebook8.tbl10 31 [1, 2]

@[req "REQ-38211-6.3.1.5-729" "REQ-38211-6.3.1.5-730" "REQ-38211-6.3.1.5-731" "REQ-38211-6.3.1.5-732"]
def l10_31_1 := part FiveGLean.TS38211.Codebook8.tbl10 31 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-733"]
def l10_31_2 := part FiveGLean.TS38211.Codebook8.tbl10 31 [7]

@[req "REQ-38211-6.3.1.5-738" "REQ-38211-6.3.1.5-746" "REQ-38211-6.3.1.5-739" "REQ-38211-6.3.1.5-740"]
def l11_0_0 := part FiveGLean.TS38211.Codebook8.tbl11 0 [1, 2]

@[req "REQ-38211-6.3.1.5-741" "REQ-38211-6.3.1.5-742" "REQ-38211-6.3.1.5-743" "REQ-38211-6.3.1.5-744"]
def l11_0_1 := part FiveGLean.TS38211.Codebook8.tbl11 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-745"]
def l11_0_2 := part FiveGLean.TS38211.Codebook8.tbl11 0 [7]

@[req "REQ-38211-6.3.1.5-747" "REQ-38211-6.3.1.5-755" "REQ-38211-6.3.1.5-748" "REQ-38211-6.3.1.5-749"]
def l11_1_0 := part FiveGLean.TS38211.Codebook8.tbl11 1 [1, 2]

@[req "REQ-38211-6.3.1.5-750" "REQ-38211-6.3.1.5-751" "REQ-38211-6.3.1.5-752" "REQ-38211-6.3.1.5-753"]
def l11_1_1 := part FiveGLean.TS38211.Codebook8.tbl11 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-754"]
def l11_1_2 := part FiveGLean.TS38211.Codebook8.tbl11 1 [7]

@[req "REQ-38211-6.3.1.5-756" "REQ-38211-6.3.1.5-763" "REQ-38211-6.3.1.5-757" "REQ-38211-6.3.1.5-758"]
def l11_2_0 := part FiveGLean.TS38211.Codebook8.tbl11 2 [1, 3]

@[req "REQ-38211-6.3.1.5-759" "REQ-38211-6.3.1.5-760" "REQ-38211-6.3.1.5-761" "REQ-38211-6.3.1.5-762"]
def l11_2_1 := part FiveGLean.TS38211.Codebook8.tbl11 2 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-764" "REQ-38211-6.3.1.5-771" "REQ-38211-6.3.1.5-765" "REQ-38211-6.3.1.5-766"]
def l11_3_0 := part FiveGLean.TS38211.Codebook8.tbl11 3 [1, 3]

@[req "REQ-38211-6.3.1.5-767" "REQ-38211-6.3.1.5-768" "REQ-38211-6.3.1.5-769" "REQ-38211-6.3.1.5-770"]
def l11_3_1 := part FiveGLean.TS38211.Codebook8.tbl11 3 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-772" "REQ-38211-6.3.1.5-780" "REQ-38211-6.3.1.5-773" "REQ-38211-6.3.1.5-774"]
def l11_4_0 := part FiveGLean.TS38211.Codebook8.tbl11 4 [1, 2]

@[req "REQ-38211-6.3.1.5-775" "REQ-38211-6.3.1.5-776" "REQ-38211-6.3.1.5-777" "REQ-38211-6.3.1.5-778"]
def l11_4_1 := part FiveGLean.TS38211.Codebook8.tbl11 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-779"]
def l11_4_2 := part FiveGLean.TS38211.Codebook8.tbl11 4 [7]

@[req "REQ-38211-6.3.1.5-781" "REQ-38211-6.3.1.5-789" "REQ-38211-6.3.1.5-782" "REQ-38211-6.3.1.5-783"]
def l11_5_0 := part FiveGLean.TS38211.Codebook8.tbl11 5 [1, 2]

@[req "REQ-38211-6.3.1.5-784" "REQ-38211-6.3.1.5-785" "REQ-38211-6.3.1.5-786" "REQ-38211-6.3.1.5-787"]
def l11_5_1 := part FiveGLean.TS38211.Codebook8.tbl11 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-788"]
def l11_5_2 := part FiveGLean.TS38211.Codebook8.tbl11 5 [7]

@[req "REQ-38211-6.3.1.5-790" "REQ-38211-6.3.1.5-798" "REQ-38211-6.3.1.5-791" "REQ-38211-6.3.1.5-792"]
def l11_6_0 := part FiveGLean.TS38211.Codebook8.tbl11 6 [1, 2]

@[req "REQ-38211-6.3.1.5-793" "REQ-38211-6.3.1.5-794" "REQ-38211-6.3.1.5-795" "REQ-38211-6.3.1.5-796"]
def l11_6_1 := part FiveGLean.TS38211.Codebook8.tbl11 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-797"]
def l11_6_2 := part FiveGLean.TS38211.Codebook8.tbl11 6 [7]

@[req "REQ-38211-6.3.1.5-799" "REQ-38211-6.3.1.5-807" "REQ-38211-6.3.1.5-800" "REQ-38211-6.3.1.5-801"]
def l11_7_0 := part FiveGLean.TS38211.Codebook8.tbl11 7 [1, 2]

@[req "REQ-38211-6.3.1.5-802" "REQ-38211-6.3.1.5-803" "REQ-38211-6.3.1.5-804" "REQ-38211-6.3.1.5-805"]
def l11_7_1 := part FiveGLean.TS38211.Codebook8.tbl11 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-806"]
def l11_7_2 := part FiveGLean.TS38211.Codebook8.tbl11 7 [7]

@[req "REQ-38211-6.3.1.5-808" "REQ-38211-6.3.1.5-816" "REQ-38211-6.3.1.5-809" "REQ-38211-6.3.1.5-810"]
def l11_8_0 := part FiveGLean.TS38211.Codebook8.tbl11 8 [1, 2]

@[req "REQ-38211-6.3.1.5-811" "REQ-38211-6.3.1.5-812" "REQ-38211-6.3.1.5-813" "REQ-38211-6.3.1.5-814"]
def l11_8_1 := part FiveGLean.TS38211.Codebook8.tbl11 8 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-815"]
def l11_8_2 := part FiveGLean.TS38211.Codebook8.tbl11 8 [7]

@[req "REQ-38211-6.3.1.5-817" "REQ-38211-6.3.1.5-825" "REQ-38211-6.3.1.5-818" "REQ-38211-6.3.1.5-819"]
def l11_9_0 := part FiveGLean.TS38211.Codebook8.tbl11 9 [1, 2]

@[req "REQ-38211-6.3.1.5-820" "REQ-38211-6.3.1.5-821" "REQ-38211-6.3.1.5-822" "REQ-38211-6.3.1.5-823"]
def l11_9_1 := part FiveGLean.TS38211.Codebook8.tbl11 9 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-824"]
def l11_9_2 := part FiveGLean.TS38211.Codebook8.tbl11 9 [7]

@[req "REQ-38211-6.3.1.5-826" "REQ-38211-6.3.1.5-834" "REQ-38211-6.3.1.5-827" "REQ-38211-6.3.1.5-828"]
def l11_10_0 := part FiveGLean.TS38211.Codebook8.tbl11 10 [1, 2]

@[req "REQ-38211-6.3.1.5-829" "REQ-38211-6.3.1.5-830" "REQ-38211-6.3.1.5-831" "REQ-38211-6.3.1.5-832"]
def l11_10_1 := part FiveGLean.TS38211.Codebook8.tbl11 10 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-833"]
def l11_10_2 := part FiveGLean.TS38211.Codebook8.tbl11 10 [7]

@[req "REQ-38211-6.3.1.5-835" "REQ-38211-6.3.1.5-843" "REQ-38211-6.3.1.5-836" "REQ-38211-6.3.1.5-837"]
def l11_11_0 := part FiveGLean.TS38211.Codebook8.tbl11 11 [1, 2]

@[req "REQ-38211-6.3.1.5-838" "REQ-38211-6.3.1.5-839" "REQ-38211-6.3.1.5-840" "REQ-38211-6.3.1.5-841"]
def l11_11_1 := part FiveGLean.TS38211.Codebook8.tbl11 11 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-842"]
def l11_11_2 := part FiveGLean.TS38211.Codebook8.tbl11 11 [7]

@[req "REQ-38211-6.3.1.5-844" "REQ-38211-6.3.1.5-852" "REQ-38211-6.3.1.5-845" "REQ-38211-6.3.1.5-846"]
def l11_12_0 := part FiveGLean.TS38211.Codebook8.tbl11 12 [1, 2]

@[req "REQ-38211-6.3.1.5-847" "REQ-38211-6.3.1.5-848" "REQ-38211-6.3.1.5-849" "REQ-38211-6.3.1.5-850"]
def l11_12_1 := part FiveGLean.TS38211.Codebook8.tbl11 12 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-851"]
def l11_12_2 := part FiveGLean.TS38211.Codebook8.tbl11 12 [7]

@[req "REQ-38211-6.3.1.5-853" "REQ-38211-6.3.1.5-861" "REQ-38211-6.3.1.5-854" "REQ-38211-6.3.1.5-855"]
def l11_13_0 := part FiveGLean.TS38211.Codebook8.tbl11 13 [1, 2]

@[req "REQ-38211-6.3.1.5-856" "REQ-38211-6.3.1.5-857" "REQ-38211-6.3.1.5-858" "REQ-38211-6.3.1.5-859"]
def l11_13_1 := part FiveGLean.TS38211.Codebook8.tbl11 13 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-860"]
def l11_13_2 := part FiveGLean.TS38211.Codebook8.tbl11 13 [7]

@[req "REQ-38211-6.3.1.5-862" "REQ-38211-6.3.1.5-869" "REQ-38211-6.3.1.5-863" "REQ-38211-6.3.1.5-864"]
def l11_14_0 := part FiveGLean.TS38211.Codebook8.tbl11 14 [1, 3]

@[req "REQ-38211-6.3.1.5-865" "REQ-38211-6.3.1.5-866" "REQ-38211-6.3.1.5-867" "REQ-38211-6.3.1.5-868"]
def l11_14_1 := part FiveGLean.TS38211.Codebook8.tbl11 14 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-870" "REQ-38211-6.3.1.5-877" "REQ-38211-6.3.1.5-871" "REQ-38211-6.3.1.5-872"]
def l11_15_0 := part FiveGLean.TS38211.Codebook8.tbl11 15 [1, 3]

@[req "REQ-38211-6.3.1.5-873" "REQ-38211-6.3.1.5-874" "REQ-38211-6.3.1.5-875" "REQ-38211-6.3.1.5-876"]
def l11_15_1 := part FiveGLean.TS38211.Codebook8.tbl11 15 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-878" "REQ-38211-6.3.1.5-886" "REQ-38211-6.3.1.5-879" "REQ-38211-6.3.1.5-880"]
def l11_16_0 := part FiveGLean.TS38211.Codebook8.tbl11 16 [1, 2]

@[req "REQ-38211-6.3.1.5-881" "REQ-38211-6.3.1.5-882" "REQ-38211-6.3.1.5-883" "REQ-38211-6.3.1.5-884"]
def l11_16_1 := part FiveGLean.TS38211.Codebook8.tbl11 16 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-885"]
def l11_16_2 := part FiveGLean.TS38211.Codebook8.tbl11 16 [7]

@[req "REQ-38211-6.3.1.5-887" "REQ-38211-6.3.1.5-895" "REQ-38211-6.3.1.5-888" "REQ-38211-6.3.1.5-889"]
def l11_17_0 := part FiveGLean.TS38211.Codebook8.tbl11 17 [1, 2]

@[req "REQ-38211-6.3.1.5-890" "REQ-38211-6.3.1.5-891" "REQ-38211-6.3.1.5-892" "REQ-38211-6.3.1.5-893"]
def l11_17_1 := part FiveGLean.TS38211.Codebook8.tbl11 17 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-894"]
def l11_17_2 := part FiveGLean.TS38211.Codebook8.tbl11 17 [7]

@[req "REQ-38211-6.3.1.5-896" "REQ-38211-6.3.1.5-904" "REQ-38211-6.3.1.5-897" "REQ-38211-6.3.1.5-898"]
def l11_18_0 := part FiveGLean.TS38211.Codebook8.tbl11 18 [1, 2]

@[req "REQ-38211-6.3.1.5-899" "REQ-38211-6.3.1.5-900" "REQ-38211-6.3.1.5-901" "REQ-38211-6.3.1.5-902"]
def l11_18_1 := part FiveGLean.TS38211.Codebook8.tbl11 18 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-903"]
def l11_18_2 := part FiveGLean.TS38211.Codebook8.tbl11 18 [7]

@[req "REQ-38211-6.3.1.5-905" "REQ-38211-6.3.1.5-913" "REQ-38211-6.3.1.5-906" "REQ-38211-6.3.1.5-907"]
def l11_19_0 := part FiveGLean.TS38211.Codebook8.tbl11 19 [1, 2]

@[req "REQ-38211-6.3.1.5-908" "REQ-38211-6.3.1.5-909" "REQ-38211-6.3.1.5-910" "REQ-38211-6.3.1.5-911"]
def l11_19_1 := part FiveGLean.TS38211.Codebook8.tbl11 19 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-912"]
def l11_19_2 := part FiveGLean.TS38211.Codebook8.tbl11 19 [7]

@[req "REQ-38211-6.3.1.5-914" "REQ-38211-6.3.1.5-922" "REQ-38211-6.3.1.5-915" "REQ-38211-6.3.1.5-916"]
def l11_20_0 := part FiveGLean.TS38211.Codebook8.tbl11 20 [1, 2]

@[req "REQ-38211-6.3.1.5-917" "REQ-38211-6.3.1.5-918" "REQ-38211-6.3.1.5-919" "REQ-38211-6.3.1.5-920"]
def l11_20_1 := part FiveGLean.TS38211.Codebook8.tbl11 20 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-921"]
def l11_20_2 := part FiveGLean.TS38211.Codebook8.tbl11 20 [7]

@[req "REQ-38211-6.3.1.5-923" "REQ-38211-6.3.1.5-931" "REQ-38211-6.3.1.5-924" "REQ-38211-6.3.1.5-925"]
def l11_21_0 := part FiveGLean.TS38211.Codebook8.tbl11 21 [1, 2]

@[req "REQ-38211-6.3.1.5-926" "REQ-38211-6.3.1.5-927" "REQ-38211-6.3.1.5-928" "REQ-38211-6.3.1.5-929"]
def l11_21_1 := part FiveGLean.TS38211.Codebook8.tbl11 21 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-930"]
def l11_21_2 := part FiveGLean.TS38211.Codebook8.tbl11 21 [7]

@[req "REQ-38211-6.3.1.5-932" "REQ-38211-6.3.1.5-940" "REQ-38211-6.3.1.5-933" "REQ-38211-6.3.1.5-934"]
def l11_22_0 := part FiveGLean.TS38211.Codebook8.tbl11 22 [1, 2]

@[req "REQ-38211-6.3.1.5-935" "REQ-38211-6.3.1.5-936" "REQ-38211-6.3.1.5-937" "REQ-38211-6.3.1.5-938"]
def l11_22_1 := part FiveGLean.TS38211.Codebook8.tbl11 22 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-939"]
def l11_22_2 := part FiveGLean.TS38211.Codebook8.tbl11 22 [7]

@[req "REQ-38211-6.3.1.5-941" "REQ-38211-6.3.1.5-949" "REQ-38211-6.3.1.5-942" "REQ-38211-6.3.1.5-943"]
def l11_23_0 := part FiveGLean.TS38211.Codebook8.tbl11 23 [1, 2]

@[req "REQ-38211-6.3.1.5-944" "REQ-38211-6.3.1.5-945" "REQ-38211-6.3.1.5-946" "REQ-38211-6.3.1.5-947"]
def l11_23_1 := part FiveGLean.TS38211.Codebook8.tbl11 23 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-948"]
def l11_23_2 := part FiveGLean.TS38211.Codebook8.tbl11 23 [7]

@[req "REQ-38211-6.3.1.5-953" "REQ-38211-6.3.1.5-961" "REQ-38211-6.3.1.5-954" "REQ-38211-6.3.1.5-955"]
def l12_0_0 := part FiveGLean.TS38211.Codebook8.tbl12 0 [1, 2]

@[req "REQ-38211-6.3.1.5-956" "REQ-38211-6.3.1.5-957" "REQ-38211-6.3.1.5-958" "REQ-38211-6.3.1.5-959"]
def l12_0_1 := part FiveGLean.TS38211.Codebook8.tbl12 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-960"]
def l12_0_2 := part FiveGLean.TS38211.Codebook8.tbl12 0 [7]

@[req "REQ-38211-6.3.1.5-962" "REQ-38211-6.3.1.5-970" "REQ-38211-6.3.1.5-963" "REQ-38211-6.3.1.5-964"]
def l12_1_0 := part FiveGLean.TS38211.Codebook8.tbl12 1 [1, 2]

@[req "REQ-38211-6.3.1.5-965" "REQ-38211-6.3.1.5-966" "REQ-38211-6.3.1.5-967" "REQ-38211-6.3.1.5-968"]
def l12_1_1 := part FiveGLean.TS38211.Codebook8.tbl12 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-969"]
def l12_1_2 := part FiveGLean.TS38211.Codebook8.tbl12 1 [7]

@[req "REQ-38211-6.3.1.5-971" "REQ-38211-6.3.1.5-978" "REQ-38211-6.3.1.5-972" "REQ-38211-6.3.1.5-973"]
def l12_2_0 := part FiveGLean.TS38211.Codebook8.tbl12 2 [1, 3]

@[req "REQ-38211-6.3.1.5-974" "REQ-38211-6.3.1.5-975" "REQ-38211-6.3.1.5-976" "REQ-38211-6.3.1.5-977"]
def l12_2_1 := part FiveGLean.TS38211.Codebook8.tbl12 2 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-979" "REQ-38211-6.3.1.5-986" "REQ-38211-6.3.1.5-980" "REQ-38211-6.3.1.5-981"]
def l12_3_0 := part FiveGLean.TS38211.Codebook8.tbl12 3 [1, 3]

@[req "REQ-38211-6.3.1.5-982" "REQ-38211-6.3.1.5-983" "REQ-38211-6.3.1.5-984" "REQ-38211-6.3.1.5-985"]
def l12_3_1 := part FiveGLean.TS38211.Codebook8.tbl12 3 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-987" "REQ-38211-6.3.1.5-995" "REQ-38211-6.3.1.5-988" "REQ-38211-6.3.1.5-989"]
def l12_4_0 := part FiveGLean.TS38211.Codebook8.tbl12 4 [1, 2]

@[req "REQ-38211-6.3.1.5-990" "REQ-38211-6.3.1.5-991" "REQ-38211-6.3.1.5-992" "REQ-38211-6.3.1.5-993"]
def l12_4_1 := part FiveGLean.TS38211.Codebook8.tbl12 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-994"]
def l12_4_2 := part FiveGLean.TS38211.Codebook8.tbl12 4 [7]

@[req "REQ-38211-6.3.1.5-996" "REQ-38211-6.3.1.5-1004" "REQ-38211-6.3.1.5-997" "REQ-38211-6.3.1.5-998"]
def l12_5_0 := part FiveGLean.TS38211.Codebook8.tbl12 5 [1, 2]

@[req "REQ-38211-6.3.1.5-999" "REQ-38211-6.3.1.5-1000" "REQ-38211-6.3.1.5-1001" "REQ-38211-6.3.1.5-1002"]
def l12_5_1 := part FiveGLean.TS38211.Codebook8.tbl12 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1003"]
def l12_5_2 := part FiveGLean.TS38211.Codebook8.tbl12 5 [7]

@[req "REQ-38211-6.3.1.5-1005" "REQ-38211-6.3.1.5-1013" "REQ-38211-6.3.1.5-1006" "REQ-38211-6.3.1.5-1007"]
def l12_6_0 := part FiveGLean.TS38211.Codebook8.tbl12 6 [1, 2]

@[req "REQ-38211-6.3.1.5-1008" "REQ-38211-6.3.1.5-1009" "REQ-38211-6.3.1.5-1010" "REQ-38211-6.3.1.5-1011"]
def l12_6_1 := part FiveGLean.TS38211.Codebook8.tbl12 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1012"]
def l12_6_2 := part FiveGLean.TS38211.Codebook8.tbl12 6 [7]

@[req "REQ-38211-6.3.1.5-1014" "REQ-38211-6.3.1.5-1022" "REQ-38211-6.3.1.5-1015" "REQ-38211-6.3.1.5-1016"]
def l12_7_0 := part FiveGLean.TS38211.Codebook8.tbl12 7 [1, 2]

@[req "REQ-38211-6.3.1.5-1017" "REQ-38211-6.3.1.5-1018" "REQ-38211-6.3.1.5-1019" "REQ-38211-6.3.1.5-1020"]
def l12_7_1 := part FiveGLean.TS38211.Codebook8.tbl12 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1021"]
def l12_7_2 := part FiveGLean.TS38211.Codebook8.tbl12 7 [7]

@[req "REQ-38211-6.3.1.5-1023" "REQ-38211-6.3.1.5-1031" "REQ-38211-6.3.1.5-1024" "REQ-38211-6.3.1.5-1025"]
def l12_8_0 := part FiveGLean.TS38211.Codebook8.tbl12 8 [1, 2]

@[req "REQ-38211-6.3.1.5-1026" "REQ-38211-6.3.1.5-1027" "REQ-38211-6.3.1.5-1028" "REQ-38211-6.3.1.5-1029"]
def l12_8_1 := part FiveGLean.TS38211.Codebook8.tbl12 8 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1030"]
def l12_8_2 := part FiveGLean.TS38211.Codebook8.tbl12 8 [7]

@[req "REQ-38211-6.3.1.5-1032" "REQ-38211-6.3.1.5-1040" "REQ-38211-6.3.1.5-1033" "REQ-38211-6.3.1.5-1034"]
def l12_9_0 := part FiveGLean.TS38211.Codebook8.tbl12 9 [1, 2]

@[req "REQ-38211-6.3.1.5-1035" "REQ-38211-6.3.1.5-1036" "REQ-38211-6.3.1.5-1037" "REQ-38211-6.3.1.5-1038"]
def l12_9_1 := part FiveGLean.TS38211.Codebook8.tbl12 9 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1039"]
def l12_9_2 := part FiveGLean.TS38211.Codebook8.tbl12 9 [7]

@[req "REQ-38211-6.3.1.5-1041" "REQ-38211-6.3.1.5-1049" "REQ-38211-6.3.1.5-1042" "REQ-38211-6.3.1.5-1043"]
def l12_10_0 := part FiveGLean.TS38211.Codebook8.tbl12 10 [1, 2]

@[req "REQ-38211-6.3.1.5-1044" "REQ-38211-6.3.1.5-1045" "REQ-38211-6.3.1.5-1046" "REQ-38211-6.3.1.5-1047"]
def l12_10_1 := part FiveGLean.TS38211.Codebook8.tbl12 10 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1048"]
def l12_10_2 := part FiveGLean.TS38211.Codebook8.tbl12 10 [7]

@[req "REQ-38211-6.3.1.5-1050" "REQ-38211-6.3.1.5-1058" "REQ-38211-6.3.1.5-1051" "REQ-38211-6.3.1.5-1052"]
def l12_11_0 := part FiveGLean.TS38211.Codebook8.tbl12 11 [1, 2]

@[req "REQ-38211-6.3.1.5-1053" "REQ-38211-6.3.1.5-1054" "REQ-38211-6.3.1.5-1055" "REQ-38211-6.3.1.5-1056"]
def l12_11_1 := part FiveGLean.TS38211.Codebook8.tbl12 11 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1057"]
def l12_11_2 := part FiveGLean.TS38211.Codebook8.tbl12 11 [7]

@[req "REQ-38211-6.3.1.5-1059" "REQ-38211-6.3.1.5-1067" "REQ-38211-6.3.1.5-1060" "REQ-38211-6.3.1.5-1061"]
def l12_12_0 := part FiveGLean.TS38211.Codebook8.tbl12 12 [1, 2]

@[req "REQ-38211-6.3.1.5-1062" "REQ-38211-6.3.1.5-1063" "REQ-38211-6.3.1.5-1064" "REQ-38211-6.3.1.5-1065"]
def l12_12_1 := part FiveGLean.TS38211.Codebook8.tbl12 12 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1066"]
def l12_12_2 := part FiveGLean.TS38211.Codebook8.tbl12 12 [7]

@[req "REQ-38211-6.3.1.5-1068" "REQ-38211-6.3.1.5-1076" "REQ-38211-6.3.1.5-1069" "REQ-38211-6.3.1.5-1070"]
def l12_13_0 := part FiveGLean.TS38211.Codebook8.tbl12 13 [1, 2]

@[req "REQ-38211-6.3.1.5-1071" "REQ-38211-6.3.1.5-1072" "REQ-38211-6.3.1.5-1073" "REQ-38211-6.3.1.5-1074"]
def l12_13_1 := part FiveGLean.TS38211.Codebook8.tbl12 13 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1075"]
def l12_13_2 := part FiveGLean.TS38211.Codebook8.tbl12 13 [7]

@[req "REQ-38211-6.3.1.5-1077" "REQ-38211-6.3.1.5-1084" "REQ-38211-6.3.1.5-1078" "REQ-38211-6.3.1.5-1079"]
def l12_14_0 := part FiveGLean.TS38211.Codebook8.tbl12 14 [1, 3]

@[req "REQ-38211-6.3.1.5-1080" "REQ-38211-6.3.1.5-1081" "REQ-38211-6.3.1.5-1082" "REQ-38211-6.3.1.5-1083"]
def l12_14_1 := part FiveGLean.TS38211.Codebook8.tbl12 14 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1085" "REQ-38211-6.3.1.5-1092" "REQ-38211-6.3.1.5-1086" "REQ-38211-6.3.1.5-1087"]
def l12_15_0 := part FiveGLean.TS38211.Codebook8.tbl12 15 [1, 3]

@[req "REQ-38211-6.3.1.5-1088" "REQ-38211-6.3.1.5-1089" "REQ-38211-6.3.1.5-1090" "REQ-38211-6.3.1.5-1091"]
def l12_15_1 := part FiveGLean.TS38211.Codebook8.tbl12 15 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1093" "REQ-38211-6.3.1.5-1101" "REQ-38211-6.3.1.5-1094" "REQ-38211-6.3.1.5-1095"]
def l12_16_0 := part FiveGLean.TS38211.Codebook8.tbl12 16 [1, 2]

@[req "REQ-38211-6.3.1.5-1096" "REQ-38211-6.3.1.5-1097" "REQ-38211-6.3.1.5-1098" "REQ-38211-6.3.1.5-1099"]
def l12_16_1 := part FiveGLean.TS38211.Codebook8.tbl12 16 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1100"]
def l12_16_2 := part FiveGLean.TS38211.Codebook8.tbl12 16 [7]

@[req "REQ-38211-6.3.1.5-1102" "REQ-38211-6.3.1.5-1110" "REQ-38211-6.3.1.5-1103" "REQ-38211-6.3.1.5-1104"]
def l12_17_0 := part FiveGLean.TS38211.Codebook8.tbl12 17 [1, 2]

@[req "REQ-38211-6.3.1.5-1105" "REQ-38211-6.3.1.5-1106" "REQ-38211-6.3.1.5-1107" "REQ-38211-6.3.1.5-1108"]
def l12_17_1 := part FiveGLean.TS38211.Codebook8.tbl12 17 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1109"]
def l12_17_2 := part FiveGLean.TS38211.Codebook8.tbl12 17 [7]

@[req "REQ-38211-6.3.1.5-1111" "REQ-38211-6.3.1.5-1119" "REQ-38211-6.3.1.5-1112" "REQ-38211-6.3.1.5-1113"]
def l12_18_0 := part FiveGLean.TS38211.Codebook8.tbl12 18 [1, 2]

@[req "REQ-38211-6.3.1.5-1114" "REQ-38211-6.3.1.5-1115" "REQ-38211-6.3.1.5-1116" "REQ-38211-6.3.1.5-1117"]
def l12_18_1 := part FiveGLean.TS38211.Codebook8.tbl12 18 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1118"]
def l12_18_2 := part FiveGLean.TS38211.Codebook8.tbl12 18 [7]

@[req "REQ-38211-6.3.1.5-1120" "REQ-38211-6.3.1.5-1128" "REQ-38211-6.3.1.5-1121" "REQ-38211-6.3.1.5-1122"]
def l12_19_0 := part FiveGLean.TS38211.Codebook8.tbl12 19 [1, 2]

@[req "REQ-38211-6.3.1.5-1123" "REQ-38211-6.3.1.5-1124" "REQ-38211-6.3.1.5-1125" "REQ-38211-6.3.1.5-1126"]
def l12_19_1 := part FiveGLean.TS38211.Codebook8.tbl12 19 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1127"]
def l12_19_2 := part FiveGLean.TS38211.Codebook8.tbl12 19 [7]

@[req "REQ-38211-6.3.1.5-1129" "REQ-38211-6.3.1.5-1137" "REQ-38211-6.3.1.5-1130" "REQ-38211-6.3.1.5-1131"]
def l12_20_0 := part FiveGLean.TS38211.Codebook8.tbl12 20 [1, 2]

@[req "REQ-38211-6.3.1.5-1132" "REQ-38211-6.3.1.5-1133" "REQ-38211-6.3.1.5-1134" "REQ-38211-6.3.1.5-1135"]
def l12_20_1 := part FiveGLean.TS38211.Codebook8.tbl12 20 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1136"]
def l12_20_2 := part FiveGLean.TS38211.Codebook8.tbl12 20 [7]

@[req "REQ-38211-6.3.1.5-1138" "REQ-38211-6.3.1.5-1146" "REQ-38211-6.3.1.5-1139" "REQ-38211-6.3.1.5-1140"]
def l12_21_0 := part FiveGLean.TS38211.Codebook8.tbl12 21 [1, 2]

@[req "REQ-38211-6.3.1.5-1141" "REQ-38211-6.3.1.5-1142" "REQ-38211-6.3.1.5-1143" "REQ-38211-6.3.1.5-1144"]
def l12_21_1 := part FiveGLean.TS38211.Codebook8.tbl12 21 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1145"]
def l12_21_2 := part FiveGLean.TS38211.Codebook8.tbl12 21 [7]

@[req "REQ-38211-6.3.1.5-1147" "REQ-38211-6.3.1.5-1155" "REQ-38211-6.3.1.5-1148" "REQ-38211-6.3.1.5-1149"]
def l12_22_0 := part FiveGLean.TS38211.Codebook8.tbl12 22 [1, 2]

@[req "REQ-38211-6.3.1.5-1150" "REQ-38211-6.3.1.5-1151" "REQ-38211-6.3.1.5-1152" "REQ-38211-6.3.1.5-1153"]
def l12_22_1 := part FiveGLean.TS38211.Codebook8.tbl12 22 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1154"]
def l12_22_2 := part FiveGLean.TS38211.Codebook8.tbl12 22 [7]

@[req "REQ-38211-6.3.1.5-1156" "REQ-38211-6.3.1.5-1164" "REQ-38211-6.3.1.5-1157" "REQ-38211-6.3.1.5-1158"]
def l12_23_0 := part FiveGLean.TS38211.Codebook8.tbl12 23 [1, 2]

@[req "REQ-38211-6.3.1.5-1159" "REQ-38211-6.3.1.5-1160" "REQ-38211-6.3.1.5-1161" "REQ-38211-6.3.1.5-1162"]
def l12_23_1 := part FiveGLean.TS38211.Codebook8.tbl12 23 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1163"]
def l12_23_2 := part FiveGLean.TS38211.Codebook8.tbl12 23 [7]

@[req "REQ-38211-6.3.1.5-1168" "REQ-38211-6.3.1.5-1176" "REQ-38211-6.3.1.5-1169" "REQ-38211-6.3.1.5-1170"]
def l13_0_0 := part FiveGLean.TS38211.Codebook8.tbl13 0 [1, 2]

@[req "REQ-38211-6.3.1.5-1171" "REQ-38211-6.3.1.5-1172" "REQ-38211-6.3.1.5-1173" "REQ-38211-6.3.1.5-1174"]
def l13_0_1 := part FiveGLean.TS38211.Codebook8.tbl13 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1175"]
def l13_0_2 := part FiveGLean.TS38211.Codebook8.tbl13 0 [7]

@[req "REQ-38211-6.3.1.5-1177" "REQ-38211-6.3.1.5-1185" "REQ-38211-6.3.1.5-1178" "REQ-38211-6.3.1.5-1179"]
def l13_1_0 := part FiveGLean.TS38211.Codebook8.tbl13 1 [1, 2]

@[req "REQ-38211-6.3.1.5-1180" "REQ-38211-6.3.1.5-1181" "REQ-38211-6.3.1.5-1182" "REQ-38211-6.3.1.5-1183"]
def l13_1_1 := part FiveGLean.TS38211.Codebook8.tbl13 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1184"]
def l13_1_2 := part FiveGLean.TS38211.Codebook8.tbl13 1 [7]

@[req "REQ-38211-6.3.1.5-1186" "REQ-38211-6.3.1.5-1194" "REQ-38211-6.3.1.5-1187" "REQ-38211-6.3.1.5-1188"]
def l13_2_0 := part FiveGLean.TS38211.Codebook8.tbl13 2 [1, 2]

@[req "REQ-38211-6.3.1.5-1189" "REQ-38211-6.3.1.5-1190" "REQ-38211-6.3.1.5-1191" "REQ-38211-6.3.1.5-1192"]
def l13_2_1 := part FiveGLean.TS38211.Codebook8.tbl13 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1193"]
def l13_2_2 := part FiveGLean.TS38211.Codebook8.tbl13 2 [7]

@[req "REQ-38211-6.3.1.5-1195" "REQ-38211-6.3.1.5-1203" "REQ-38211-6.3.1.5-1196" "REQ-38211-6.3.1.5-1197"]
def l13_3_0 := part FiveGLean.TS38211.Codebook8.tbl13 3 [1, 2]

@[req "REQ-38211-6.3.1.5-1198" "REQ-38211-6.3.1.5-1199" "REQ-38211-6.3.1.5-1200" "REQ-38211-6.3.1.5-1201"]
def l13_3_1 := part FiveGLean.TS38211.Codebook8.tbl13 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1202"]
def l13_3_2 := part FiveGLean.TS38211.Codebook8.tbl13 3 [7]

@[req "REQ-38211-6.3.1.5-1204" "REQ-38211-6.3.1.5-1212" "REQ-38211-6.3.1.5-1205" "REQ-38211-6.3.1.5-1206"]
def l13_4_0 := part FiveGLean.TS38211.Codebook8.tbl13 4 [1, 2]

@[req "REQ-38211-6.3.1.5-1207" "REQ-38211-6.3.1.5-1208" "REQ-38211-6.3.1.5-1209" "REQ-38211-6.3.1.5-1210"]
def l13_4_1 := part FiveGLean.TS38211.Codebook8.tbl13 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1211"]
def l13_4_2 := part FiveGLean.TS38211.Codebook8.tbl13 4 [7]

@[req "REQ-38211-6.3.1.5-1213" "REQ-38211-6.3.1.5-1221" "REQ-38211-6.3.1.5-1214" "REQ-38211-6.3.1.5-1215"]
def l13_5_0 := part FiveGLean.TS38211.Codebook8.tbl13 5 [1, 2]

@[req "REQ-38211-6.3.1.5-1216" "REQ-38211-6.3.1.5-1217" "REQ-38211-6.3.1.5-1218" "REQ-38211-6.3.1.5-1219"]
def l13_5_1 := part FiveGLean.TS38211.Codebook8.tbl13 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1220"]
def l13_5_2 := part FiveGLean.TS38211.Codebook8.tbl13 5 [7]

@[req "REQ-38211-6.3.1.5-1222" "REQ-38211-6.3.1.5-1230" "REQ-38211-6.3.1.5-1223" "REQ-38211-6.3.1.5-1224"]
def l13_6_0 := part FiveGLean.TS38211.Codebook8.tbl13 6 [1, 2]

@[req "REQ-38211-6.3.1.5-1225" "REQ-38211-6.3.1.5-1226" "REQ-38211-6.3.1.5-1227" "REQ-38211-6.3.1.5-1228"]
def l13_6_1 := part FiveGLean.TS38211.Codebook8.tbl13 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1229"]
def l13_6_2 := part FiveGLean.TS38211.Codebook8.tbl13 6 [7]

@[req "REQ-38211-6.3.1.5-1231" "REQ-38211-6.3.1.5-1239" "REQ-38211-6.3.1.5-1232" "REQ-38211-6.3.1.5-1233"]
def l13_7_0 := part FiveGLean.TS38211.Codebook8.tbl13 7 [1, 2]

@[req "REQ-38211-6.3.1.5-1234" "REQ-38211-6.3.1.5-1235" "REQ-38211-6.3.1.5-1236" "REQ-38211-6.3.1.5-1237"]
def l13_7_1 := part FiveGLean.TS38211.Codebook8.tbl13 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1238"]
def l13_7_2 := part FiveGLean.TS38211.Codebook8.tbl13 7 [7]

@[req "REQ-38211-6.3.1.5-1243" "REQ-38211-6.3.1.5-1251" "REQ-38211-6.3.1.5-1244" "REQ-38211-6.3.1.5-1245"]
def l14_0_0 := part FiveGLean.TS38211.Codebook8.tbl14 0 [1, 2]

@[req "REQ-38211-6.3.1.5-1246" "REQ-38211-6.3.1.5-1247" "REQ-38211-6.3.1.5-1248" "REQ-38211-6.3.1.5-1249"]
def l14_0_1 := part FiveGLean.TS38211.Codebook8.tbl14 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1250"]
def l14_0_2 := part FiveGLean.TS38211.Codebook8.tbl14 0 [7]

@[req "REQ-38211-6.3.1.5-1252" "REQ-38211-6.3.1.5-1260" "REQ-38211-6.3.1.5-1253" "REQ-38211-6.3.1.5-1254"]
def l14_1_0 := part FiveGLean.TS38211.Codebook8.tbl14 1 [1, 2]

@[req "REQ-38211-6.3.1.5-1255" "REQ-38211-6.3.1.5-1256" "REQ-38211-6.3.1.5-1257" "REQ-38211-6.3.1.5-1258"]
def l14_1_1 := part FiveGLean.TS38211.Codebook8.tbl14 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1259"]
def l14_1_2 := part FiveGLean.TS38211.Codebook8.tbl14 1 [7]

@[req "REQ-38211-6.3.1.5-1261" "REQ-38211-6.3.1.5-1269" "REQ-38211-6.3.1.5-1262" "REQ-38211-6.3.1.5-1263"]
def l14_2_0 := part FiveGLean.TS38211.Codebook8.tbl14 2 [1, 2]

@[req "REQ-38211-6.3.1.5-1264" "REQ-38211-6.3.1.5-1265" "REQ-38211-6.3.1.5-1266" "REQ-38211-6.3.1.5-1267"]
def l14_2_1 := part FiveGLean.TS38211.Codebook8.tbl14 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1268"]
def l14_2_2 := part FiveGLean.TS38211.Codebook8.tbl14 2 [7]

@[req "REQ-38211-6.3.1.5-1270" "REQ-38211-6.3.1.5-1278" "REQ-38211-6.3.1.5-1271" "REQ-38211-6.3.1.5-1272"]
def l14_3_0 := part FiveGLean.TS38211.Codebook8.tbl14 3 [1, 2]

@[req "REQ-38211-6.3.1.5-1273" "REQ-38211-6.3.1.5-1274" "REQ-38211-6.3.1.5-1275" "REQ-38211-6.3.1.5-1276"]
def l14_3_1 := part FiveGLean.TS38211.Codebook8.tbl14 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1277"]
def l14_3_2 := part FiveGLean.TS38211.Codebook8.tbl14 3 [7]

@[req "REQ-38211-6.3.1.5-1279" "REQ-38211-6.3.1.5-1287" "REQ-38211-6.3.1.5-1280" "REQ-38211-6.3.1.5-1281"]
def l14_4_0 := part FiveGLean.TS38211.Codebook8.tbl14 4 [1, 2]

@[req "REQ-38211-6.3.1.5-1282" "REQ-38211-6.3.1.5-1283" "REQ-38211-6.3.1.5-1284" "REQ-38211-6.3.1.5-1285"]
def l14_4_1 := part FiveGLean.TS38211.Codebook8.tbl14 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1286"]
def l14_4_2 := part FiveGLean.TS38211.Codebook8.tbl14 4 [7]

@[req "REQ-38211-6.3.1.5-1288" "REQ-38211-6.3.1.5-1296" "REQ-38211-6.3.1.5-1289" "REQ-38211-6.3.1.5-1290"]
def l14_5_0 := part FiveGLean.TS38211.Codebook8.tbl14 5 [1, 2]

@[req "REQ-38211-6.3.1.5-1291" "REQ-38211-6.3.1.5-1292" "REQ-38211-6.3.1.5-1293" "REQ-38211-6.3.1.5-1294"]
def l14_5_1 := part FiveGLean.TS38211.Codebook8.tbl14 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1295"]
def l14_5_2 := part FiveGLean.TS38211.Codebook8.tbl14 5 [7]

@[req "REQ-38211-6.3.1.5-1297" "REQ-38211-6.3.1.5-1305" "REQ-38211-6.3.1.5-1298" "REQ-38211-6.3.1.5-1299"]
def l14_6_0 := part FiveGLean.TS38211.Codebook8.tbl14 6 [1, 2]

@[req "REQ-38211-6.3.1.5-1300" "REQ-38211-6.3.1.5-1301" "REQ-38211-6.3.1.5-1302" "REQ-38211-6.3.1.5-1303"]
def l14_6_1 := part FiveGLean.TS38211.Codebook8.tbl14 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1304"]
def l14_6_2 := part FiveGLean.TS38211.Codebook8.tbl14 6 [7]

@[req "REQ-38211-6.3.1.5-1306" "REQ-38211-6.3.1.5-1314" "REQ-38211-6.3.1.5-1307" "REQ-38211-6.3.1.5-1308"]
def l14_7_0 := part FiveGLean.TS38211.Codebook8.tbl14 7 [1, 2]

@[req "REQ-38211-6.3.1.5-1309" "REQ-38211-6.3.1.5-1310" "REQ-38211-6.3.1.5-1311" "REQ-38211-6.3.1.5-1312"]
def l14_7_1 := part FiveGLean.TS38211.Codebook8.tbl14 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1313"]
def l14_7_2 := part FiveGLean.TS38211.Codebook8.tbl14 7 [7]

@[req "REQ-38211-6.3.1.5-1318" "REQ-38211-6.3.1.5-1326" "REQ-38211-6.3.1.5-1319" "REQ-38211-6.3.1.5-1320"]
def l15_0_0 := part FiveGLean.TS38211.Codebook8.tbl15 0 [1, 2]

@[req "REQ-38211-6.3.1.5-1321" "REQ-38211-6.3.1.5-1322" "REQ-38211-6.3.1.5-1323" "REQ-38211-6.3.1.5-1324"]
def l15_0_1 := part FiveGLean.TS38211.Codebook8.tbl15 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1325"]
def l15_0_2 := part FiveGLean.TS38211.Codebook8.tbl15 0 [7]

@[req "REQ-38211-6.3.1.5-1327" "REQ-38211-6.3.1.5-1335" "REQ-38211-6.3.1.5-1328" "REQ-38211-6.3.1.5-1329"]
def l15_1_0 := part FiveGLean.TS38211.Codebook8.tbl15 1 [1, 2]

@[req "REQ-38211-6.3.1.5-1330" "REQ-38211-6.3.1.5-1331" "REQ-38211-6.3.1.5-1332" "REQ-38211-6.3.1.5-1333"]
def l15_1_1 := part FiveGLean.TS38211.Codebook8.tbl15 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1334"]
def l15_1_2 := part FiveGLean.TS38211.Codebook8.tbl15 1 [7]

@[req "REQ-38211-6.3.1.5-1336" "REQ-38211-6.3.1.5-1344" "REQ-38211-6.3.1.5-1337" "REQ-38211-6.3.1.5-1338"]
def l15_2_0 := part FiveGLean.TS38211.Codebook8.tbl15 2 [1, 2]

@[req "REQ-38211-6.3.1.5-1339" "REQ-38211-6.3.1.5-1340" "REQ-38211-6.3.1.5-1341" "REQ-38211-6.3.1.5-1342"]
def l15_2_1 := part FiveGLean.TS38211.Codebook8.tbl15 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1343"]
def l15_2_2 := part FiveGLean.TS38211.Codebook8.tbl15 2 [7]

@[req "REQ-38211-6.3.1.5-1345" "REQ-38211-6.3.1.5-1353" "REQ-38211-6.3.1.5-1346" "REQ-38211-6.3.1.5-1347"]
def l15_3_0 := part FiveGLean.TS38211.Codebook8.tbl15 3 [1, 2]

@[req "REQ-38211-6.3.1.5-1348" "REQ-38211-6.3.1.5-1349" "REQ-38211-6.3.1.5-1350" "REQ-38211-6.3.1.5-1351"]
def l15_3_1 := part FiveGLean.TS38211.Codebook8.tbl15 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1352"]
def l15_3_2 := part FiveGLean.TS38211.Codebook8.tbl15 3 [7]

@[req "REQ-38211-6.3.1.5-1357" "REQ-38211-6.3.1.5-1365" "REQ-38211-6.3.1.5-1358" "REQ-38211-6.3.1.5-1359"]
def l16_0_0 := part FiveGLean.TS38211.Codebook8.tbl16 0 [1, 2]

@[req "REQ-38211-6.3.1.5-1360" "REQ-38211-6.3.1.5-1361" "REQ-38211-6.3.1.5-1362" "REQ-38211-6.3.1.5-1363"]
def l16_0_1 := part FiveGLean.TS38211.Codebook8.tbl16 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1364"]
def l16_0_2 := part FiveGLean.TS38211.Codebook8.tbl16 0 [7]

@[req "REQ-38211-6.3.1.5-1366" "REQ-38211-6.3.1.5-1374" "REQ-38211-6.3.1.5-1367" "REQ-38211-6.3.1.5-1368"]
def l16_1_0 := part FiveGLean.TS38211.Codebook8.tbl16 1 [1, 2]

@[req "REQ-38211-6.3.1.5-1369" "REQ-38211-6.3.1.5-1370" "REQ-38211-6.3.1.5-1371" "REQ-38211-6.3.1.5-1372"]
def l16_1_1 := part FiveGLean.TS38211.Codebook8.tbl16 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1373"]
def l16_1_2 := part FiveGLean.TS38211.Codebook8.tbl16 1 [7]

@[req "REQ-38211-6.3.1.5-1375" "REQ-38211-6.3.1.5-1383" "REQ-38211-6.3.1.5-1376" "REQ-38211-6.3.1.5-1377"]
def l16_2_0 := part FiveGLean.TS38211.Codebook8.tbl16 2 [1, 2]

@[req "REQ-38211-6.3.1.5-1378" "REQ-38211-6.3.1.5-1379" "REQ-38211-6.3.1.5-1380" "REQ-38211-6.3.1.5-1381"]
def l16_2_1 := part FiveGLean.TS38211.Codebook8.tbl16 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1382"]
def l16_2_2 := part FiveGLean.TS38211.Codebook8.tbl16 2 [7]

@[req "REQ-38211-6.3.1.5-1384" "REQ-38211-6.3.1.5-1392" "REQ-38211-6.3.1.5-1385" "REQ-38211-6.3.1.5-1386"]
def l16_3_0 := part FiveGLean.TS38211.Codebook8.tbl16 3 [1, 2]

@[req "REQ-38211-6.3.1.5-1387" "REQ-38211-6.3.1.5-1388" "REQ-38211-6.3.1.5-1389" "REQ-38211-6.3.1.5-1390"]
def l16_3_1 := part FiveGLean.TS38211.Codebook8.tbl16 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1391"]
def l16_3_2 := part FiveGLean.TS38211.Codebook8.tbl16 3 [7]

@[req "REQ-38211-6.3.1.5-1397" "REQ-38211-6.3.1.5-1398"]
def l17_0_0 := part FiveGLean.TS38211.Codebook8.tbl17 0 []

@[req "REQ-38211-6.3.1.5-1399" "REQ-38211-6.3.1.5-1404" "REQ-38211-6.3.1.5-1400" "REQ-38211-6.3.1.5-1401"]
def l17_1_0 := part FiveGLean.TS38211.Codebook8.tbl17 1 [4, 5]

@[req "REQ-38211-6.3.1.5-1402" "REQ-38211-6.3.1.5-1403"]
def l17_1_1 := part FiveGLean.TS38211.Codebook8.tbl17 1 [6, 7]

@[req "REQ-38211-6.3.1.5-1405" "REQ-38211-6.3.1.5-1410" "REQ-38211-6.3.1.5-1406" "REQ-38211-6.3.1.5-1407"]
def l17_2_0 := part FiveGLean.TS38211.Codebook8.tbl17 2 [4, 5]

@[req "REQ-38211-6.3.1.5-1408" "REQ-38211-6.3.1.5-1409"]
def l17_2_1 := part FiveGLean.TS38211.Codebook8.tbl17 2 [6, 7]

@[req "REQ-38211-6.3.1.5-1411" "REQ-38211-6.3.1.5-1416" "REQ-38211-6.3.1.5-1412" "REQ-38211-6.3.1.5-1413"]
def l17_3_0 := part FiveGLean.TS38211.Codebook8.tbl17 3 [4, 5]

@[req "REQ-38211-6.3.1.5-1414" "REQ-38211-6.3.1.5-1415"]
def l17_3_1 := part FiveGLean.TS38211.Codebook8.tbl17 3 [6, 7]

@[req "REQ-38211-6.3.1.5-1417" "REQ-38211-6.3.1.5-1422" "REQ-38211-6.3.1.5-1418" "REQ-38211-6.3.1.5-1419"]
def l17_4_0 := part FiveGLean.TS38211.Codebook8.tbl17 4 [1, 3]

@[req "REQ-38211-6.3.1.5-1420" "REQ-38211-6.3.1.5-1421"]
def l17_4_1 := part FiveGLean.TS38211.Codebook8.tbl17 4 [5, 7]

@[req "REQ-38211-6.3.1.5-1423" "REQ-38211-6.3.1.5-1430" "REQ-38211-6.3.1.5-1424" "REQ-38211-6.3.1.5-1425"]
def l17_5_0 := part FiveGLean.TS38211.Codebook8.tbl17 5 [1, 3]

@[req "REQ-38211-6.3.1.5-1426" "REQ-38211-6.3.1.5-1427" "REQ-38211-6.3.1.5-1428" "REQ-38211-6.3.1.5-1429"]
def l17_5_1 := part FiveGLean.TS38211.Codebook8.tbl17 5 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1431" "REQ-38211-6.3.1.5-1436" "REQ-38211-6.3.1.5-1432" "REQ-38211-6.3.1.5-1433"]
def l17_6_0 := part FiveGLean.TS38211.Codebook8.tbl17 6 [1, 3]

@[req "REQ-38211-6.3.1.5-1434" "REQ-38211-6.3.1.5-1435"]
def l17_6_1 := part FiveGLean.TS38211.Codebook8.tbl17 6 [4, 6]

@[req "REQ-38211-6.3.1.5-1437" "REQ-38211-6.3.1.5-1444" "REQ-38211-6.3.1.5-1438" "REQ-38211-6.3.1.5-1439"]
def l17_7_0 := part FiveGLean.TS38211.Codebook8.tbl17 7 [1, 3]

@[req "REQ-38211-6.3.1.5-1440" "REQ-38211-6.3.1.5-1441" "REQ-38211-6.3.1.5-1442" "REQ-38211-6.3.1.5-1443"]
def l17_7_1 := part FiveGLean.TS38211.Codebook8.tbl17 7 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1445" "REQ-38211-6.3.1.5-1450" "REQ-38211-6.3.1.5-1446" "REQ-38211-6.3.1.5-1447"]
def l17_8_0 := part FiveGLean.TS38211.Codebook8.tbl17 8 [2, 3]

@[req "REQ-38211-6.3.1.5-1448" "REQ-38211-6.3.1.5-1449"]
def l17_8_1 := part FiveGLean.TS38211.Codebook8.tbl17 8 [6, 7]

@[req "REQ-38211-6.3.1.5-1451" "REQ-38211-6.3.1.5-1458" "REQ-38211-6.3.1.5-1452" "REQ-38211-6.3.1.5-1453"]
def l17_9_0 := part FiveGLean.TS38211.Codebook8.tbl17 9 [2, 3]

@[req "REQ-38211-6.3.1.5-1454" "REQ-38211-6.3.1.5-1455" "REQ-38211-6.3.1.5-1456" "REQ-38211-6.3.1.5-1457"]
def l17_9_1 := part FiveGLean.TS38211.Codebook8.tbl17 9 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1459" "REQ-38211-6.3.1.5-1464" "REQ-38211-6.3.1.5-1460" "REQ-38211-6.3.1.5-1461"]
def l17_10_0 := part FiveGLean.TS38211.Codebook8.tbl17 10 [2, 3]

@[req "REQ-38211-6.3.1.5-1462" "REQ-38211-6.3.1.5-1463"]
def l17_10_1 := part FiveGLean.TS38211.Codebook8.tbl17 10 [4, 5]

@[req "REQ-38211-6.3.1.5-1465" "REQ-38211-6.3.1.5-1472" "REQ-38211-6.3.1.5-1466" "REQ-38211-6.3.1.5-1467"]
def l17_11_0 := part FiveGLean.TS38211.Codebook8.tbl17 11 [2, 3]

@[req "REQ-38211-6.3.1.5-1468" "REQ-38211-6.3.1.5-1469" "REQ-38211-6.3.1.5-1470" "REQ-38211-6.3.1.5-1471"]
def l17_11_1 := part FiveGLean.TS38211.Codebook8.tbl17 11 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1473" "REQ-38211-6.3.1.5-1478" "REQ-38211-6.3.1.5-1474" "REQ-38211-6.3.1.5-1475"]
def l17_12_0 := part FiveGLean.TS38211.Codebook8.tbl17 12 [1, 2]

@[req "REQ-38211-6.3.1.5-1476" "REQ-38211-6.3.1.5-1477"]
def l17_12_1 := part FiveGLean.TS38211.Codebook8.tbl17 12 [5, 6]

@[req "REQ-38211-6.3.1.5-1479" "REQ-38211-6.3.1.5-1486" "REQ-38211-6.3.1.5-1480" "REQ-38211-6.3.1.5-1481"]
def l17_13_0 := part FiveGLean.TS38211.Codebook8.tbl17 13 [1, 2]

@[req "REQ-38211-6.3.1.5-1482" "REQ-38211-6.3.1.5-1483" "REQ-38211-6.3.1.5-1484" "REQ-38211-6.3.1.5-1485"]
def l17_13_1 := part FiveGLean.TS38211.Codebook8.tbl17 13 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1487" "REQ-38211-6.3.1.5-1492" "REQ-38211-6.3.1.5-1488" "REQ-38211-6.3.1.5-1489"]
def l17_14_0 := part FiveGLean.TS38211.Codebook8.tbl17 14 [1, 2]

@[req "REQ-38211-6.3.1.5-1490" "REQ-38211-6.3.1.5-1491"]
def l17_14_1 := part FiveGLean.TS38211.Codebook8.tbl17 14 [4, 7]

@[req "REQ-38211-6.3.1.5-1493" "REQ-38211-6.3.1.5-1500" "REQ-38211-6.3.1.5-1494" "REQ-38211-6.3.1.5-1495"]
def l17_15_0 := part FiveGLean.TS38211.Codebook8.tbl17 15 [1, 2]

@[req "REQ-38211-6.3.1.5-1496" "REQ-38211-6.3.1.5-1497" "REQ-38211-6.3.1.5-1498" "REQ-38211-6.3.1.5-1499"]
def l17_15_1 := part FiveGLean.TS38211.Codebook8.tbl17 15 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1504" "REQ-38211-6.3.1.5-1509" "REQ-38211-6.3.1.5-1505" "REQ-38211-6.3.1.5-1506"]
def l18_0_0 := part FiveGLean.TS38211.Codebook8.tbl18 0 [4, 5]

@[req "REQ-38211-6.3.1.5-1507" "REQ-38211-6.3.1.5-1508"]
def l18_0_1 := part FiveGLean.TS38211.Codebook8.tbl18 0 [6, 7]

@[req "REQ-38211-6.3.1.5-1510" "REQ-38211-6.3.1.5-1515" "REQ-38211-6.3.1.5-1511" "REQ-38211-6.3.1.5-1512"]
def l18_1_0 := part FiveGLean.TS38211.Codebook8.tbl18 1 [4, 5]

@[req "REQ-38211-6.3.1.5-1513" "REQ-38211-6.3.1.5-1514"]
def l18_1_1 := part FiveGLean.TS38211.Codebook8.tbl18 1 [6, 7]

@[req "REQ-38211-6.3.1.5-1516" "REQ-38211-6.3.1.5-1521" "REQ-38211-6.3.1.5-1517" "REQ-38211-6.3.1.5-1518"]
def l18_2_0 := part FiveGLean.TS38211.Codebook8.tbl18 2 [2, 3]

@[req "REQ-38211-6.3.1.5-1519" "REQ-38211-6.3.1.5-1520"]
def l18_2_1 := part FiveGLean.TS38211.Codebook8.tbl18 2 [4, 5]

@[req "REQ-38211-6.3.1.5-1522" "REQ-38211-6.3.1.5-1529" "REQ-38211-6.3.1.5-1523" "REQ-38211-6.3.1.5-1524"]
def l18_3_0 := part FiveGLean.TS38211.Codebook8.tbl18 3 [2, 3]

@[req "REQ-38211-6.3.1.5-1525" "REQ-38211-6.3.1.5-1526" "REQ-38211-6.3.1.5-1527" "REQ-38211-6.3.1.5-1528"]
def l18_3_1 := part FiveGLean.TS38211.Codebook8.tbl18 3 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1530" "REQ-38211-6.3.1.5-1535" "REQ-38211-6.3.1.5-1531" "REQ-38211-6.3.1.5-1532"]
def l18_4_0 := part FiveGLean.TS38211.Codebook8.tbl18 4 [1, 3]

@[req "REQ-38211-6.3.1.5-1533" "REQ-38211-6.3.1.5-1534"]
def l18_4_1 := part FiveGLean.TS38211.Codebook8.tbl18 4 [4, 6]

@[req "REQ-38211-6.3.1.5-1536" "REQ-38211-6.3.1.5-1543" "REQ-38211-6.3.1.5-1537" "REQ-38211-6.3.1.5-1538"]
def l18_5_0 := part FiveGLean.TS38211.Codebook8.tbl18 5 [1, 3]

@[req "REQ-38211-6.3.1.5-1539" "REQ-38211-6.3.1.5-1540" "REQ-38211-6.3.1.5-1541" "REQ-38211-6.3.1.5-1542"]
def l18_5_1 := part FiveGLean.TS38211.Codebook8.tbl18 5 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1544" "REQ-38211-6.3.1.5-1549" "REQ-38211-6.3.1.5-1545" "REQ-38211-6.3.1.5-1546"]
def l18_6_0 := part FiveGLean.TS38211.Codebook8.tbl18 6 [1, 2]

@[req "REQ-38211-6.3.1.5-1547" "REQ-38211-6.3.1.5-1548"]
def l18_6_1 := part FiveGLean.TS38211.Codebook8.tbl18 6 [4, 7]

@[req "REQ-38211-6.3.1.5-1550" "REQ-38211-6.3.1.5-1557" "REQ-38211-6.3.1.5-1551" "REQ-38211-6.3.1.5-1552"]
def l18_7_0 := part FiveGLean.TS38211.Codebook8.tbl18 7 [1, 2]

@[req "REQ-38211-6.3.1.5-1553" "REQ-38211-6.3.1.5-1554" "REQ-38211-6.3.1.5-1555" "REQ-38211-6.3.1.5-1556"]
def l18_7_1 := part FiveGLean.TS38211.Codebook8.tbl18 7 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1558" "REQ-38211-6.3.1.5-1565" "REQ-38211-6.3.1.5-1559" "REQ-38211-6.3.1.5-1560"]
def l18_8_0 := part FiveGLean.TS38211.Codebook8.tbl18 8 [1, 3]

@[req "REQ-38211-6.3.1.5-1561" "REQ-38211-6.3.1.5-1562" "REQ-38211-6.3.1.5-1563" "REQ-38211-6.3.1.5-1564"]
def l18_8_1 := part FiveGLean.TS38211.Codebook8.tbl18 8 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1566" "REQ-38211-6.3.1.5-1573" "REQ-38211-6.3.1.5-1567" "REQ-38211-6.3.1.5-1568"]
def l18_9_0 := part FiveGLean.TS38211.Codebook8.tbl18 9 [1, 3]

@[req "REQ-38211-6.3.1.5-1569" "REQ-38211-6.3.1.5-1570" "REQ-38211-6.3.1.5-1571" "REQ-38211-6.3.1.5-1572"]
def l18_9_1 := part FiveGLean.TS38211.Codebook8.tbl18 9 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1574" "REQ-38211-6.3.1.5-1581" "REQ-38211-6.3.1.5-1575" "REQ-38211-6.3.1.5-1576"]
def l18_10_0 := part FiveGLean.TS38211.Codebook8.tbl18 10 [1, 2]

@[req "REQ-38211-6.3.1.5-1577" "REQ-38211-6.3.1.5-1578" "REQ-38211-6.3.1.5-1579" "REQ-38211-6.3.1.5-1580"]
def l18_10_1 := part FiveGLean.TS38211.Codebook8.tbl18 10 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-1582" "REQ-38211-6.3.1.5-1590" "REQ-38211-6.3.1.5-1583" "REQ-38211-6.3.1.5-1584"]
def l18_11_0 := part FiveGLean.TS38211.Codebook8.tbl18 11 [1, 2]

@[req "REQ-38211-6.3.1.5-1585" "REQ-38211-6.3.1.5-1586" "REQ-38211-6.3.1.5-1587" "REQ-38211-6.3.1.5-1588"]
def l18_11_1 := part FiveGLean.TS38211.Codebook8.tbl18 11 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1589"]
def l18_11_2 := part FiveGLean.TS38211.Codebook8.tbl18 11 [7]

@[req "REQ-38211-6.3.1.5-1591" "REQ-38211-6.3.1.5-1598" "REQ-38211-6.3.1.5-1592" "REQ-38211-6.3.1.5-1593"]
def l18_12_0 := part FiveGLean.TS38211.Codebook8.tbl18 12 [1, 3]

@[req "REQ-38211-6.3.1.5-1594" "REQ-38211-6.3.1.5-1595" "REQ-38211-6.3.1.5-1596" "REQ-38211-6.3.1.5-1597"]
def l18_12_1 := part FiveGLean.TS38211.Codebook8.tbl18 12 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1599" "REQ-38211-6.3.1.5-1606" "REQ-38211-6.3.1.5-1600" "REQ-38211-6.3.1.5-1601"]
def l18_13_0 := part FiveGLean.TS38211.Codebook8.tbl18 13 [1, 3]

@[req "REQ-38211-6.3.1.5-1602" "REQ-38211-6.3.1.5-1603" "REQ-38211-6.3.1.5-1604" "REQ-38211-6.3.1.5-1605"]
def l18_13_1 := part FiveGLean.TS38211.Codebook8.tbl18 13 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1607" "REQ-38211-6.3.1.5-1614" "REQ-38211-6.3.1.5-1608" "REQ-38211-6.3.1.5-1609"]
def l18_14_0 := part FiveGLean.TS38211.Codebook8.tbl18 14 [1, 2]

@[req "REQ-38211-6.3.1.5-1610" "REQ-38211-6.3.1.5-1611" "REQ-38211-6.3.1.5-1612" "REQ-38211-6.3.1.5-1613"]
def l18_14_1 := part FiveGLean.TS38211.Codebook8.tbl18 14 [3, 4, 5, 7]

@[req "REQ-38211-6.3.1.5-1615" "REQ-38211-6.3.1.5-1623" "REQ-38211-6.3.1.5-1616" "REQ-38211-6.3.1.5-1617"]
def l18_15_0 := part FiveGLean.TS38211.Codebook8.tbl18 15 [1, 2]

@[req "REQ-38211-6.3.1.5-1618" "REQ-38211-6.3.1.5-1619" "REQ-38211-6.3.1.5-1620" "REQ-38211-6.3.1.5-1621"]
def l18_15_1 := part FiveGLean.TS38211.Codebook8.tbl18 15 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1622"]
def l18_15_2 := part FiveGLean.TS38211.Codebook8.tbl18 15 [7]

@[req "REQ-38211-6.3.1.5-1624" "REQ-38211-6.3.1.5-1631" "REQ-38211-6.3.1.5-1625" "REQ-38211-6.3.1.5-1626"]
def l18_16_0 := part FiveGLean.TS38211.Codebook8.tbl18 16 [2, 3]

@[req "REQ-38211-6.3.1.5-1627" "REQ-38211-6.3.1.5-1628" "REQ-38211-6.3.1.5-1629" "REQ-38211-6.3.1.5-1630"]
def l18_16_1 := part FiveGLean.TS38211.Codebook8.tbl18 16 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1632" "REQ-38211-6.3.1.5-1639" "REQ-38211-6.3.1.5-1633" "REQ-38211-6.3.1.5-1634"]
def l18_17_0 := part FiveGLean.TS38211.Codebook8.tbl18 17 [2, 3]

@[req "REQ-38211-6.3.1.5-1635" "REQ-38211-6.3.1.5-1636" "REQ-38211-6.3.1.5-1637" "REQ-38211-6.3.1.5-1638"]
def l18_17_1 := part FiveGLean.TS38211.Codebook8.tbl18 17 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1640" "REQ-38211-6.3.1.5-1647" "REQ-38211-6.3.1.5-1641" "REQ-38211-6.3.1.5-1642"]
def l18_18_0 := part FiveGLean.TS38211.Codebook8.tbl18 18 [2, 3]

@[req "REQ-38211-6.3.1.5-1643" "REQ-38211-6.3.1.5-1644" "REQ-38211-6.3.1.5-1645" "REQ-38211-6.3.1.5-1646"]
def l18_18_1 := part FiveGLean.TS38211.Codebook8.tbl18 18 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1648" "REQ-38211-6.3.1.5-1655" "REQ-38211-6.3.1.5-1649" "REQ-38211-6.3.1.5-1650"]
def l18_19_0 := part FiveGLean.TS38211.Codebook8.tbl18 19 [2, 3]

@[req "REQ-38211-6.3.1.5-1651" "REQ-38211-6.3.1.5-1652" "REQ-38211-6.3.1.5-1653" "REQ-38211-6.3.1.5-1654"]
def l18_19_1 := part FiveGLean.TS38211.Codebook8.tbl18 19 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1656" "REQ-38211-6.3.1.5-1663" "REQ-38211-6.3.1.5-1657" "REQ-38211-6.3.1.5-1658"]
def l18_20_0 := part FiveGLean.TS38211.Codebook8.tbl18 20 [1, 2]

@[req "REQ-38211-6.3.1.5-1659" "REQ-38211-6.3.1.5-1660" "REQ-38211-6.3.1.5-1661" "REQ-38211-6.3.1.5-1662"]
def l18_20_1 := part FiveGLean.TS38211.Codebook8.tbl18 20 [3, 4, 6, 7]

@[req "REQ-38211-6.3.1.5-1664" "REQ-38211-6.3.1.5-1672" "REQ-38211-6.3.1.5-1665" "REQ-38211-6.3.1.5-1666"]
def l18_21_0 := part FiveGLean.TS38211.Codebook8.tbl18 21 [1, 2]

@[req "REQ-38211-6.3.1.5-1667" "REQ-38211-6.3.1.5-1668" "REQ-38211-6.3.1.5-1669" "REQ-38211-6.3.1.5-1670"]
def l18_21_1 := part FiveGLean.TS38211.Codebook8.tbl18 21 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1671"]
def l18_21_2 := part FiveGLean.TS38211.Codebook8.tbl18 21 [7]

@[req "REQ-38211-6.3.1.5-1673" "REQ-38211-6.3.1.5-1680" "REQ-38211-6.3.1.5-1674" "REQ-38211-6.3.1.5-1675"]
def l18_22_0 := part FiveGLean.TS38211.Codebook8.tbl18 22 [1, 2]

@[req "REQ-38211-6.3.1.5-1676" "REQ-38211-6.3.1.5-1677" "REQ-38211-6.3.1.5-1678" "REQ-38211-6.3.1.5-1679"]
def l18_22_1 := part FiveGLean.TS38211.Codebook8.tbl18 22 [3, 4, 6, 7]

@[req "REQ-38211-6.3.1.5-1681" "REQ-38211-6.3.1.5-1689" "REQ-38211-6.3.1.5-1682" "REQ-38211-6.3.1.5-1683"]
def l18_23_0 := part FiveGLean.TS38211.Codebook8.tbl18 23 [1, 2]

@[req "REQ-38211-6.3.1.5-1684" "REQ-38211-6.3.1.5-1685" "REQ-38211-6.3.1.5-1686" "REQ-38211-6.3.1.5-1687"]
def l18_23_1 := part FiveGLean.TS38211.Codebook8.tbl18 23 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1688"]
def l18_23_2 := part FiveGLean.TS38211.Codebook8.tbl18 23 [7]

@[req "REQ-38211-6.3.1.5-1690" "REQ-38211-6.3.1.5-1697" "REQ-38211-6.3.1.5-1691" "REQ-38211-6.3.1.5-1692"]
def l18_24_0 := part FiveGLean.TS38211.Codebook8.tbl18 24 [1, 2]

@[req "REQ-38211-6.3.1.5-1693" "REQ-38211-6.3.1.5-1694" "REQ-38211-6.3.1.5-1695" "REQ-38211-6.3.1.5-1696"]
def l18_24_1 := part FiveGLean.TS38211.Codebook8.tbl18 24 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1698" "REQ-38211-6.3.1.5-1705" "REQ-38211-6.3.1.5-1699" "REQ-38211-6.3.1.5-1700"]
def l18_25_0 := part FiveGLean.TS38211.Codebook8.tbl18 25 [1, 2]

@[req "REQ-38211-6.3.1.5-1701" "REQ-38211-6.3.1.5-1702" "REQ-38211-6.3.1.5-1703" "REQ-38211-6.3.1.5-1704"]
def l18_25_1 := part FiveGLean.TS38211.Codebook8.tbl18 25 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1706" "REQ-38211-6.3.1.5-1713" "REQ-38211-6.3.1.5-1707" "REQ-38211-6.3.1.5-1708"]
def l18_26_0 := part FiveGLean.TS38211.Codebook8.tbl18 26 [1, 2]

@[req "REQ-38211-6.3.1.5-1709" "REQ-38211-6.3.1.5-1710" "REQ-38211-6.3.1.5-1711" "REQ-38211-6.3.1.5-1712"]
def l18_26_1 := part FiveGLean.TS38211.Codebook8.tbl18 26 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1714" "REQ-38211-6.3.1.5-1722" "REQ-38211-6.3.1.5-1715" "REQ-38211-6.3.1.5-1716"]
def l18_27_0 := part FiveGLean.TS38211.Codebook8.tbl18 27 [1, 2]

@[req "REQ-38211-6.3.1.5-1717" "REQ-38211-6.3.1.5-1718" "REQ-38211-6.3.1.5-1719" "REQ-38211-6.3.1.5-1720"]
def l18_27_1 := part FiveGLean.TS38211.Codebook8.tbl18 27 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1721"]
def l18_27_2 := part FiveGLean.TS38211.Codebook8.tbl18 27 [7]

@[req "REQ-38211-6.3.1.5-1723" "REQ-38211-6.3.1.5-1730" "REQ-38211-6.3.1.5-1724" "REQ-38211-6.3.1.5-1725"]
def l18_28_0 := part FiveGLean.TS38211.Codebook8.tbl18 28 [1, 2]

@[req "REQ-38211-6.3.1.5-1726" "REQ-38211-6.3.1.5-1727" "REQ-38211-6.3.1.5-1728" "REQ-38211-6.3.1.5-1729"]
def l18_28_1 := part FiveGLean.TS38211.Codebook8.tbl18 28 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1731" "REQ-38211-6.3.1.5-1739" "REQ-38211-6.3.1.5-1732" "REQ-38211-6.3.1.5-1733"]
def l18_29_0 := part FiveGLean.TS38211.Codebook8.tbl18 29 [1, 2]

@[req "REQ-38211-6.3.1.5-1734" "REQ-38211-6.3.1.5-1735" "REQ-38211-6.3.1.5-1736" "REQ-38211-6.3.1.5-1737"]
def l18_29_1 := part FiveGLean.TS38211.Codebook8.tbl18 29 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1738"]
def l18_29_2 := part FiveGLean.TS38211.Codebook8.tbl18 29 [7]

@[req "REQ-38211-6.3.1.5-1740" "REQ-38211-6.3.1.5-1747" "REQ-38211-6.3.1.5-1741" "REQ-38211-6.3.1.5-1742"]
def l18_30_0 := part FiveGLean.TS38211.Codebook8.tbl18 30 [1, 2]

@[req "REQ-38211-6.3.1.5-1743" "REQ-38211-6.3.1.5-1744" "REQ-38211-6.3.1.5-1745" "REQ-38211-6.3.1.5-1746"]
def l18_30_1 := part FiveGLean.TS38211.Codebook8.tbl18 30 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1748" "REQ-38211-6.3.1.5-1755" "REQ-38211-6.3.1.5-1749" "REQ-38211-6.3.1.5-1750"]
def l18_31_0 := part FiveGLean.TS38211.Codebook8.tbl18 31 [1, 2]

@[req "REQ-38211-6.3.1.5-1751" "REQ-38211-6.3.1.5-1752" "REQ-38211-6.3.1.5-1753" "REQ-38211-6.3.1.5-1754"]
def l18_31_1 := part FiveGLean.TS38211.Codebook8.tbl18 31 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1759" "REQ-38211-6.3.1.5-1766" "REQ-38211-6.3.1.5-1760" "REQ-38211-6.3.1.5-1761"]
def l19_0_0 := part FiveGLean.TS38211.Codebook8.tbl19 0 [2, 3]

@[req "REQ-38211-6.3.1.5-1762" "REQ-38211-6.3.1.5-1763" "REQ-38211-6.3.1.5-1764" "REQ-38211-6.3.1.5-1765"]
def l19_0_1 := part FiveGLean.TS38211.Codebook8.tbl19 0 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1767" "REQ-38211-6.3.1.5-1774" "REQ-38211-6.3.1.5-1768" "REQ-38211-6.3.1.5-1769"]
def l19_1_0 := part FiveGLean.TS38211.Codebook8.tbl19 1 [2, 3]

@[req "REQ-38211-6.3.1.5-1770" "REQ-38211-6.3.1.5-1771" "REQ-38211-6.3.1.5-1772" "REQ-38211-6.3.1.5-1773"]
def l19_1_1 := part FiveGLean.TS38211.Codebook8.tbl19 1 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1775" "REQ-38211-6.3.1.5-1782" "REQ-38211-6.3.1.5-1776" "REQ-38211-6.3.1.5-1777"]
def l19_2_0 := part FiveGLean.TS38211.Codebook8.tbl19 2 [1, 3]

@[req "REQ-38211-6.3.1.5-1778" "REQ-38211-6.3.1.5-1779" "REQ-38211-6.3.1.5-1780" "REQ-38211-6.3.1.5-1781"]
def l19_2_1 := part FiveGLean.TS38211.Codebook8.tbl19 2 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1783" "REQ-38211-6.3.1.5-1790" "REQ-38211-6.3.1.5-1784" "REQ-38211-6.3.1.5-1785"]
def l19_3_0 := part FiveGLean.TS38211.Codebook8.tbl19 3 [1, 3]

@[req "REQ-38211-6.3.1.5-1786" "REQ-38211-6.3.1.5-1787" "REQ-38211-6.3.1.5-1788" "REQ-38211-6.3.1.5-1789"]
def l19_3_1 := part FiveGLean.TS38211.Codebook8.tbl19 3 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1791" "REQ-38211-6.3.1.5-1798" "REQ-38211-6.3.1.5-1792" "REQ-38211-6.3.1.5-1793"]
def l19_4_0 := part FiveGLean.TS38211.Codebook8.tbl19 4 [1, 2]

@[req "REQ-38211-6.3.1.5-1794" "REQ-38211-6.3.1.5-1795" "REQ-38211-6.3.1.5-1796" "REQ-38211-6.3.1.5-1797"]
def l19_4_1 := part FiveGLean.TS38211.Codebook8.tbl19 4 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1799" "REQ-38211-6.3.1.5-1806" "REQ-38211-6.3.1.5-1800" "REQ-38211-6.3.1.5-1801"]
def l19_5_0 := part FiveGLean.TS38211.Codebook8.tbl19 5 [1, 2]

@[req "REQ-38211-6.3.1.5-1802" "REQ-38211-6.3.1.5-1803" "REQ-38211-6.3.1.5-1804" "REQ-38211-6.3.1.5-1805"]
def l19_5_1 := part FiveGLean.TS38211.Codebook8.tbl19 5 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1807" "REQ-38211-6.3.1.5-1815" "REQ-38211-6.3.1.5-1808" "REQ-38211-6.3.1.5-1809"]
def l19_6_0 := part FiveGLean.TS38211.Codebook8.tbl19 6 [1, 2]

@[req "REQ-38211-6.3.1.5-1810" "REQ-38211-6.3.1.5-1811" "REQ-38211-6.3.1.5-1812" "REQ-38211-6.3.1.5-1813"]
def l19_6_1 := part FiveGLean.TS38211.Codebook8.tbl19 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1814"]
def l19_6_2 := part FiveGLean.TS38211.Codebook8.tbl19 6 [7]

@[req "REQ-38211-6.3.1.5-1816" "REQ-38211-6.3.1.5-1824" "REQ-38211-6.3.1.5-1817" "REQ-38211-6.3.1.5-1818"]
def l19_7_0 := part FiveGLean.TS38211.Codebook8.tbl19 7 [1, 2]

@[req "REQ-38211-6.3.1.5-1819" "REQ-38211-6.3.1.5-1820" "REQ-38211-6.3.1.5-1821" "REQ-38211-6.3.1.5-1822"]
def l19_7_1 := part FiveGLean.TS38211.Codebook8.tbl19 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1823"]
def l19_7_2 := part FiveGLean.TS38211.Codebook8.tbl19 7 [7]

@[req "REQ-38211-6.3.1.5-1825" "REQ-38211-6.3.1.5-1832" "REQ-38211-6.3.1.5-1826" "REQ-38211-6.3.1.5-1827"]
def l19_8_0 := part FiveGLean.TS38211.Codebook8.tbl19 8 [1, 3]

@[req "REQ-38211-6.3.1.5-1828" "REQ-38211-6.3.1.5-1829" "REQ-38211-6.3.1.5-1830" "REQ-38211-6.3.1.5-1831"]
def l19_8_1 := part FiveGLean.TS38211.Codebook8.tbl19 8 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1833" "REQ-38211-6.3.1.5-1840" "REQ-38211-6.3.1.5-1834" "REQ-38211-6.3.1.5-1835"]
def l19_9_0 := part FiveGLean.TS38211.Codebook8.tbl19 9 [1, 3]

@[req "REQ-38211-6.3.1.5-1836" "REQ-38211-6.3.1.5-1837" "REQ-38211-6.3.1.5-1838" "REQ-38211-6.3.1.5-1839"]
def l19_9_1 := part FiveGLean.TS38211.Codebook8.tbl19 9 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1841" "REQ-38211-6.3.1.5-1849" "REQ-38211-6.3.1.5-1842" "REQ-38211-6.3.1.5-1843"]
def l19_10_0 := part FiveGLean.TS38211.Codebook8.tbl19 10 [1, 2]

@[req "REQ-38211-6.3.1.5-1844" "REQ-38211-6.3.1.5-1845" "REQ-38211-6.3.1.5-1846" "REQ-38211-6.3.1.5-1847"]
def l19_10_1 := part FiveGLean.TS38211.Codebook8.tbl19 10 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1848"]
def l19_10_2 := part FiveGLean.TS38211.Codebook8.tbl19 10 [7]

@[req "REQ-38211-6.3.1.5-1850" "REQ-38211-6.3.1.5-1858" "REQ-38211-6.3.1.5-1851" "REQ-38211-6.3.1.5-1852"]
def l19_11_0 := part FiveGLean.TS38211.Codebook8.tbl19 11 [1, 2]

@[req "REQ-38211-6.3.1.5-1853" "REQ-38211-6.3.1.5-1854" "REQ-38211-6.3.1.5-1855" "REQ-38211-6.3.1.5-1856"]
def l19_11_1 := part FiveGLean.TS38211.Codebook8.tbl19 11 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1857"]
def l19_11_2 := part FiveGLean.TS38211.Codebook8.tbl19 11 [7]

@[req "REQ-38211-6.3.1.5-1859" "REQ-38211-6.3.1.5-1866" "REQ-38211-6.3.1.5-1860" "REQ-38211-6.3.1.5-1861"]
def l19_12_0 := part FiveGLean.TS38211.Codebook8.tbl19 12 [2, 3]

@[req "REQ-38211-6.3.1.5-1862" "REQ-38211-6.3.1.5-1863" "REQ-38211-6.3.1.5-1864" "REQ-38211-6.3.1.5-1865"]
def l19_12_1 := part FiveGLean.TS38211.Codebook8.tbl19 12 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1867" "REQ-38211-6.3.1.5-1874" "REQ-38211-6.3.1.5-1868" "REQ-38211-6.3.1.5-1869"]
def l19_13_0 := part FiveGLean.TS38211.Codebook8.tbl19 13 [2, 3]

@[req "REQ-38211-6.3.1.5-1870" "REQ-38211-6.3.1.5-1871" "REQ-38211-6.3.1.5-1872" "REQ-38211-6.3.1.5-1873"]
def l19_13_1 := part FiveGLean.TS38211.Codebook8.tbl19 13 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1875" "REQ-38211-6.3.1.5-1883" "REQ-38211-6.3.1.5-1876" "REQ-38211-6.3.1.5-1877"]
def l19_14_0 := part FiveGLean.TS38211.Codebook8.tbl19 14 [1, 2]

@[req "REQ-38211-6.3.1.5-1878" "REQ-38211-6.3.1.5-1879" "REQ-38211-6.3.1.5-1880" "REQ-38211-6.3.1.5-1881"]
def l19_14_1 := part FiveGLean.TS38211.Codebook8.tbl19 14 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1882"]
def l19_14_2 := part FiveGLean.TS38211.Codebook8.tbl19 14 [7]

@[req "REQ-38211-6.3.1.5-1884" "REQ-38211-6.3.1.5-1892" "REQ-38211-6.3.1.5-1885" "REQ-38211-6.3.1.5-1886"]
def l19_15_0 := part FiveGLean.TS38211.Codebook8.tbl19 15 [1, 2]

@[req "REQ-38211-6.3.1.5-1887" "REQ-38211-6.3.1.5-1888" "REQ-38211-6.3.1.5-1889" "REQ-38211-6.3.1.5-1890"]
def l19_15_1 := part FiveGLean.TS38211.Codebook8.tbl19 15 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1891"]
def l19_15_2 := part FiveGLean.TS38211.Codebook8.tbl19 15 [7]

@[req "REQ-38211-6.3.1.5-1893" "REQ-38211-6.3.1.5-1901" "REQ-38211-6.3.1.5-1894" "REQ-38211-6.3.1.5-1895"]
def l19_16_0 := part FiveGLean.TS38211.Codebook8.tbl19 16 [1, 2]

@[req "REQ-38211-6.3.1.5-1896" "REQ-38211-6.3.1.5-1897" "REQ-38211-6.3.1.5-1898" "REQ-38211-6.3.1.5-1899"]
def l19_16_1 := part FiveGLean.TS38211.Codebook8.tbl19 16 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1900"]
def l19_16_2 := part FiveGLean.TS38211.Codebook8.tbl19 16 [7]

@[req "REQ-38211-6.3.1.5-1902" "REQ-38211-6.3.1.5-1910" "REQ-38211-6.3.1.5-1903" "REQ-38211-6.3.1.5-1904"]
def l19_17_0 := part FiveGLean.TS38211.Codebook8.tbl19 17 [1, 2]

@[req "REQ-38211-6.3.1.5-1905" "REQ-38211-6.3.1.5-1906" "REQ-38211-6.3.1.5-1907" "REQ-38211-6.3.1.5-1908"]
def l19_17_1 := part FiveGLean.TS38211.Codebook8.tbl19 17 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1909"]
def l19_17_2 := part FiveGLean.TS38211.Codebook8.tbl19 17 [7]

@[req "REQ-38211-6.3.1.5-1911" "REQ-38211-6.3.1.5-1919" "REQ-38211-6.3.1.5-1912" "REQ-38211-6.3.1.5-1913"]
def l19_18_0 := part FiveGLean.TS38211.Codebook8.tbl19 18 [1, 2]

@[req "REQ-38211-6.3.1.5-1914" "REQ-38211-6.3.1.5-1915" "REQ-38211-6.3.1.5-1916" "REQ-38211-6.3.1.5-1917"]
def l19_18_1 := part FiveGLean.TS38211.Codebook8.tbl19 18 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1918"]
def l19_18_2 := part FiveGLean.TS38211.Codebook8.tbl19 18 [7]

@[req "REQ-38211-6.3.1.5-1920" "REQ-38211-6.3.1.5-1928" "REQ-38211-6.3.1.5-1921" "REQ-38211-6.3.1.5-1922"]
def l19_19_0 := part FiveGLean.TS38211.Codebook8.tbl19 19 [1, 2]

@[req "REQ-38211-6.3.1.5-1923" "REQ-38211-6.3.1.5-1924" "REQ-38211-6.3.1.5-1925" "REQ-38211-6.3.1.5-1926"]
def l19_19_1 := part FiveGLean.TS38211.Codebook8.tbl19 19 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1927"]
def l19_19_2 := part FiveGLean.TS38211.Codebook8.tbl19 19 [7]

@[req "REQ-38211-6.3.1.5-1929" "REQ-38211-6.3.1.5-1937" "REQ-38211-6.3.1.5-1930" "REQ-38211-6.3.1.5-1931"]
def l19_20_0 := part FiveGLean.TS38211.Codebook8.tbl19 20 [1, 2]

@[req "REQ-38211-6.3.1.5-1932" "REQ-38211-6.3.1.5-1933" "REQ-38211-6.3.1.5-1934" "REQ-38211-6.3.1.5-1935"]
def l19_20_1 := part FiveGLean.TS38211.Codebook8.tbl19 20 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1936"]
def l19_20_2 := part FiveGLean.TS38211.Codebook8.tbl19 20 [7]

@[req "REQ-38211-6.3.1.5-1938" "REQ-38211-6.3.1.5-1946" "REQ-38211-6.3.1.5-1939" "REQ-38211-6.3.1.5-1940"]
def l19_21_0 := part FiveGLean.TS38211.Codebook8.tbl19 21 [1, 2]

@[req "REQ-38211-6.3.1.5-1941" "REQ-38211-6.3.1.5-1942" "REQ-38211-6.3.1.5-1943" "REQ-38211-6.3.1.5-1944"]
def l19_21_1 := part FiveGLean.TS38211.Codebook8.tbl19 21 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-1945"]
def l19_21_2 := part FiveGLean.TS38211.Codebook8.tbl19 21 [7]

@[req "REQ-38211-6.3.1.5-1947" "REQ-38211-6.3.1.5-1954" "REQ-38211-6.3.1.5-1948" "REQ-38211-6.3.1.5-1949"]
def l19_22_0 := part FiveGLean.TS38211.Codebook8.tbl19 22 [1, 2]

@[req "REQ-38211-6.3.1.5-1950" "REQ-38211-6.3.1.5-1951" "REQ-38211-6.3.1.5-1952" "REQ-38211-6.3.1.5-1953"]
def l19_22_1 := part FiveGLean.TS38211.Codebook8.tbl19 22 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1955" "REQ-38211-6.3.1.5-1962" "REQ-38211-6.3.1.5-1956" "REQ-38211-6.3.1.5-1957"]
def l19_23_0 := part FiveGLean.TS38211.Codebook8.tbl19 23 [1, 2]

@[req "REQ-38211-6.3.1.5-1958" "REQ-38211-6.3.1.5-1959" "REQ-38211-6.3.1.5-1960" "REQ-38211-6.3.1.5-1961"]
def l19_23_1 := part FiveGLean.TS38211.Codebook8.tbl19 23 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1966" "REQ-38211-6.3.1.5-1973" "REQ-38211-6.3.1.5-1967" "REQ-38211-6.3.1.5-1968"]
def l20_0_0 := part FiveGLean.TS38211.Codebook8.tbl20 0 [2, 3]

@[req "REQ-38211-6.3.1.5-1969" "REQ-38211-6.3.1.5-1970" "REQ-38211-6.3.1.5-1971" "REQ-38211-6.3.1.5-1972"]
def l20_0_1 := part FiveGLean.TS38211.Codebook8.tbl20 0 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1974" "REQ-38211-6.3.1.5-1981" "REQ-38211-6.3.1.5-1975" "REQ-38211-6.3.1.5-1976"]
def l20_1_0 := part FiveGLean.TS38211.Codebook8.tbl20 1 [2, 3]

@[req "REQ-38211-6.3.1.5-1977" "REQ-38211-6.3.1.5-1978" "REQ-38211-6.3.1.5-1979" "REQ-38211-6.3.1.5-1980"]
def l20_1_1 := part FiveGLean.TS38211.Codebook8.tbl20 1 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1982" "REQ-38211-6.3.1.5-1989" "REQ-38211-6.3.1.5-1983" "REQ-38211-6.3.1.5-1984"]
def l20_2_0 := part FiveGLean.TS38211.Codebook8.tbl20 2 [1, 3]

@[req "REQ-38211-6.3.1.5-1985" "REQ-38211-6.3.1.5-1986" "REQ-38211-6.3.1.5-1987" "REQ-38211-6.3.1.5-1988"]
def l20_2_1 := part FiveGLean.TS38211.Codebook8.tbl20 2 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1990" "REQ-38211-6.3.1.5-1997" "REQ-38211-6.3.1.5-1991" "REQ-38211-6.3.1.5-1992"]
def l20_3_0 := part FiveGLean.TS38211.Codebook8.tbl20 3 [1, 3]

@[req "REQ-38211-6.3.1.5-1993" "REQ-38211-6.3.1.5-1994" "REQ-38211-6.3.1.5-1995" "REQ-38211-6.3.1.5-1996"]
def l20_3_1 := part FiveGLean.TS38211.Codebook8.tbl20 3 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-1998" "REQ-38211-6.3.1.5-2005" "REQ-38211-6.3.1.5-1999" "REQ-38211-6.3.1.5-2000"]
def l20_4_0 := part FiveGLean.TS38211.Codebook8.tbl20 4 [1, 2]

@[req "REQ-38211-6.3.1.5-2001" "REQ-38211-6.3.1.5-2002" "REQ-38211-6.3.1.5-2003" "REQ-38211-6.3.1.5-2004"]
def l20_4_1 := part FiveGLean.TS38211.Codebook8.tbl20 4 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2006" "REQ-38211-6.3.1.5-2013" "REQ-38211-6.3.1.5-2007" "REQ-38211-6.3.1.5-2008"]
def l20_5_0 := part FiveGLean.TS38211.Codebook8.tbl20 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2009" "REQ-38211-6.3.1.5-2010" "REQ-38211-6.3.1.5-2011" "REQ-38211-6.3.1.5-2012"]
def l20_5_1 := part FiveGLean.TS38211.Codebook8.tbl20 5 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2014" "REQ-38211-6.3.1.5-2022" "REQ-38211-6.3.1.5-2015" "REQ-38211-6.3.1.5-2016"]
def l20_6_0 := part FiveGLean.TS38211.Codebook8.tbl20 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2017" "REQ-38211-6.3.1.5-2018" "REQ-38211-6.3.1.5-2019" "REQ-38211-6.3.1.5-2020"]
def l20_6_1 := part FiveGLean.TS38211.Codebook8.tbl20 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2021"]
def l20_6_2 := part FiveGLean.TS38211.Codebook8.tbl20 6 [7]

@[req "REQ-38211-6.3.1.5-2023" "REQ-38211-6.3.1.5-2031" "REQ-38211-6.3.1.5-2024" "REQ-38211-6.3.1.5-2025"]
def l20_7_0 := part FiveGLean.TS38211.Codebook8.tbl20 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2026" "REQ-38211-6.3.1.5-2027" "REQ-38211-6.3.1.5-2028" "REQ-38211-6.3.1.5-2029"]
def l20_7_1 := part FiveGLean.TS38211.Codebook8.tbl20 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2030"]
def l20_7_2 := part FiveGLean.TS38211.Codebook8.tbl20 7 [7]

@[req "REQ-38211-6.3.1.5-2032" "REQ-38211-6.3.1.5-2039" "REQ-38211-6.3.1.5-2033" "REQ-38211-6.3.1.5-2034"]
def l20_8_0 := part FiveGLean.TS38211.Codebook8.tbl20 8 [1, 3]

@[req "REQ-38211-6.3.1.5-2035" "REQ-38211-6.3.1.5-2036" "REQ-38211-6.3.1.5-2037" "REQ-38211-6.3.1.5-2038"]
def l20_8_1 := part FiveGLean.TS38211.Codebook8.tbl20 8 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2040" "REQ-38211-6.3.1.5-2047" "REQ-38211-6.3.1.5-2041" "REQ-38211-6.3.1.5-2042"]
def l20_9_0 := part FiveGLean.TS38211.Codebook8.tbl20 9 [1, 3]

@[req "REQ-38211-6.3.1.5-2043" "REQ-38211-6.3.1.5-2044" "REQ-38211-6.3.1.5-2045" "REQ-38211-6.3.1.5-2046"]
def l20_9_1 := part FiveGLean.TS38211.Codebook8.tbl20 9 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2048" "REQ-38211-6.3.1.5-2056" "REQ-38211-6.3.1.5-2049" "REQ-38211-6.3.1.5-2050"]
def l20_10_0 := part FiveGLean.TS38211.Codebook8.tbl20 10 [1, 2]

@[req "REQ-38211-6.3.1.5-2051" "REQ-38211-6.3.1.5-2052" "REQ-38211-6.3.1.5-2053" "REQ-38211-6.3.1.5-2054"]
def l20_10_1 := part FiveGLean.TS38211.Codebook8.tbl20 10 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2055"]
def l20_10_2 := part FiveGLean.TS38211.Codebook8.tbl20 10 [7]

@[req "REQ-38211-6.3.1.5-2057" "REQ-38211-6.3.1.5-2065" "REQ-38211-6.3.1.5-2058" "REQ-38211-6.3.1.5-2059"]
def l20_11_0 := part FiveGLean.TS38211.Codebook8.tbl20 11 [1, 2]

@[req "REQ-38211-6.3.1.5-2060" "REQ-38211-6.3.1.5-2061" "REQ-38211-6.3.1.5-2062" "REQ-38211-6.3.1.5-2063"]
def l20_11_1 := part FiveGLean.TS38211.Codebook8.tbl20 11 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2064"]
def l20_11_2 := part FiveGLean.TS38211.Codebook8.tbl20 11 [7]

@[req "REQ-38211-6.3.1.5-2066" "REQ-38211-6.3.1.5-2073" "REQ-38211-6.3.1.5-2067" "REQ-38211-6.3.1.5-2068"]
def l20_12_0 := part FiveGLean.TS38211.Codebook8.tbl20 12 [2, 3]

@[req "REQ-38211-6.3.1.5-2069" "REQ-38211-6.3.1.5-2070" "REQ-38211-6.3.1.5-2071" "REQ-38211-6.3.1.5-2072"]
def l20_12_1 := part FiveGLean.TS38211.Codebook8.tbl20 12 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2074" "REQ-38211-6.3.1.5-2081" "REQ-38211-6.3.1.5-2075" "REQ-38211-6.3.1.5-2076"]
def l20_13_0 := part FiveGLean.TS38211.Codebook8.tbl20 13 [2, 3]

@[req "REQ-38211-6.3.1.5-2077" "REQ-38211-6.3.1.5-2078" "REQ-38211-6.3.1.5-2079" "REQ-38211-6.3.1.5-2080"]
def l20_13_1 := part FiveGLean.TS38211.Codebook8.tbl20 13 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2082" "REQ-38211-6.3.1.5-2090" "REQ-38211-6.3.1.5-2083" "REQ-38211-6.3.1.5-2084"]
def l20_14_0 := part FiveGLean.TS38211.Codebook8.tbl20 14 [1, 2]

@[req "REQ-38211-6.3.1.5-2085" "REQ-38211-6.3.1.5-2086" "REQ-38211-6.3.1.5-2087" "REQ-38211-6.3.1.5-2088"]
def l20_14_1 := part FiveGLean.TS38211.Codebook8.tbl20 14 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2089"]
def l20_14_2 := part FiveGLean.TS38211.Codebook8.tbl20 14 [7]

@[req "REQ-38211-6.3.1.5-2091" "REQ-38211-6.3.1.5-2099" "REQ-38211-6.3.1.5-2092" "REQ-38211-6.3.1.5-2093"]
def l20_15_0 := part FiveGLean.TS38211.Codebook8.tbl20 15 [1, 2]

@[req "REQ-38211-6.3.1.5-2094" "REQ-38211-6.3.1.5-2095" "REQ-38211-6.3.1.5-2096" "REQ-38211-6.3.1.5-2097"]
def l20_15_1 := part FiveGLean.TS38211.Codebook8.tbl20 15 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2098"]
def l20_15_2 := part FiveGLean.TS38211.Codebook8.tbl20 15 [7]

@[req "REQ-38211-6.3.1.5-2100" "REQ-38211-6.3.1.5-2108" "REQ-38211-6.3.1.5-2101" "REQ-38211-6.3.1.5-2102"]
def l20_16_0 := part FiveGLean.TS38211.Codebook8.tbl20 16 [1, 2]

@[req "REQ-38211-6.3.1.5-2103" "REQ-38211-6.3.1.5-2104" "REQ-38211-6.3.1.5-2105" "REQ-38211-6.3.1.5-2106"]
def l20_16_1 := part FiveGLean.TS38211.Codebook8.tbl20 16 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2107"]
def l20_16_2 := part FiveGLean.TS38211.Codebook8.tbl20 16 [7]

@[req "REQ-38211-6.3.1.5-2109" "REQ-38211-6.3.1.5-2117" "REQ-38211-6.3.1.5-2110" "REQ-38211-6.3.1.5-2111"]
def l20_17_0 := part FiveGLean.TS38211.Codebook8.tbl20 17 [1, 2]

@[req "REQ-38211-6.3.1.5-2112" "REQ-38211-6.3.1.5-2113" "REQ-38211-6.3.1.5-2114" "REQ-38211-6.3.1.5-2115"]
def l20_17_1 := part FiveGLean.TS38211.Codebook8.tbl20 17 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2116"]
def l20_17_2 := part FiveGLean.TS38211.Codebook8.tbl20 17 [7]

@[req "REQ-38211-6.3.1.5-2118" "REQ-38211-6.3.1.5-2126" "REQ-38211-6.3.1.5-2119" "REQ-38211-6.3.1.5-2120"]
def l20_18_0 := part FiveGLean.TS38211.Codebook8.tbl20 18 [1, 2]

@[req "REQ-38211-6.3.1.5-2121" "REQ-38211-6.3.1.5-2122" "REQ-38211-6.3.1.5-2123" "REQ-38211-6.3.1.5-2124"]
def l20_18_1 := part FiveGLean.TS38211.Codebook8.tbl20 18 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2125"]
def l20_18_2 := part FiveGLean.TS38211.Codebook8.tbl20 18 [7]

@[req "REQ-38211-6.3.1.5-2127" "REQ-38211-6.3.1.5-2135" "REQ-38211-6.3.1.5-2128" "REQ-38211-6.3.1.5-2129"]
def l20_19_0 := part FiveGLean.TS38211.Codebook8.tbl20 19 [1, 2]

@[req "REQ-38211-6.3.1.5-2130" "REQ-38211-6.3.1.5-2131" "REQ-38211-6.3.1.5-2132" "REQ-38211-6.3.1.5-2133"]
def l20_19_1 := part FiveGLean.TS38211.Codebook8.tbl20 19 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2134"]
def l20_19_2 := part FiveGLean.TS38211.Codebook8.tbl20 19 [7]

@[req "REQ-38211-6.3.1.5-2136" "REQ-38211-6.3.1.5-2144" "REQ-38211-6.3.1.5-2137" "REQ-38211-6.3.1.5-2138"]
def l20_20_0 := part FiveGLean.TS38211.Codebook8.tbl20 20 [1, 2]

@[req "REQ-38211-6.3.1.5-2139" "REQ-38211-6.3.1.5-2140" "REQ-38211-6.3.1.5-2141" "REQ-38211-6.3.1.5-2142"]
def l20_20_1 := part FiveGLean.TS38211.Codebook8.tbl20 20 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2143"]
def l20_20_2 := part FiveGLean.TS38211.Codebook8.tbl20 20 [7]

@[req "REQ-38211-6.3.1.5-2145" "REQ-38211-6.3.1.5-2153" "REQ-38211-6.3.1.5-2146" "REQ-38211-6.3.1.5-2147"]
def l20_21_0 := part FiveGLean.TS38211.Codebook8.tbl20 21 [1, 2]

@[req "REQ-38211-6.3.1.5-2148" "REQ-38211-6.3.1.5-2149" "REQ-38211-6.3.1.5-2150" "REQ-38211-6.3.1.5-2151"]
def l20_21_1 := part FiveGLean.TS38211.Codebook8.tbl20 21 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2152"]
def l20_21_2 := part FiveGLean.TS38211.Codebook8.tbl20 21 [7]

@[req "REQ-38211-6.3.1.5-2154" "REQ-38211-6.3.1.5-2161" "REQ-38211-6.3.1.5-2155" "REQ-38211-6.3.1.5-2156"]
def l20_22_0 := part FiveGLean.TS38211.Codebook8.tbl20 22 [1, 2]

@[req "REQ-38211-6.3.1.5-2157" "REQ-38211-6.3.1.5-2158" "REQ-38211-6.3.1.5-2159" "REQ-38211-6.3.1.5-2160"]
def l20_22_1 := part FiveGLean.TS38211.Codebook8.tbl20 22 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2162" "REQ-38211-6.3.1.5-2169" "REQ-38211-6.3.1.5-2163" "REQ-38211-6.3.1.5-2164"]
def l20_23_0 := part FiveGLean.TS38211.Codebook8.tbl20 23 [1, 2]

@[req "REQ-38211-6.3.1.5-2165" "REQ-38211-6.3.1.5-2166" "REQ-38211-6.3.1.5-2167" "REQ-38211-6.3.1.5-2168"]
def l20_23_1 := part FiveGLean.TS38211.Codebook8.tbl20 23 [4, 5, 6, 7]

@[req "REQ-38211-6.3.1.5-2173" "REQ-38211-6.3.1.5-2181" "REQ-38211-6.3.1.5-2174" "REQ-38211-6.3.1.5-2175"]
def l21_0_0 := part FiveGLean.TS38211.Codebook8.tbl21 0 [1, 2]

@[req "REQ-38211-6.3.1.5-2176" "REQ-38211-6.3.1.5-2177" "REQ-38211-6.3.1.5-2178" "REQ-38211-6.3.1.5-2179"]
def l21_0_1 := part FiveGLean.TS38211.Codebook8.tbl21 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2180"]
def l21_0_2 := part FiveGLean.TS38211.Codebook8.tbl21 0 [7]

@[req "REQ-38211-6.3.1.5-2182" "REQ-38211-6.3.1.5-2190" "REQ-38211-6.3.1.5-2183" "REQ-38211-6.3.1.5-2184"]
def l21_1_0 := part FiveGLean.TS38211.Codebook8.tbl21 1 [1, 2]

@[req "REQ-38211-6.3.1.5-2185" "REQ-38211-6.3.1.5-2186" "REQ-38211-6.3.1.5-2187" "REQ-38211-6.3.1.5-2188"]
def l21_1_1 := part FiveGLean.TS38211.Codebook8.tbl21 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2189"]
def l21_1_2 := part FiveGLean.TS38211.Codebook8.tbl21 1 [7]

@[req "REQ-38211-6.3.1.5-2191" "REQ-38211-6.3.1.5-2199" "REQ-38211-6.3.1.5-2192" "REQ-38211-6.3.1.5-2193"]
def l21_2_0 := part FiveGLean.TS38211.Codebook8.tbl21 2 [1, 2]

@[req "REQ-38211-6.3.1.5-2194" "REQ-38211-6.3.1.5-2195" "REQ-38211-6.3.1.5-2196" "REQ-38211-6.3.1.5-2197"]
def l21_2_1 := part FiveGLean.TS38211.Codebook8.tbl21 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2198"]
def l21_2_2 := part FiveGLean.TS38211.Codebook8.tbl21 2 [7]

@[req "REQ-38211-6.3.1.5-2200" "REQ-38211-6.3.1.5-2208" "REQ-38211-6.3.1.5-2201" "REQ-38211-6.3.1.5-2202"]
def l21_3_0 := part FiveGLean.TS38211.Codebook8.tbl21 3 [1, 2]

@[req "REQ-38211-6.3.1.5-2203" "REQ-38211-6.3.1.5-2204" "REQ-38211-6.3.1.5-2205" "REQ-38211-6.3.1.5-2206"]
def l21_3_1 := part FiveGLean.TS38211.Codebook8.tbl21 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2207"]
def l21_3_2 := part FiveGLean.TS38211.Codebook8.tbl21 3 [7]

@[req "REQ-38211-6.3.1.5-2209" "REQ-38211-6.3.1.5-2217" "REQ-38211-6.3.1.5-2210" "REQ-38211-6.3.1.5-2211"]
def l21_4_0 := part FiveGLean.TS38211.Codebook8.tbl21 4 [1, 2]

@[req "REQ-38211-6.3.1.5-2212" "REQ-38211-6.3.1.5-2213" "REQ-38211-6.3.1.5-2214" "REQ-38211-6.3.1.5-2215"]
def l21_4_1 := part FiveGLean.TS38211.Codebook8.tbl21 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2216"]
def l21_4_2 := part FiveGLean.TS38211.Codebook8.tbl21 4 [7]

@[req "REQ-38211-6.3.1.5-2218" "REQ-38211-6.3.1.5-2226" "REQ-38211-6.3.1.5-2219" "REQ-38211-6.3.1.5-2220"]
def l21_5_0 := part FiveGLean.TS38211.Codebook8.tbl21 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2221" "REQ-38211-6.3.1.5-2222" "REQ-38211-6.3.1.5-2223" "REQ-38211-6.3.1.5-2224"]
def l21_5_1 := part FiveGLean.TS38211.Codebook8.tbl21 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2225"]
def l21_5_2 := part FiveGLean.TS38211.Codebook8.tbl21 5 [7]

@[req "REQ-38211-6.3.1.5-2227" "REQ-38211-6.3.1.5-2235" "REQ-38211-6.3.1.5-2228" "REQ-38211-6.3.1.5-2229"]
def l21_6_0 := part FiveGLean.TS38211.Codebook8.tbl21 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2230" "REQ-38211-6.3.1.5-2231" "REQ-38211-6.3.1.5-2232" "REQ-38211-6.3.1.5-2233"]
def l21_6_1 := part FiveGLean.TS38211.Codebook8.tbl21 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2234"]
def l21_6_2 := part FiveGLean.TS38211.Codebook8.tbl21 6 [7]

@[req "REQ-38211-6.3.1.5-2236" "REQ-38211-6.3.1.5-2244" "REQ-38211-6.3.1.5-2237" "REQ-38211-6.3.1.5-2238"]
def l21_7_0 := part FiveGLean.TS38211.Codebook8.tbl21 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2239" "REQ-38211-6.3.1.5-2240" "REQ-38211-6.3.1.5-2241" "REQ-38211-6.3.1.5-2242"]
def l21_7_1 := part FiveGLean.TS38211.Codebook8.tbl21 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2243"]
def l21_7_2 := part FiveGLean.TS38211.Codebook8.tbl21 7 [7]

@[req "REQ-38211-6.3.1.5-2248" "REQ-38211-6.3.1.5-2256" "REQ-38211-6.3.1.5-2249" "REQ-38211-6.3.1.5-2250"]
def l22_0_0 := part FiveGLean.TS38211.Codebook8.tbl22 0 [1, 2]

@[req "REQ-38211-6.3.1.5-2251" "REQ-38211-6.3.1.5-2252" "REQ-38211-6.3.1.5-2253" "REQ-38211-6.3.1.5-2254"]
def l22_0_1 := part FiveGLean.TS38211.Codebook8.tbl22 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2255"]
def l22_0_2 := part FiveGLean.TS38211.Codebook8.tbl22 0 [7]

@[req "REQ-38211-6.3.1.5-2257" "REQ-38211-6.3.1.5-2265" "REQ-38211-6.3.1.5-2258" "REQ-38211-6.3.1.5-2259"]
def l22_1_0 := part FiveGLean.TS38211.Codebook8.tbl22 1 [1, 2]

@[req "REQ-38211-6.3.1.5-2260" "REQ-38211-6.3.1.5-2261" "REQ-38211-6.3.1.5-2262" "REQ-38211-6.3.1.5-2263"]
def l22_1_1 := part FiveGLean.TS38211.Codebook8.tbl22 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2264"]
def l22_1_2 := part FiveGLean.TS38211.Codebook8.tbl22 1 [7]

@[req "REQ-38211-6.3.1.5-2266" "REQ-38211-6.3.1.5-2274" "REQ-38211-6.3.1.5-2267" "REQ-38211-6.3.1.5-2268"]
def l22_2_0 := part FiveGLean.TS38211.Codebook8.tbl22 2 [1, 2]

@[req "REQ-38211-6.3.1.5-2269" "REQ-38211-6.3.1.5-2270" "REQ-38211-6.3.1.5-2271" "REQ-38211-6.3.1.5-2272"]
def l22_2_1 := part FiveGLean.TS38211.Codebook8.tbl22 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2273"]
def l22_2_2 := part FiveGLean.TS38211.Codebook8.tbl22 2 [7]

@[req "REQ-38211-6.3.1.5-2275" "REQ-38211-6.3.1.5-2283" "REQ-38211-6.3.1.5-2276" "REQ-38211-6.3.1.5-2277"]
def l22_3_0 := part FiveGLean.TS38211.Codebook8.tbl22 3 [1, 2]

@[req "REQ-38211-6.3.1.5-2278" "REQ-38211-6.3.1.5-2279" "REQ-38211-6.3.1.5-2280" "REQ-38211-6.3.1.5-2281"]
def l22_3_1 := part FiveGLean.TS38211.Codebook8.tbl22 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2282"]
def l22_3_2 := part FiveGLean.TS38211.Codebook8.tbl22 3 [7]

@[req "REQ-38211-6.3.1.5-2284" "REQ-38211-6.3.1.5-2292" "REQ-38211-6.3.1.5-2285" "REQ-38211-6.3.1.5-2286"]
def l22_4_0 := part FiveGLean.TS38211.Codebook8.tbl22 4 [1, 2]

@[req "REQ-38211-6.3.1.5-2287" "REQ-38211-6.3.1.5-2288" "REQ-38211-6.3.1.5-2289" "REQ-38211-6.3.1.5-2290"]
def l22_4_1 := part FiveGLean.TS38211.Codebook8.tbl22 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2291"]
def l22_4_2 := part FiveGLean.TS38211.Codebook8.tbl22 4 [7]

@[req "REQ-38211-6.3.1.5-2293" "REQ-38211-6.3.1.5-2301" "REQ-38211-6.3.1.5-2294" "REQ-38211-6.3.1.5-2295"]
def l22_5_0 := part FiveGLean.TS38211.Codebook8.tbl22 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2296" "REQ-38211-6.3.1.5-2297" "REQ-38211-6.3.1.5-2298" "REQ-38211-6.3.1.5-2299"]
def l22_5_1 := part FiveGLean.TS38211.Codebook8.tbl22 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2300"]
def l22_5_2 := part FiveGLean.TS38211.Codebook8.tbl22 5 [7]

@[req "REQ-38211-6.3.1.5-2302" "REQ-38211-6.3.1.5-2310" "REQ-38211-6.3.1.5-2303" "REQ-38211-6.3.1.5-2304"]
def l22_6_0 := part FiveGLean.TS38211.Codebook8.tbl22 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2305" "REQ-38211-6.3.1.5-2306" "REQ-38211-6.3.1.5-2307" "REQ-38211-6.3.1.5-2308"]
def l22_6_1 := part FiveGLean.TS38211.Codebook8.tbl22 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2309"]
def l22_6_2 := part FiveGLean.TS38211.Codebook8.tbl22 6 [7]

@[req "REQ-38211-6.3.1.5-2311" "REQ-38211-6.3.1.5-2319" "REQ-38211-6.3.1.5-2312" "REQ-38211-6.3.1.5-2313"]
def l22_7_0 := part FiveGLean.TS38211.Codebook8.tbl22 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2314" "REQ-38211-6.3.1.5-2315" "REQ-38211-6.3.1.5-2316" "REQ-38211-6.3.1.5-2317"]
def l22_7_1 := part FiveGLean.TS38211.Codebook8.tbl22 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2318"]
def l22_7_2 := part FiveGLean.TS38211.Codebook8.tbl22 7 [7]

@[req "REQ-38211-6.3.1.5-2323" "REQ-38211-6.3.1.5-2331" "REQ-38211-6.3.1.5-2324" "REQ-38211-6.3.1.5-2325"]
def l23_0_0 := part FiveGLean.TS38211.Codebook8.tbl23 0 [1, 2]

@[req "REQ-38211-6.3.1.5-2326" "REQ-38211-6.3.1.5-2327" "REQ-38211-6.3.1.5-2328" "REQ-38211-6.3.1.5-2329"]
def l23_0_1 := part FiveGLean.TS38211.Codebook8.tbl23 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2330"]
def l23_0_2 := part FiveGLean.TS38211.Codebook8.tbl23 0 [7]

@[req "REQ-38211-6.3.1.5-2332" "REQ-38211-6.3.1.5-2340" "REQ-38211-6.3.1.5-2333" "REQ-38211-6.3.1.5-2334"]
def l23_1_0 := part FiveGLean.TS38211.Codebook8.tbl23 1 [1, 2]

@[req "REQ-38211-6.3.1.5-2335" "REQ-38211-6.3.1.5-2336" "REQ-38211-6.3.1.5-2337" "REQ-38211-6.3.1.5-2338"]
def l23_1_1 := part FiveGLean.TS38211.Codebook8.tbl23 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2339"]
def l23_1_2 := part FiveGLean.TS38211.Codebook8.tbl23 1 [7]

@[req "REQ-38211-6.3.1.5-2341" "REQ-38211-6.3.1.5-2349" "REQ-38211-6.3.1.5-2342" "REQ-38211-6.3.1.5-2343"]
def l23_2_0 := part FiveGLean.TS38211.Codebook8.tbl23 2 [1, 2]

@[req "REQ-38211-6.3.1.5-2344" "REQ-38211-6.3.1.5-2345" "REQ-38211-6.3.1.5-2346" "REQ-38211-6.3.1.5-2347"]
def l23_2_1 := part FiveGLean.TS38211.Codebook8.tbl23 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2348"]
def l23_2_2 := part FiveGLean.TS38211.Codebook8.tbl23 2 [7]

@[req "REQ-38211-6.3.1.5-2350" "REQ-38211-6.3.1.5-2358" "REQ-38211-6.3.1.5-2351" "REQ-38211-6.3.1.5-2352"]
def l23_3_0 := part FiveGLean.TS38211.Codebook8.tbl23 3 [1, 2]

@[req "REQ-38211-6.3.1.5-2353" "REQ-38211-6.3.1.5-2354" "REQ-38211-6.3.1.5-2355" "REQ-38211-6.3.1.5-2356"]
def l23_3_1 := part FiveGLean.TS38211.Codebook8.tbl23 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2357"]
def l23_3_2 := part FiveGLean.TS38211.Codebook8.tbl23 3 [7]

@[req "REQ-38211-6.3.1.5-2359" "REQ-38211-6.3.1.5-2367" "REQ-38211-6.3.1.5-2360" "REQ-38211-6.3.1.5-2361"]
def l23_4_0 := part FiveGLean.TS38211.Codebook8.tbl23 4 [1, 2]

@[req "REQ-38211-6.3.1.5-2362" "REQ-38211-6.3.1.5-2363" "REQ-38211-6.3.1.5-2364" "REQ-38211-6.3.1.5-2365"]
def l23_4_1 := part FiveGLean.TS38211.Codebook8.tbl23 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2366"]
def l23_4_2 := part FiveGLean.TS38211.Codebook8.tbl23 4 [7]

@[req "REQ-38211-6.3.1.5-2368" "REQ-38211-6.3.1.5-2376" "REQ-38211-6.3.1.5-2369" "REQ-38211-6.3.1.5-2370"]
def l23_5_0 := part FiveGLean.TS38211.Codebook8.tbl23 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2371" "REQ-38211-6.3.1.5-2372" "REQ-38211-6.3.1.5-2373" "REQ-38211-6.3.1.5-2374"]
def l23_5_1 := part FiveGLean.TS38211.Codebook8.tbl23 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2375"]
def l23_5_2 := part FiveGLean.TS38211.Codebook8.tbl23 5 [7]

@[req "REQ-38211-6.3.1.5-2377" "REQ-38211-6.3.1.5-2385" "REQ-38211-6.3.1.5-2378" "REQ-38211-6.3.1.5-2379"]
def l23_6_0 := part FiveGLean.TS38211.Codebook8.tbl23 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2380" "REQ-38211-6.3.1.5-2381" "REQ-38211-6.3.1.5-2382" "REQ-38211-6.3.1.5-2383"]
def l23_6_1 := part FiveGLean.TS38211.Codebook8.tbl23 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2384"]
def l23_6_2 := part FiveGLean.TS38211.Codebook8.tbl23 6 [7]

@[req "REQ-38211-6.3.1.5-2386" "REQ-38211-6.3.1.5-2394" "REQ-38211-6.3.1.5-2387" "REQ-38211-6.3.1.5-2388"]
def l23_7_0 := part FiveGLean.TS38211.Codebook8.tbl23 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2389" "REQ-38211-6.3.1.5-2390" "REQ-38211-6.3.1.5-2391" "REQ-38211-6.3.1.5-2392"]
def l23_7_1 := part FiveGLean.TS38211.Codebook8.tbl23 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2393"]
def l23_7_2 := part FiveGLean.TS38211.Codebook8.tbl23 7 [7]

@[req "REQ-38211-6.3.1.5-2398" "REQ-38211-6.3.1.5-2406" "REQ-38211-6.3.1.5-2399" "REQ-38211-6.3.1.5-2400"]
def l24_0_0 := part FiveGLean.TS38211.Codebook8.tbl24 0 [1, 2]

@[req "REQ-38211-6.3.1.5-2401" "REQ-38211-6.3.1.5-2402" "REQ-38211-6.3.1.5-2403" "REQ-38211-6.3.1.5-2404"]
def l24_0_1 := part FiveGLean.TS38211.Codebook8.tbl24 0 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2405"]
def l24_0_2 := part FiveGLean.TS38211.Codebook8.tbl24 0 [7]

@[req "REQ-38211-6.3.1.5-2407" "REQ-38211-6.3.1.5-2415" "REQ-38211-6.3.1.5-2408" "REQ-38211-6.3.1.5-2409"]
def l24_1_0 := part FiveGLean.TS38211.Codebook8.tbl24 1 [1, 2]

@[req "REQ-38211-6.3.1.5-2410" "REQ-38211-6.3.1.5-2411" "REQ-38211-6.3.1.5-2412" "REQ-38211-6.3.1.5-2413"]
def l24_1_1 := part FiveGLean.TS38211.Codebook8.tbl24 1 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2414"]
def l24_1_2 := part FiveGLean.TS38211.Codebook8.tbl24 1 [7]

@[req "REQ-38211-6.3.1.5-2416" "REQ-38211-6.3.1.5-2424" "REQ-38211-6.3.1.5-2417" "REQ-38211-6.3.1.5-2418"]
def l24_2_0 := part FiveGLean.TS38211.Codebook8.tbl24 2 [1, 2]

@[req "REQ-38211-6.3.1.5-2419" "REQ-38211-6.3.1.5-2420" "REQ-38211-6.3.1.5-2421" "REQ-38211-6.3.1.5-2422"]
def l24_2_1 := part FiveGLean.TS38211.Codebook8.tbl24 2 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2423"]
def l24_2_2 := part FiveGLean.TS38211.Codebook8.tbl24 2 [7]

@[req "REQ-38211-6.3.1.5-2425" "REQ-38211-6.3.1.5-2433" "REQ-38211-6.3.1.5-2426" "REQ-38211-6.3.1.5-2427"]
def l24_3_0 := part FiveGLean.TS38211.Codebook8.tbl24 3 [1, 2]

@[req "REQ-38211-6.3.1.5-2428" "REQ-38211-6.3.1.5-2429" "REQ-38211-6.3.1.5-2430" "REQ-38211-6.3.1.5-2431"]
def l24_3_1 := part FiveGLean.TS38211.Codebook8.tbl24 3 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2432"]
def l24_3_2 := part FiveGLean.TS38211.Codebook8.tbl24 3 [7]

@[req "REQ-38211-6.3.1.5-2434" "REQ-38211-6.3.1.5-2442" "REQ-38211-6.3.1.5-2435" "REQ-38211-6.3.1.5-2436"]
def l24_4_0 := part FiveGLean.TS38211.Codebook8.tbl24 4 [1, 2]

@[req "REQ-38211-6.3.1.5-2437" "REQ-38211-6.3.1.5-2438" "REQ-38211-6.3.1.5-2439" "REQ-38211-6.3.1.5-2440"]
def l24_4_1 := part FiveGLean.TS38211.Codebook8.tbl24 4 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2441"]
def l24_4_2 := part FiveGLean.TS38211.Codebook8.tbl24 4 [7]

@[req "REQ-38211-6.3.1.5-2443" "REQ-38211-6.3.1.5-2451" "REQ-38211-6.3.1.5-2444" "REQ-38211-6.3.1.5-2445"]
def l24_5_0 := part FiveGLean.TS38211.Codebook8.tbl24 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2446" "REQ-38211-6.3.1.5-2447" "REQ-38211-6.3.1.5-2448" "REQ-38211-6.3.1.5-2449"]
def l24_5_1 := part FiveGLean.TS38211.Codebook8.tbl24 5 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2450"]
def l24_5_2 := part FiveGLean.TS38211.Codebook8.tbl24 5 [7]

@[req "REQ-38211-6.3.1.5-2452" "REQ-38211-6.3.1.5-2460" "REQ-38211-6.3.1.5-2453" "REQ-38211-6.3.1.5-2454"]
def l24_6_0 := part FiveGLean.TS38211.Codebook8.tbl24 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2455" "REQ-38211-6.3.1.5-2456" "REQ-38211-6.3.1.5-2457" "REQ-38211-6.3.1.5-2458"]
def l24_6_1 := part FiveGLean.TS38211.Codebook8.tbl24 6 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2459"]
def l24_6_2 := part FiveGLean.TS38211.Codebook8.tbl24 6 [7]

@[req "REQ-38211-6.3.1.5-2461" "REQ-38211-6.3.1.5-2469" "REQ-38211-6.3.1.5-2462" "REQ-38211-6.3.1.5-2463"]
def l24_7_0 := part FiveGLean.TS38211.Codebook8.tbl24 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2464" "REQ-38211-6.3.1.5-2465" "REQ-38211-6.3.1.5-2466" "REQ-38211-6.3.1.5-2467"]
def l24_7_1 := part FiveGLean.TS38211.Codebook8.tbl24 7 [3, 4, 5, 6]

@[req "REQ-38211-6.3.1.5-2468"]
def l24_7_2 := part FiveGLean.TS38211.Codebook8.tbl24 7 [7]

@[req "REQ-38211-6.3.1.5-2473" "REQ-38211-6.3.1.5-2474"]
def l25_0_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 0 []

@[req "REQ-38211-6.3.1.5-2475" "REQ-38211-6.3.1.5-2478" "REQ-38211-6.3.1.5-2476" "REQ-38211-6.3.1.5-2477"]
def l25_1_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 1 [2, 3]

@[req "REQ-38211-6.3.1.5-2479" "REQ-38211-6.3.1.5-2482" "REQ-38211-6.3.1.5-2480" "REQ-38211-6.3.1.5-2481"]
def l25_2_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 2 [2, 3]

@[req "REQ-38211-6.3.1.5-2483" "REQ-38211-6.3.1.5-2486" "REQ-38211-6.3.1.5-2484" "REQ-38211-6.3.1.5-2485"]
def l25_3_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 3 [2, 3]

@[req "REQ-38211-6.3.1.5-2487" "REQ-38211-6.3.1.5-2490" "REQ-38211-6.3.1.5-2488" "REQ-38211-6.3.1.5-2489"]
def l25_4_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 4 [1, 3]

@[req "REQ-38211-6.3.1.5-2491" "REQ-38211-6.3.1.5-2495" "REQ-38211-6.3.1.5-2492" "REQ-38211-6.3.1.5-2493"]
def l25_5_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2494"]
def l25_5_1 := part FiveGLean.TS38211.Codebook8Sub.tbl25 5 [3]

@[req "REQ-38211-6.3.1.5-2496" "REQ-38211-6.3.1.5-2500" "REQ-38211-6.3.1.5-2497" "REQ-38211-6.3.1.5-2498"]
def l25_6_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2499"]
def l25_6_1 := part FiveGLean.TS38211.Codebook8Sub.tbl25 6 [3]

@[req "REQ-38211-6.3.1.5-2501" "REQ-38211-6.3.1.5-2504" "REQ-38211-6.3.1.5-2502" "REQ-38211-6.3.1.5-2503"]
def l25_7_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2505" "REQ-38211-6.3.1.5-2508" "REQ-38211-6.3.1.5-2506" "REQ-38211-6.3.1.5-2507"]
def l25_8_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 8 [1, 3]

@[req "REQ-38211-6.3.1.5-2509" "REQ-38211-6.3.1.5-2513" "REQ-38211-6.3.1.5-2510" "REQ-38211-6.3.1.5-2511"]
def l25_9_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 9 [1, 2]

@[req "REQ-38211-6.3.1.5-2512"]
def l25_9_1 := part FiveGLean.TS38211.Codebook8Sub.tbl25 9 [3]

@[req "REQ-38211-6.3.1.5-2514" "REQ-38211-6.3.1.5-2517" "REQ-38211-6.3.1.5-2515" "REQ-38211-6.3.1.5-2516"]
def l25_10_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 10 [1, 2]

@[req "REQ-38211-6.3.1.5-2518" "REQ-38211-6.3.1.5-2522" "REQ-38211-6.3.1.5-2519" "REQ-38211-6.3.1.5-2520"]
def l25_11_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 11 [1, 2]

@[req "REQ-38211-6.3.1.5-2521"]
def l25_11_1 := part FiveGLean.TS38211.Codebook8Sub.tbl25 11 [3]

@[req "REQ-38211-6.3.1.5-2523" "REQ-38211-6.3.1.5-2526" "REQ-38211-6.3.1.5-2524" "REQ-38211-6.3.1.5-2525"]
def l25_12_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 12 [1, 3]

@[req "REQ-38211-6.3.1.5-2527" "REQ-38211-6.3.1.5-2530" "REQ-38211-6.3.1.5-2528" "REQ-38211-6.3.1.5-2529"]
def l25_13_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 13 [1, 2]

@[req "REQ-38211-6.3.1.5-2531" "REQ-38211-6.3.1.5-2535" "REQ-38211-6.3.1.5-2532" "REQ-38211-6.3.1.5-2533"]
def l25_14_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 14 [1, 2]

@[req "REQ-38211-6.3.1.5-2534"]
def l25_14_1 := part FiveGLean.TS38211.Codebook8Sub.tbl25 14 [3]

@[req "REQ-38211-6.3.1.5-2536" "REQ-38211-6.3.1.5-2540" "REQ-38211-6.3.1.5-2537" "REQ-38211-6.3.1.5-2538"]
def l25_15_0 := part FiveGLean.TS38211.Codebook8Sub.tbl25 15 [1, 2]

@[req "REQ-38211-6.3.1.5-2539"]
def l25_15_1 := part FiveGLean.TS38211.Codebook8Sub.tbl25 15 [3]

@[req "REQ-38211-6.3.1.5-2544" "REQ-38211-6.3.1.5-2547" "REQ-38211-6.3.1.5-2545" "REQ-38211-6.3.1.5-2546"]
def l26_0_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 0 [2, 3]

@[req "REQ-38211-6.3.1.5-2548" "REQ-38211-6.3.1.5-2551" "REQ-38211-6.3.1.5-2549" "REQ-38211-6.3.1.5-2550"]
def l26_1_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 1 [2, 3]

@[req "REQ-38211-6.3.1.5-2552" "REQ-38211-6.3.1.5-2556" "REQ-38211-6.3.1.5-2553" "REQ-38211-6.3.1.5-2554"]
def l26_2_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 2 [1, 2]

@[req "REQ-38211-6.3.1.5-2555"]
def l26_2_1 := part FiveGLean.TS38211.Codebook8Sub.tbl26 2 [3]

@[req "REQ-38211-6.3.1.5-2557" "REQ-38211-6.3.1.5-2561" "REQ-38211-6.3.1.5-2558" "REQ-38211-6.3.1.5-2559"]
def l26_3_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 3 [1, 2]

@[req "REQ-38211-6.3.1.5-2560"]
def l26_3_1 := part FiveGLean.TS38211.Codebook8Sub.tbl26 3 [3]

@[req "REQ-38211-6.3.1.5-2562" "REQ-38211-6.3.1.5-2566" "REQ-38211-6.3.1.5-2563" "REQ-38211-6.3.1.5-2564"]
def l26_4_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 4 [1, 2]

@[req "REQ-38211-6.3.1.5-2565"]
def l26_4_1 := part FiveGLean.TS38211.Codebook8Sub.tbl26 4 [3]

@[req "REQ-38211-6.3.1.5-2567" "REQ-38211-6.3.1.5-2571" "REQ-38211-6.3.1.5-2568" "REQ-38211-6.3.1.5-2569"]
def l26_5_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 5 [1, 2]

@[req "REQ-38211-6.3.1.5-2570"]
def l26_5_1 := part FiveGLean.TS38211.Codebook8Sub.tbl26 5 [3]

@[req "REQ-38211-6.3.1.5-2572" "REQ-38211-6.3.1.5-2576" "REQ-38211-6.3.1.5-2573" "REQ-38211-6.3.1.5-2574"]
def l26_6_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 6 [1, 2]

@[req "REQ-38211-6.3.1.5-2575"]
def l26_6_1 := part FiveGLean.TS38211.Codebook8Sub.tbl26 6 [3]

@[req "REQ-38211-6.3.1.5-2577" "REQ-38211-6.3.1.5-2581" "REQ-38211-6.3.1.5-2578" "REQ-38211-6.3.1.5-2579"]
def l26_7_0 := part FiveGLean.TS38211.Codebook8Sub.tbl26 7 [1, 2]

@[req "REQ-38211-6.3.1.5-2580"]
def l26_7_1 := part FiveGLean.TS38211.Codebook8Sub.tbl26 7 [3]

@[req "REQ-38211-6.3.1.5-2585" "REQ-38211-6.3.1.5-2589" "REQ-38211-6.3.1.5-2586" "REQ-38211-6.3.1.5-2587"]
def l27_0_0 := part FiveGLean.TS38211.Codebook8Sub.tbl27 0 [1, 2]

@[req "REQ-38211-6.3.1.5-2588"]
def l27_0_1 := part FiveGLean.TS38211.Codebook8Sub.tbl27 0 [3]

@[req "REQ-38211-6.3.1.5-2590" "REQ-38211-6.3.1.5-2594" "REQ-38211-6.3.1.5-2591" "REQ-38211-6.3.1.5-2592"]
def l27_1_0 := part FiveGLean.TS38211.Codebook8Sub.tbl27 1 [1, 2]

@[req "REQ-38211-6.3.1.5-2593"]
def l27_1_1 := part FiveGLean.TS38211.Codebook8Sub.tbl27 1 [3]

@[req "REQ-38211-6.3.1.5-2595" "REQ-38211-6.3.1.5-2599" "REQ-38211-6.3.1.5-2596" "REQ-38211-6.3.1.5-2597"]
def l27_2_0 := part FiveGLean.TS38211.Codebook8Sub.tbl27 2 [1, 2]

@[req "REQ-38211-6.3.1.5-2598"]
def l27_2_1 := part FiveGLean.TS38211.Codebook8Sub.tbl27 2 [3]

@[req "REQ-38211-6.3.1.5-2600" "REQ-38211-6.3.1.5-2604" "REQ-38211-6.3.1.5-2601" "REQ-38211-6.3.1.5-2602"]
def l27_3_0 := part FiveGLean.TS38211.Codebook8Sub.tbl27 3 [1, 2]

@[req "REQ-38211-6.3.1.5-2603"]
def l27_3_1 := part FiveGLean.TS38211.Codebook8Sub.tbl27 3 [3]

@[req "REQ-38211-6.3.1.5-2608" "REQ-38211-6.3.1.5-2612" "REQ-38211-6.3.1.5-2609" "REQ-38211-6.3.1.5-2610"]
def l28_0_0 := part FiveGLean.TS38211.Codebook8Sub.tbl28 0 [1, 2]

@[req "REQ-38211-6.3.1.5-2611"]
def l28_0_1 := part FiveGLean.TS38211.Codebook8Sub.tbl28 0 [3]

@[req "REQ-38211-6.3.1.5-2613" "REQ-38211-6.3.1.5-2617" "REQ-38211-6.3.1.5-2614" "REQ-38211-6.3.1.5-2615"]
def l28_1_0 := part FiveGLean.TS38211.Codebook8Sub.tbl28 1 [1, 2]

@[req "REQ-38211-6.3.1.5-2616"]
def l28_1_1 := part FiveGLean.TS38211.Codebook8Sub.tbl28 1 [3]

@[req "REQ-38211-6.3.1.5-2745" "REQ-38211-6.3.1.5-2746"]
def l37_0_0 := part FiveGLean.TS38211.Codebook8Sub.tbl37 0 []

@[req "REQ-38211-6.3.1.5-2747" "REQ-38211-6.3.1.5-2749" "REQ-38211-6.3.1.5-2748"]
def l37_1_0 := part FiveGLean.TS38211.Codebook8Sub.tbl37 1 [1]

@[req "REQ-38211-6.3.1.5-2750" "REQ-38211-6.3.1.5-2752" "REQ-38211-6.3.1.5-2751"]
def l37_2_0 := part FiveGLean.TS38211.Codebook8Sub.tbl37 2 [1]

@[req "REQ-38211-6.3.1.5-2753" "REQ-38211-6.3.1.5-2755" "REQ-38211-6.3.1.5-2754"]
def l37_3_0 := part FiveGLean.TS38211.Codebook8Sub.tbl37 3 [1]

@[req "REQ-38211-6.3.1.5-3177" "REQ-38211-6.3.1.5-3178"]
def l48_0_0 := part FiveGLean.TS38211.Codebook3.tbl48 0 []

@[req "REQ-38211-6.3.1.5-3179" "REQ-38211-6.3.1.5-3180"]
def l48_1_0 := part FiveGLean.TS38211.Codebook3.tbl48 1 []

@[req "REQ-38211-6.3.1.5-3181" "REQ-38211-6.3.1.5-3182"]
def l48_2_0 := part FiveGLean.TS38211.Codebook3.tbl48 2 []

@[req "REQ-38211-6.3.1.5-3187" "REQ-38211-6.3.1.5-3188"]
def l49_0_0 := part FiveGLean.TS38211.Codebook3.tbl49 0 []

@[req "REQ-38211-6.3.1.5-3189" "REQ-38211-6.3.1.5-3190"]
def l49_1_0 := part FiveGLean.TS38211.Codebook3.tbl49 1 []

@[req "REQ-38211-6.3.1.5-3191" "REQ-38211-6.3.1.5-3192"]
def l49_2_0 := part FiveGLean.TS38211.Codebook3.tbl49 2 []

@[req "REQ-38211-6.3.1.5-3197" "REQ-38211-6.3.1.5-3198"]
def l50_0_0 := part FiveGLean.TS38211.Codebook3.tbl50 0 []

end FiveGLean.TS38211.CodebookLinks
