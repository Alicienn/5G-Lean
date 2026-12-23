/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 Table 11.1.1-1: slot formats for normal cyclic prefix

The table cells, four symbols per declaration (two for the last group of a row), so that
every cell is traced to the declaration that holds its value. `sfi<f><g>` is group `g`
(symbols 0 to 3, 4 to 7, 8 to 11, 12 and 13) of slot format `f`. `sfiRowStrings` puts the
groups back together.
-/

namespace FiveGLean.TS38213.SlotFormat

@[req "REQ-38213-11.1.1-031" "REQ-38213-11.1.1-032" "REQ-38213-11.1.1-033" "REQ-38213-11.1.1-034"]
def sfi00a : String := "DDDD"
@[req "REQ-38213-11.1.1-035" "REQ-38213-11.1.1-036" "REQ-38213-11.1.1-037" "REQ-38213-11.1.1-038"]
def sfi00b : String := "DDDD"
@[req "REQ-38213-11.1.1-039" "REQ-38213-11.1.1-040" "REQ-38213-11.1.1-041" "REQ-38213-11.1.1-042"]
def sfi00c : String := "DDDD"
@[req "REQ-38213-11.1.1-043" "REQ-38213-11.1.1-044"]
def sfi00d : String := "DD"

@[req "REQ-38213-11.1.1-045" "REQ-38213-11.1.1-046" "REQ-38213-11.1.1-047" "REQ-38213-11.1.1-048"]
def sfi01a : String := "UUUU"
@[req "REQ-38213-11.1.1-049" "REQ-38213-11.1.1-050" "REQ-38213-11.1.1-051" "REQ-38213-11.1.1-052"]
def sfi01b : String := "UUUU"
@[req "REQ-38213-11.1.1-053" "REQ-38213-11.1.1-054" "REQ-38213-11.1.1-055" "REQ-38213-11.1.1-056"]
def sfi01c : String := "UUUU"
@[req "REQ-38213-11.1.1-057" "REQ-38213-11.1.1-058"]
def sfi01d : String := "UU"

@[req "REQ-38213-11.1.1-059" "REQ-38213-11.1.1-060" "REQ-38213-11.1.1-061" "REQ-38213-11.1.1-062"]
def sfi02a : String := "FFFF"
@[req "REQ-38213-11.1.1-063" "REQ-38213-11.1.1-064" "REQ-38213-11.1.1-065" "REQ-38213-11.1.1-066"]
def sfi02b : String := "FFFF"
@[req "REQ-38213-11.1.1-067" "REQ-38213-11.1.1-068" "REQ-38213-11.1.1-069" "REQ-38213-11.1.1-070"]
def sfi02c : String := "FFFF"
@[req "REQ-38213-11.1.1-071" "REQ-38213-11.1.1-072"]
def sfi02d : String := "FF"

@[req "REQ-38213-11.1.1-073" "REQ-38213-11.1.1-074" "REQ-38213-11.1.1-075" "REQ-38213-11.1.1-076"]
def sfi03a : String := "DDDD"
@[req "REQ-38213-11.1.1-077" "REQ-38213-11.1.1-078" "REQ-38213-11.1.1-079" "REQ-38213-11.1.1-080"]
def sfi03b : String := "DDDD"
@[req "REQ-38213-11.1.1-081" "REQ-38213-11.1.1-082" "REQ-38213-11.1.1-083" "REQ-38213-11.1.1-084"]
def sfi03c : String := "DDDD"
@[req "REQ-38213-11.1.1-085" "REQ-38213-11.1.1-086"]
def sfi03d : String := "DF"

@[req "REQ-38213-11.1.1-087" "REQ-38213-11.1.1-088" "REQ-38213-11.1.1-089" "REQ-38213-11.1.1-090"]
def sfi04a : String := "DDDD"
@[req "REQ-38213-11.1.1-091" "REQ-38213-11.1.1-092" "REQ-38213-11.1.1-093" "REQ-38213-11.1.1-094"]
def sfi04b : String := "DDDD"
@[req "REQ-38213-11.1.1-095" "REQ-38213-11.1.1-096" "REQ-38213-11.1.1-097" "REQ-38213-11.1.1-098"]
def sfi04c : String := "DDDD"
@[req "REQ-38213-11.1.1-099" "REQ-38213-11.1.1-100"]
def sfi04d : String := "FF"

@[req "REQ-38213-11.1.1-101" "REQ-38213-11.1.1-102" "REQ-38213-11.1.1-103" "REQ-38213-11.1.1-104"]
def sfi05a : String := "DDDD"
@[req "REQ-38213-11.1.1-105" "REQ-38213-11.1.1-106" "REQ-38213-11.1.1-107" "REQ-38213-11.1.1-108"]
def sfi05b : String := "DDDD"
@[req "REQ-38213-11.1.1-109" "REQ-38213-11.1.1-110" "REQ-38213-11.1.1-111" "REQ-38213-11.1.1-112"]
def sfi05c : String := "DDDF"
@[req "REQ-38213-11.1.1-113" "REQ-38213-11.1.1-114"]
def sfi05d : String := "FF"

@[req "REQ-38213-11.1.1-115" "REQ-38213-11.1.1-116" "REQ-38213-11.1.1-117" "REQ-38213-11.1.1-118"]
def sfi06a : String := "DDDD"
@[req "REQ-38213-11.1.1-119" "REQ-38213-11.1.1-120" "REQ-38213-11.1.1-121" "REQ-38213-11.1.1-122"]
def sfi06b : String := "DDDD"
@[req "REQ-38213-11.1.1-123" "REQ-38213-11.1.1-124" "REQ-38213-11.1.1-125" "REQ-38213-11.1.1-126"]
def sfi06c : String := "DDFF"
@[req "REQ-38213-11.1.1-127" "REQ-38213-11.1.1-128"]
def sfi06d : String := "FF"

@[req "REQ-38213-11.1.1-129" "REQ-38213-11.1.1-130" "REQ-38213-11.1.1-131" "REQ-38213-11.1.1-132"]
def sfi07a : String := "DDDD"
@[req "REQ-38213-11.1.1-133" "REQ-38213-11.1.1-134" "REQ-38213-11.1.1-135" "REQ-38213-11.1.1-136"]
def sfi07b : String := "DDDD"
@[req "REQ-38213-11.1.1-137" "REQ-38213-11.1.1-138" "REQ-38213-11.1.1-139" "REQ-38213-11.1.1-140"]
def sfi07c : String := "DFFF"
@[req "REQ-38213-11.1.1-141" "REQ-38213-11.1.1-142"]
def sfi07d : String := "FF"

@[req "REQ-38213-11.1.1-143" "REQ-38213-11.1.1-144" "REQ-38213-11.1.1-145" "REQ-38213-11.1.1-146"]
def sfi08a : String := "FFFF"
@[req "REQ-38213-11.1.1-147" "REQ-38213-11.1.1-148" "REQ-38213-11.1.1-149" "REQ-38213-11.1.1-150"]
def sfi08b : String := "FFFF"
@[req "REQ-38213-11.1.1-151" "REQ-38213-11.1.1-152" "REQ-38213-11.1.1-153" "REQ-38213-11.1.1-154"]
def sfi08c : String := "FFFF"
@[req "REQ-38213-11.1.1-155" "REQ-38213-11.1.1-156"]
def sfi08d : String := "FU"

@[req "REQ-38213-11.1.1-157" "REQ-38213-11.1.1-158" "REQ-38213-11.1.1-159" "REQ-38213-11.1.1-160"]
def sfi09a : String := "FFFF"
@[req "REQ-38213-11.1.1-161" "REQ-38213-11.1.1-162" "REQ-38213-11.1.1-163" "REQ-38213-11.1.1-164"]
def sfi09b : String := "FFFF"
@[req "REQ-38213-11.1.1-165" "REQ-38213-11.1.1-166" "REQ-38213-11.1.1-167" "REQ-38213-11.1.1-168"]
def sfi09c : String := "FFFF"
@[req "REQ-38213-11.1.1-169" "REQ-38213-11.1.1-170"]
def sfi09d : String := "UU"

@[req "REQ-38213-11.1.1-171" "REQ-38213-11.1.1-172" "REQ-38213-11.1.1-173" "REQ-38213-11.1.1-174"]
def sfi10a : String := "FUUU"
@[req "REQ-38213-11.1.1-175" "REQ-38213-11.1.1-176" "REQ-38213-11.1.1-177" "REQ-38213-11.1.1-178"]
def sfi10b : String := "UUUU"
@[req "REQ-38213-11.1.1-179" "REQ-38213-11.1.1-180" "REQ-38213-11.1.1-181" "REQ-38213-11.1.1-182"]
def sfi10c : String := "UUUU"
@[req "REQ-38213-11.1.1-183" "REQ-38213-11.1.1-184"]
def sfi10d : String := "UU"

@[req "REQ-38213-11.1.1-185" "REQ-38213-11.1.1-186" "REQ-38213-11.1.1-187" "REQ-38213-11.1.1-188"]
def sfi11a : String := "FFUU"
@[req "REQ-38213-11.1.1-189" "REQ-38213-11.1.1-190" "REQ-38213-11.1.1-191" "REQ-38213-11.1.1-192"]
def sfi11b : String := "UUUU"
@[req "REQ-38213-11.1.1-193" "REQ-38213-11.1.1-194" "REQ-38213-11.1.1-195" "REQ-38213-11.1.1-196"]
def sfi11c : String := "UUUU"
@[req "REQ-38213-11.1.1-197" "REQ-38213-11.1.1-198"]
def sfi11d : String := "UU"

@[req "REQ-38213-11.1.1-199" "REQ-38213-11.1.1-200" "REQ-38213-11.1.1-201" "REQ-38213-11.1.1-202"]
def sfi12a : String := "FFFU"
@[req "REQ-38213-11.1.1-203" "REQ-38213-11.1.1-204" "REQ-38213-11.1.1-205" "REQ-38213-11.1.1-206"]
def sfi12b : String := "UUUU"
@[req "REQ-38213-11.1.1-207" "REQ-38213-11.1.1-208" "REQ-38213-11.1.1-209" "REQ-38213-11.1.1-210"]
def sfi12c : String := "UUUU"
@[req "REQ-38213-11.1.1-211" "REQ-38213-11.1.1-212"]
def sfi12d : String := "UU"

@[req "REQ-38213-11.1.1-213" "REQ-38213-11.1.1-214" "REQ-38213-11.1.1-215" "REQ-38213-11.1.1-216"]
def sfi13a : String := "FFFF"
@[req "REQ-38213-11.1.1-217" "REQ-38213-11.1.1-218" "REQ-38213-11.1.1-219" "REQ-38213-11.1.1-220"]
def sfi13b : String := "UUUU"
@[req "REQ-38213-11.1.1-221" "REQ-38213-11.1.1-222" "REQ-38213-11.1.1-223" "REQ-38213-11.1.1-224"]
def sfi13c : String := "UUUU"
@[req "REQ-38213-11.1.1-225" "REQ-38213-11.1.1-226"]
def sfi13d : String := "UU"

@[req "REQ-38213-11.1.1-227" "REQ-38213-11.1.1-228" "REQ-38213-11.1.1-229" "REQ-38213-11.1.1-230"]
def sfi14a : String := "FFFF"
@[req "REQ-38213-11.1.1-231" "REQ-38213-11.1.1-232" "REQ-38213-11.1.1-233" "REQ-38213-11.1.1-234"]
def sfi14b : String := "FUUU"
@[req "REQ-38213-11.1.1-235" "REQ-38213-11.1.1-236" "REQ-38213-11.1.1-237" "REQ-38213-11.1.1-238"]
def sfi14c : String := "UUUU"
@[req "REQ-38213-11.1.1-239" "REQ-38213-11.1.1-240"]
def sfi14d : String := "UU"

@[req "REQ-38213-11.1.1-241" "REQ-38213-11.1.1-242" "REQ-38213-11.1.1-243" "REQ-38213-11.1.1-244"]
def sfi15a : String := "FFFF"
@[req "REQ-38213-11.1.1-245" "REQ-38213-11.1.1-246" "REQ-38213-11.1.1-247" "REQ-38213-11.1.1-248"]
def sfi15b : String := "FFUU"
@[req "REQ-38213-11.1.1-249" "REQ-38213-11.1.1-250" "REQ-38213-11.1.1-251" "REQ-38213-11.1.1-252"]
def sfi15c : String := "UUUU"
@[req "REQ-38213-11.1.1-253" "REQ-38213-11.1.1-254"]
def sfi15d : String := "UU"

@[req "REQ-38213-11.1.1-255" "REQ-38213-11.1.1-256" "REQ-38213-11.1.1-257" "REQ-38213-11.1.1-258"]
def sfi16a : String := "DFFF"
@[req "REQ-38213-11.1.1-259" "REQ-38213-11.1.1-260" "REQ-38213-11.1.1-261" "REQ-38213-11.1.1-262"]
def sfi16b : String := "FFFF"
@[req "REQ-38213-11.1.1-263" "REQ-38213-11.1.1-264" "REQ-38213-11.1.1-265" "REQ-38213-11.1.1-266"]
def sfi16c : String := "FFFF"
@[req "REQ-38213-11.1.1-267" "REQ-38213-11.1.1-268"]
def sfi16d : String := "FF"

@[req "REQ-38213-11.1.1-269" "REQ-38213-11.1.1-270" "REQ-38213-11.1.1-271" "REQ-38213-11.1.1-272"]
def sfi17a : String := "DDFF"
@[req "REQ-38213-11.1.1-273" "REQ-38213-11.1.1-274" "REQ-38213-11.1.1-275" "REQ-38213-11.1.1-276"]
def sfi17b : String := "FFFF"
@[req "REQ-38213-11.1.1-277" "REQ-38213-11.1.1-278" "REQ-38213-11.1.1-279" "REQ-38213-11.1.1-280"]
def sfi17c : String := "FFFF"
@[req "REQ-38213-11.1.1-281" "REQ-38213-11.1.1-282"]
def sfi17d : String := "FF"

@[req "REQ-38213-11.1.1-283" "REQ-38213-11.1.1-284" "REQ-38213-11.1.1-285" "REQ-38213-11.1.1-286"]
def sfi18a : String := "DDDF"
@[req "REQ-38213-11.1.1-287" "REQ-38213-11.1.1-288" "REQ-38213-11.1.1-289" "REQ-38213-11.1.1-290"]
def sfi18b : String := "FFFF"
@[req "REQ-38213-11.1.1-291" "REQ-38213-11.1.1-292" "REQ-38213-11.1.1-293" "REQ-38213-11.1.1-294"]
def sfi18c : String := "FFFF"
@[req "REQ-38213-11.1.1-295" "REQ-38213-11.1.1-296"]
def sfi18d : String := "FF"

@[req "REQ-38213-11.1.1-297" "REQ-38213-11.1.1-298" "REQ-38213-11.1.1-299" "REQ-38213-11.1.1-300"]
def sfi19a : String := "DFFF"
@[req "REQ-38213-11.1.1-301" "REQ-38213-11.1.1-302" "REQ-38213-11.1.1-303" "REQ-38213-11.1.1-304"]
def sfi19b : String := "FFFF"
@[req "REQ-38213-11.1.1-305" "REQ-38213-11.1.1-306" "REQ-38213-11.1.1-307" "REQ-38213-11.1.1-308"]
def sfi19c : String := "FFFF"
@[req "REQ-38213-11.1.1-309" "REQ-38213-11.1.1-310"]
def sfi19d : String := "FU"

@[req "REQ-38213-11.1.1-311" "REQ-38213-11.1.1-312" "REQ-38213-11.1.1-313" "REQ-38213-11.1.1-314"]
def sfi20a : String := "DDFF"
@[req "REQ-38213-11.1.1-315" "REQ-38213-11.1.1-316" "REQ-38213-11.1.1-317" "REQ-38213-11.1.1-318"]
def sfi20b : String := "FFFF"
@[req "REQ-38213-11.1.1-319" "REQ-38213-11.1.1-320" "REQ-38213-11.1.1-321" "REQ-38213-11.1.1-322"]
def sfi20c : String := "FFFF"
@[req "REQ-38213-11.1.1-323" "REQ-38213-11.1.1-324"]
def sfi20d : String := "FU"

@[req "REQ-38213-11.1.1-325" "REQ-38213-11.1.1-326" "REQ-38213-11.1.1-327" "REQ-38213-11.1.1-328"]
def sfi21a : String := "DDDF"
@[req "REQ-38213-11.1.1-329" "REQ-38213-11.1.1-330" "REQ-38213-11.1.1-331" "REQ-38213-11.1.1-332"]
def sfi21b : String := "FFFF"
@[req "REQ-38213-11.1.1-333" "REQ-38213-11.1.1-334" "REQ-38213-11.1.1-335" "REQ-38213-11.1.1-336"]
def sfi21c : String := "FFFF"
@[req "REQ-38213-11.1.1-337" "REQ-38213-11.1.1-338"]
def sfi21d : String := "FU"

@[req "REQ-38213-11.1.1-339" "REQ-38213-11.1.1-340" "REQ-38213-11.1.1-341" "REQ-38213-11.1.1-342"]
def sfi22a : String := "DFFF"
@[req "REQ-38213-11.1.1-343" "REQ-38213-11.1.1-344" "REQ-38213-11.1.1-345" "REQ-38213-11.1.1-346"]
def sfi22b : String := "FFFF"
@[req "REQ-38213-11.1.1-347" "REQ-38213-11.1.1-348" "REQ-38213-11.1.1-349" "REQ-38213-11.1.1-350"]
def sfi22c : String := "FFFF"
@[req "REQ-38213-11.1.1-351" "REQ-38213-11.1.1-352"]
def sfi22d : String := "UU"

@[req "REQ-38213-11.1.1-353" "REQ-38213-11.1.1-354" "REQ-38213-11.1.1-355" "REQ-38213-11.1.1-356"]
def sfi23a : String := "DDFF"
@[req "REQ-38213-11.1.1-357" "REQ-38213-11.1.1-358" "REQ-38213-11.1.1-359" "REQ-38213-11.1.1-360"]
def sfi23b : String := "FFFF"
@[req "REQ-38213-11.1.1-361" "REQ-38213-11.1.1-362" "REQ-38213-11.1.1-363" "REQ-38213-11.1.1-364"]
def sfi23c : String := "FFFF"
@[req "REQ-38213-11.1.1-365" "REQ-38213-11.1.1-366"]
def sfi23d : String := "UU"

@[req "REQ-38213-11.1.1-367" "REQ-38213-11.1.1-368" "REQ-38213-11.1.1-369" "REQ-38213-11.1.1-370"]
def sfi24a : String := "DDDF"
@[req "REQ-38213-11.1.1-371" "REQ-38213-11.1.1-372" "REQ-38213-11.1.1-373" "REQ-38213-11.1.1-374"]
def sfi24b : String := "FFFF"
@[req "REQ-38213-11.1.1-375" "REQ-38213-11.1.1-376" "REQ-38213-11.1.1-377" "REQ-38213-11.1.1-378"]
def sfi24c : String := "FFFF"
@[req "REQ-38213-11.1.1-379" "REQ-38213-11.1.1-380"]
def sfi24d : String := "UU"

@[req "REQ-38213-11.1.1-381" "REQ-38213-11.1.1-382" "REQ-38213-11.1.1-383" "REQ-38213-11.1.1-384"]
def sfi25a : String := "DFFF"
@[req "REQ-38213-11.1.1-385" "REQ-38213-11.1.1-386" "REQ-38213-11.1.1-387" "REQ-38213-11.1.1-388"]
def sfi25b : String := "FFFF"
@[req "REQ-38213-11.1.1-389" "REQ-38213-11.1.1-390" "REQ-38213-11.1.1-391" "REQ-38213-11.1.1-392"]
def sfi25c : String := "FFFU"
@[req "REQ-38213-11.1.1-393" "REQ-38213-11.1.1-394"]
def sfi25d : String := "UU"

@[req "REQ-38213-11.1.1-395" "REQ-38213-11.1.1-396" "REQ-38213-11.1.1-397" "REQ-38213-11.1.1-398"]
def sfi26a : String := "DDFF"
@[req "REQ-38213-11.1.1-399" "REQ-38213-11.1.1-400" "REQ-38213-11.1.1-401" "REQ-38213-11.1.1-402"]
def sfi26b : String := "FFFF"
@[req "REQ-38213-11.1.1-403" "REQ-38213-11.1.1-404" "REQ-38213-11.1.1-405" "REQ-38213-11.1.1-406"]
def sfi26c : String := "FFFU"
@[req "REQ-38213-11.1.1-407" "REQ-38213-11.1.1-408"]
def sfi26d : String := "UU"

@[req "REQ-38213-11.1.1-409" "REQ-38213-11.1.1-410" "REQ-38213-11.1.1-411" "REQ-38213-11.1.1-412"]
def sfi27a : String := "DDDF"
@[req "REQ-38213-11.1.1-413" "REQ-38213-11.1.1-414" "REQ-38213-11.1.1-415" "REQ-38213-11.1.1-416"]
def sfi27b : String := "FFFF"
@[req "REQ-38213-11.1.1-417" "REQ-38213-11.1.1-418" "REQ-38213-11.1.1-419" "REQ-38213-11.1.1-420"]
def sfi27c : String := "FFFU"
@[req "REQ-38213-11.1.1-421" "REQ-38213-11.1.1-422"]
def sfi27d : String := "UU"

@[req "REQ-38213-11.1.1-423" "REQ-38213-11.1.1-424" "REQ-38213-11.1.1-425" "REQ-38213-11.1.1-426"]
def sfi28a : String := "DDDD"
@[req "REQ-38213-11.1.1-427" "REQ-38213-11.1.1-428" "REQ-38213-11.1.1-429" "REQ-38213-11.1.1-430"]
def sfi28b : String := "DDDD"
@[req "REQ-38213-11.1.1-431" "REQ-38213-11.1.1-432" "REQ-38213-11.1.1-433" "REQ-38213-11.1.1-434"]
def sfi28c : String := "DDDD"
@[req "REQ-38213-11.1.1-435" "REQ-38213-11.1.1-436"]
def sfi28d : String := "FU"

@[req "REQ-38213-11.1.1-437" "REQ-38213-11.1.1-438" "REQ-38213-11.1.1-439" "REQ-38213-11.1.1-440"]
def sfi29a : String := "DDDD"
@[req "REQ-38213-11.1.1-441" "REQ-38213-11.1.1-442" "REQ-38213-11.1.1-443" "REQ-38213-11.1.1-444"]
def sfi29b : String := "DDDD"
@[req "REQ-38213-11.1.1-445" "REQ-38213-11.1.1-446" "REQ-38213-11.1.1-447" "REQ-38213-11.1.1-448"]
def sfi29c : String := "DDDF"
@[req "REQ-38213-11.1.1-449" "REQ-38213-11.1.1-450"]
def sfi29d : String := "FU"

@[req "REQ-38213-11.1.1-451" "REQ-38213-11.1.1-452" "REQ-38213-11.1.1-453" "REQ-38213-11.1.1-454"]
def sfi30a : String := "DDDD"
@[req "REQ-38213-11.1.1-455" "REQ-38213-11.1.1-456" "REQ-38213-11.1.1-457" "REQ-38213-11.1.1-458"]
def sfi30b : String := "DDDD"
@[req "REQ-38213-11.1.1-459" "REQ-38213-11.1.1-460" "REQ-38213-11.1.1-461" "REQ-38213-11.1.1-462"]
def sfi30c : String := "DDFF"
@[req "REQ-38213-11.1.1-463" "REQ-38213-11.1.1-464"]
def sfi30d : String := "FU"

@[req "REQ-38213-11.1.1-465" "REQ-38213-11.1.1-466" "REQ-38213-11.1.1-467" "REQ-38213-11.1.1-468"]
def sfi31a : String := "DDDD"
@[req "REQ-38213-11.1.1-469" "REQ-38213-11.1.1-470" "REQ-38213-11.1.1-471" "REQ-38213-11.1.1-472"]
def sfi31b : String := "DDDD"
@[req "REQ-38213-11.1.1-473" "REQ-38213-11.1.1-474" "REQ-38213-11.1.1-475" "REQ-38213-11.1.1-476"]
def sfi31c : String := "DDDF"
@[req "REQ-38213-11.1.1-477" "REQ-38213-11.1.1-478"]
def sfi31d : String := "UU"

@[req "REQ-38213-11.1.1-479" "REQ-38213-11.1.1-480" "REQ-38213-11.1.1-481" "REQ-38213-11.1.1-482"]
def sfi32a : String := "DDDD"
@[req "REQ-38213-11.1.1-483" "REQ-38213-11.1.1-484" "REQ-38213-11.1.1-485" "REQ-38213-11.1.1-486"]
def sfi32b : String := "DDDD"
@[req "REQ-38213-11.1.1-487" "REQ-38213-11.1.1-488" "REQ-38213-11.1.1-489" "REQ-38213-11.1.1-490"]
def sfi32c : String := "DDFF"
@[req "REQ-38213-11.1.1-491" "REQ-38213-11.1.1-492"]
def sfi32d : String := "UU"

@[req "REQ-38213-11.1.1-493" "REQ-38213-11.1.1-494" "REQ-38213-11.1.1-495" "REQ-38213-11.1.1-496"]
def sfi33a : String := "DDDD"
@[req "REQ-38213-11.1.1-497" "REQ-38213-11.1.1-498" "REQ-38213-11.1.1-499" "REQ-38213-11.1.1-500"]
def sfi33b : String := "DDDD"
@[req "REQ-38213-11.1.1-501" "REQ-38213-11.1.1-502" "REQ-38213-11.1.1-503" "REQ-38213-11.1.1-504"]
def sfi33c : String := "DFFF"
@[req "REQ-38213-11.1.1-505" "REQ-38213-11.1.1-506"]
def sfi33d : String := "UU"

@[req "REQ-38213-11.1.1-507" "REQ-38213-11.1.1-508" "REQ-38213-11.1.1-509" "REQ-38213-11.1.1-510"]
def sfi34a : String := "DFUU"
@[req "REQ-38213-11.1.1-511" "REQ-38213-11.1.1-512" "REQ-38213-11.1.1-513" "REQ-38213-11.1.1-514"]
def sfi34b : String := "UUUU"
@[req "REQ-38213-11.1.1-515" "REQ-38213-11.1.1-516" "REQ-38213-11.1.1-517" "REQ-38213-11.1.1-518"]
def sfi34c : String := "UUUU"
@[req "REQ-38213-11.1.1-519" "REQ-38213-11.1.1-520"]
def sfi34d : String := "UU"

@[req "REQ-38213-11.1.1-521" "REQ-38213-11.1.1-522" "REQ-38213-11.1.1-523" "REQ-38213-11.1.1-524"]
def sfi35a : String := "DDFU"
@[req "REQ-38213-11.1.1-525" "REQ-38213-11.1.1-526" "REQ-38213-11.1.1-527" "REQ-38213-11.1.1-528"]
def sfi35b : String := "UUUU"
@[req "REQ-38213-11.1.1-529" "REQ-38213-11.1.1-530" "REQ-38213-11.1.1-531" "REQ-38213-11.1.1-532"]
def sfi35c : String := "UUUU"
@[req "REQ-38213-11.1.1-533" "REQ-38213-11.1.1-534"]
def sfi35d : String := "UU"

@[req "REQ-38213-11.1.1-535" "REQ-38213-11.1.1-536" "REQ-38213-11.1.1-537" "REQ-38213-11.1.1-538"]
def sfi36a : String := "DDDF"
@[req "REQ-38213-11.1.1-539" "REQ-38213-11.1.1-540" "REQ-38213-11.1.1-541" "REQ-38213-11.1.1-542"]
def sfi36b : String := "UUUU"
@[req "REQ-38213-11.1.1-543" "REQ-38213-11.1.1-544" "REQ-38213-11.1.1-545" "REQ-38213-11.1.1-546"]
def sfi36c : String := "UUUU"
@[req "REQ-38213-11.1.1-547" "REQ-38213-11.1.1-548"]
def sfi36d : String := "UU"

@[req "REQ-38213-11.1.1-549" "REQ-38213-11.1.1-550" "REQ-38213-11.1.1-551" "REQ-38213-11.1.1-552"]
def sfi37a : String := "DFFU"
@[req "REQ-38213-11.1.1-553" "REQ-38213-11.1.1-554" "REQ-38213-11.1.1-555" "REQ-38213-11.1.1-556"]
def sfi37b : String := "UUUU"
@[req "REQ-38213-11.1.1-557" "REQ-38213-11.1.1-558" "REQ-38213-11.1.1-559" "REQ-38213-11.1.1-560"]
def sfi37c : String := "UUUU"
@[req "REQ-38213-11.1.1-561" "REQ-38213-11.1.1-562"]
def sfi37d : String := "UU"

@[req "REQ-38213-11.1.1-563" "REQ-38213-11.1.1-564" "REQ-38213-11.1.1-565" "REQ-38213-11.1.1-566"]
def sfi38a : String := "DDFF"
@[req "REQ-38213-11.1.1-567" "REQ-38213-11.1.1-568" "REQ-38213-11.1.1-569" "REQ-38213-11.1.1-570"]
def sfi38b : String := "UUUU"
@[req "REQ-38213-11.1.1-571" "REQ-38213-11.1.1-572" "REQ-38213-11.1.1-573" "REQ-38213-11.1.1-574"]
def sfi38c : String := "UUUU"
@[req "REQ-38213-11.1.1-575" "REQ-38213-11.1.1-576"]
def sfi38d : String := "UU"

@[req "REQ-38213-11.1.1-577" "REQ-38213-11.1.1-578" "REQ-38213-11.1.1-579" "REQ-38213-11.1.1-580"]
def sfi39a : String := "DDDF"
@[req "REQ-38213-11.1.1-581" "REQ-38213-11.1.1-582" "REQ-38213-11.1.1-583" "REQ-38213-11.1.1-584"]
def sfi39b : String := "FUUU"
@[req "REQ-38213-11.1.1-585" "REQ-38213-11.1.1-586" "REQ-38213-11.1.1-587" "REQ-38213-11.1.1-588"]
def sfi39c : String := "UUUU"
@[req "REQ-38213-11.1.1-589" "REQ-38213-11.1.1-590"]
def sfi39d : String := "UU"

@[req "REQ-38213-11.1.1-591" "REQ-38213-11.1.1-592" "REQ-38213-11.1.1-593" "REQ-38213-11.1.1-594"]
def sfi40a : String := "DFFF"
@[req "REQ-38213-11.1.1-595" "REQ-38213-11.1.1-596" "REQ-38213-11.1.1-597" "REQ-38213-11.1.1-598"]
def sfi40b : String := "UUUU"
@[req "REQ-38213-11.1.1-599" "REQ-38213-11.1.1-600" "REQ-38213-11.1.1-601" "REQ-38213-11.1.1-602"]
def sfi40c : String := "UUUU"
@[req "REQ-38213-11.1.1-603" "REQ-38213-11.1.1-604"]
def sfi40d : String := "UU"

@[req "REQ-38213-11.1.1-605" "REQ-38213-11.1.1-606" "REQ-38213-11.1.1-607" "REQ-38213-11.1.1-608"]
def sfi41a : String := "DDFF"
@[req "REQ-38213-11.1.1-609" "REQ-38213-11.1.1-610" "REQ-38213-11.1.1-611" "REQ-38213-11.1.1-612"]
def sfi41b : String := "FUUU"
@[req "REQ-38213-11.1.1-613" "REQ-38213-11.1.1-614" "REQ-38213-11.1.1-615" "REQ-38213-11.1.1-616"]
def sfi41c : String := "UUUU"
@[req "REQ-38213-11.1.1-617" "REQ-38213-11.1.1-618"]
def sfi41d : String := "UU"

@[req "REQ-38213-11.1.1-619" "REQ-38213-11.1.1-620" "REQ-38213-11.1.1-621" "REQ-38213-11.1.1-622"]
def sfi42a : String := "DDDF"
@[req "REQ-38213-11.1.1-623" "REQ-38213-11.1.1-624" "REQ-38213-11.1.1-625" "REQ-38213-11.1.1-626"]
def sfi42b : String := "FFUU"
@[req "REQ-38213-11.1.1-627" "REQ-38213-11.1.1-628" "REQ-38213-11.1.1-629" "REQ-38213-11.1.1-630"]
def sfi42c : String := "UUUU"
@[req "REQ-38213-11.1.1-631" "REQ-38213-11.1.1-632"]
def sfi42d : String := "UU"

@[req "REQ-38213-11.1.1-633" "REQ-38213-11.1.1-634" "REQ-38213-11.1.1-635" "REQ-38213-11.1.1-636"]
def sfi43a : String := "DDDD"
@[req "REQ-38213-11.1.1-637" "REQ-38213-11.1.1-638" "REQ-38213-11.1.1-639" "REQ-38213-11.1.1-640"]
def sfi43b : String := "DDDD"
@[req "REQ-38213-11.1.1-641" "REQ-38213-11.1.1-642" "REQ-38213-11.1.1-643" "REQ-38213-11.1.1-644"]
def sfi43c : String := "DFFF"
@[req "REQ-38213-11.1.1-645" "REQ-38213-11.1.1-646"]
def sfi43d : String := "FU"

@[req "REQ-38213-11.1.1-647" "REQ-38213-11.1.1-648" "REQ-38213-11.1.1-649" "REQ-38213-11.1.1-650"]
def sfi44a : String := "DDDD"
@[req "REQ-38213-11.1.1-651" "REQ-38213-11.1.1-652" "REQ-38213-11.1.1-653" "REQ-38213-11.1.1-654"]
def sfi44b : String := "DDFF"
@[req "REQ-38213-11.1.1-655" "REQ-38213-11.1.1-656" "REQ-38213-11.1.1-657" "REQ-38213-11.1.1-658"]
def sfi44c : String := "FFFF"
@[req "REQ-38213-11.1.1-659" "REQ-38213-11.1.1-660"]
def sfi44d : String := "UU"

@[req "REQ-38213-11.1.1-661" "REQ-38213-11.1.1-662" "REQ-38213-11.1.1-663" "REQ-38213-11.1.1-664"]
def sfi45a : String := "DDDD"
@[req "REQ-38213-11.1.1-665" "REQ-38213-11.1.1-666" "REQ-38213-11.1.1-667" "REQ-38213-11.1.1-668"]
def sfi45b : String := "DDFF"
@[req "REQ-38213-11.1.1-669" "REQ-38213-11.1.1-670" "REQ-38213-11.1.1-671" "REQ-38213-11.1.1-672"]
def sfi45c : String := "UUUU"
@[req "REQ-38213-11.1.1-673" "REQ-38213-11.1.1-674"]
def sfi45d : String := "UU"

@[req "REQ-38213-11.1.1-675" "REQ-38213-11.1.1-676" "REQ-38213-11.1.1-677" "REQ-38213-11.1.1-678"]
def sfi46a : String := "DDDD"
@[req "REQ-38213-11.1.1-679" "REQ-38213-11.1.1-680" "REQ-38213-11.1.1-681" "REQ-38213-11.1.1-682"]
def sfi46b : String := "DFUD"
@[req "REQ-38213-11.1.1-683" "REQ-38213-11.1.1-684" "REQ-38213-11.1.1-685" "REQ-38213-11.1.1-686"]
def sfi46c : String := "DDDD"
@[req "REQ-38213-11.1.1-687" "REQ-38213-11.1.1-688"]
def sfi46d : String := "FU"

@[req "REQ-38213-11.1.1-689" "REQ-38213-11.1.1-690" "REQ-38213-11.1.1-691" "REQ-38213-11.1.1-692"]
def sfi47a : String := "DDFU"
@[req "REQ-38213-11.1.1-693" "REQ-38213-11.1.1-694" "REQ-38213-11.1.1-695" "REQ-38213-11.1.1-696"]
def sfi47b : String := "UUUD"
@[req "REQ-38213-11.1.1-697" "REQ-38213-11.1.1-698" "REQ-38213-11.1.1-699" "REQ-38213-11.1.1-700"]
def sfi47c : String := "DFUU"
@[req "REQ-38213-11.1.1-701" "REQ-38213-11.1.1-702"]
def sfi47d : String := "UU"

@[req "REQ-38213-11.1.1-703" "REQ-38213-11.1.1-704" "REQ-38213-11.1.1-705" "REQ-38213-11.1.1-706"]
def sfi48a : String := "DFUU"
@[req "REQ-38213-11.1.1-707" "REQ-38213-11.1.1-708" "REQ-38213-11.1.1-709" "REQ-38213-11.1.1-710"]
def sfi48b : String := "UUUD"
@[req "REQ-38213-11.1.1-711" "REQ-38213-11.1.1-712" "REQ-38213-11.1.1-713" "REQ-38213-11.1.1-714"]
def sfi48c : String := "FUUU"
@[req "REQ-38213-11.1.1-715" "REQ-38213-11.1.1-716"]
def sfi48d : String := "UU"

@[req "REQ-38213-11.1.1-717" "REQ-38213-11.1.1-718" "REQ-38213-11.1.1-719" "REQ-38213-11.1.1-720"]
def sfi49a : String := "DDDD"
@[req "REQ-38213-11.1.1-721" "REQ-38213-11.1.1-722" "REQ-38213-11.1.1-723" "REQ-38213-11.1.1-724"]
def sfi49b : String := "FFUD"
@[req "REQ-38213-11.1.1-725" "REQ-38213-11.1.1-726" "REQ-38213-11.1.1-727" "REQ-38213-11.1.1-728"]
def sfi49c : String := "DDDF"
@[req "REQ-38213-11.1.1-729" "REQ-38213-11.1.1-730"]
def sfi49d : String := "FU"

@[req "REQ-38213-11.1.1-731" "REQ-38213-11.1.1-732" "REQ-38213-11.1.1-733" "REQ-38213-11.1.1-734"]
def sfi50a : String := "DDFF"
@[req "REQ-38213-11.1.1-735" "REQ-38213-11.1.1-736" "REQ-38213-11.1.1-737" "REQ-38213-11.1.1-738"]
def sfi50b : String := "UUUD"
@[req "REQ-38213-11.1.1-739" "REQ-38213-11.1.1-740" "REQ-38213-11.1.1-741" "REQ-38213-11.1.1-742"]
def sfi50c : String := "DFFU"
@[req "REQ-38213-11.1.1-743" "REQ-38213-11.1.1-744"]
def sfi50d : String := "UU"

@[req "REQ-38213-11.1.1-745" "REQ-38213-11.1.1-746" "REQ-38213-11.1.1-747" "REQ-38213-11.1.1-748"]
def sfi51a : String := "DFFU"
@[req "REQ-38213-11.1.1-749" "REQ-38213-11.1.1-750" "REQ-38213-11.1.1-751" "REQ-38213-11.1.1-752"]
def sfi51b : String := "UUUD"
@[req "REQ-38213-11.1.1-753" "REQ-38213-11.1.1-754" "REQ-38213-11.1.1-755" "REQ-38213-11.1.1-756"]
def sfi51c : String := "FFUU"
@[req "REQ-38213-11.1.1-757" "REQ-38213-11.1.1-758"]
def sfi51d : String := "UU"

@[req "REQ-38213-11.1.1-759" "REQ-38213-11.1.1-760" "REQ-38213-11.1.1-761" "REQ-38213-11.1.1-762"]
def sfi52a : String := "DFFF"
@[req "REQ-38213-11.1.1-763" "REQ-38213-11.1.1-764" "REQ-38213-11.1.1-765" "REQ-38213-11.1.1-766"]
def sfi52b : String := "FFUD"
@[req "REQ-38213-11.1.1-767" "REQ-38213-11.1.1-768" "REQ-38213-11.1.1-769" "REQ-38213-11.1.1-770"]
def sfi52c : String := "FFFF"
@[req "REQ-38213-11.1.1-771" "REQ-38213-11.1.1-772"]
def sfi52d : String := "FU"

@[req "REQ-38213-11.1.1-773" "REQ-38213-11.1.1-774" "REQ-38213-11.1.1-775" "REQ-38213-11.1.1-776"]
def sfi53a : String := "DDFF"
@[req "REQ-38213-11.1.1-777" "REQ-38213-11.1.1-778" "REQ-38213-11.1.1-779" "REQ-38213-11.1.1-780"]
def sfi53b : String := "FFUD"
@[req "REQ-38213-11.1.1-781" "REQ-38213-11.1.1-782" "REQ-38213-11.1.1-783" "REQ-38213-11.1.1-784"]
def sfi53c : String := "DFFF"
@[req "REQ-38213-11.1.1-785" "REQ-38213-11.1.1-786"]
def sfi53d : String := "FU"

@[req "REQ-38213-11.1.1-787" "REQ-38213-11.1.1-788" "REQ-38213-11.1.1-789" "REQ-38213-11.1.1-790"]
def sfi54a : String := "FFFF"
@[req "REQ-38213-11.1.1-791" "REQ-38213-11.1.1-792" "REQ-38213-11.1.1-793" "REQ-38213-11.1.1-794"]
def sfi54b : String := "FFFD"
@[req "REQ-38213-11.1.1-795" "REQ-38213-11.1.1-796" "REQ-38213-11.1.1-797" "REQ-38213-11.1.1-798"]
def sfi54c : String := "DDDD"
@[req "REQ-38213-11.1.1-799" "REQ-38213-11.1.1-800"]
def sfi54d : String := "DD"

@[req "REQ-38213-11.1.1-801" "REQ-38213-11.1.1-802" "REQ-38213-11.1.1-803" "REQ-38213-11.1.1-804"]
def sfi55a : String := "DDFF"
@[req "REQ-38213-11.1.1-805" "REQ-38213-11.1.1-806" "REQ-38213-11.1.1-807" "REQ-38213-11.1.1-808"]
def sfi55b : String := "FUUU"
@[req "REQ-38213-11.1.1-809" "REQ-38213-11.1.1-810" "REQ-38213-11.1.1-811" "REQ-38213-11.1.1-812"]
def sfi55c : String := "DDDD"
@[req "REQ-38213-11.1.1-813" "REQ-38213-11.1.1-814"]
def sfi55d : String := "DD"

/-- The 56 rows of the table, one string of fourteen symbols per slot format. -/
def sfiRowStrings : List String := [
  sfi00a ++ sfi00b ++ sfi00c ++ sfi00d,
  sfi01a ++ sfi01b ++ sfi01c ++ sfi01d,
  sfi02a ++ sfi02b ++ sfi02c ++ sfi02d,
  sfi03a ++ sfi03b ++ sfi03c ++ sfi03d,
  sfi04a ++ sfi04b ++ sfi04c ++ sfi04d,
  sfi05a ++ sfi05b ++ sfi05c ++ sfi05d,
  sfi06a ++ sfi06b ++ sfi06c ++ sfi06d,
  sfi07a ++ sfi07b ++ sfi07c ++ sfi07d,
  sfi08a ++ sfi08b ++ sfi08c ++ sfi08d,
  sfi09a ++ sfi09b ++ sfi09c ++ sfi09d,
  sfi10a ++ sfi10b ++ sfi10c ++ sfi10d,
  sfi11a ++ sfi11b ++ sfi11c ++ sfi11d,
  sfi12a ++ sfi12b ++ sfi12c ++ sfi12d,
  sfi13a ++ sfi13b ++ sfi13c ++ sfi13d,
  sfi14a ++ sfi14b ++ sfi14c ++ sfi14d,
  sfi15a ++ sfi15b ++ sfi15c ++ sfi15d,
  sfi16a ++ sfi16b ++ sfi16c ++ sfi16d,
  sfi17a ++ sfi17b ++ sfi17c ++ sfi17d,
  sfi18a ++ sfi18b ++ sfi18c ++ sfi18d,
  sfi19a ++ sfi19b ++ sfi19c ++ sfi19d,
  sfi20a ++ sfi20b ++ sfi20c ++ sfi20d,
  sfi21a ++ sfi21b ++ sfi21c ++ sfi21d,
  sfi22a ++ sfi22b ++ sfi22c ++ sfi22d,
  sfi23a ++ sfi23b ++ sfi23c ++ sfi23d,
  sfi24a ++ sfi24b ++ sfi24c ++ sfi24d,
  sfi25a ++ sfi25b ++ sfi25c ++ sfi25d,
  sfi26a ++ sfi26b ++ sfi26c ++ sfi26d,
  sfi27a ++ sfi27b ++ sfi27c ++ sfi27d,
  sfi28a ++ sfi28b ++ sfi28c ++ sfi28d,
  sfi29a ++ sfi29b ++ sfi29c ++ sfi29d,
  sfi30a ++ sfi30b ++ sfi30c ++ sfi30d,
  sfi31a ++ sfi31b ++ sfi31c ++ sfi31d,
  sfi32a ++ sfi32b ++ sfi32c ++ sfi32d,
  sfi33a ++ sfi33b ++ sfi33c ++ sfi33d,
  sfi34a ++ sfi34b ++ sfi34c ++ sfi34d,
  sfi35a ++ sfi35b ++ sfi35c ++ sfi35d,
  sfi36a ++ sfi36b ++ sfi36c ++ sfi36d,
  sfi37a ++ sfi37b ++ sfi37c ++ sfi37d,
  sfi38a ++ sfi38b ++ sfi38c ++ sfi38d,
  sfi39a ++ sfi39b ++ sfi39c ++ sfi39d,
  sfi40a ++ sfi40b ++ sfi40c ++ sfi40d,
  sfi41a ++ sfi41b ++ sfi41c ++ sfi41d,
  sfi42a ++ sfi42b ++ sfi42c ++ sfi42d,
  sfi43a ++ sfi43b ++ sfi43c ++ sfi43d,
  sfi44a ++ sfi44b ++ sfi44c ++ sfi44d,
  sfi45a ++ sfi45b ++ sfi45c ++ sfi45d,
  sfi46a ++ sfi46b ++ sfi46c ++ sfi46d,
  sfi47a ++ sfi47b ++ sfi47c ++ sfi47d,
  sfi48a ++ sfi48b ++ sfi48c ++ sfi48d,
  sfi49a ++ sfi49b ++ sfi49c ++ sfi49d,
  sfi50a ++ sfi50b ++ sfi50c ++ sfi50d,
  sfi51a ++ sfi51b ++ sfi51c ++ sfi51d,
  sfi52a ++ sfi52b ++ sfi52c ++ sfi52d,
  sfi53a ++ sfi53b ++ sfi53c ++ sfi53d,
  sfi54a ++ sfi54b ++ sfi54c ++ sfi54d,
  sfi55a ++ sfi55b ++ sfi55c ++ sfi55d]

end FiveGLean.TS38213.SlotFormat
