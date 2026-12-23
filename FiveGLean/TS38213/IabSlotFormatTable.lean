/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 Table 14-2: additional slot formats for an IAB-MT

The table cells, four symbols per declaration (two for the last group of a row), so that
every cell is traced to the declaration that holds its value. `isf<f><g>` is group `g`
of slot format `f`. `iabRowStrings` puts the groups back together for formats 56 to 96.
-/

namespace FiveGLean.TS38213.Iab

@[req "REQ-38213-14-055" "REQ-38213-14-056" "REQ-38213-14-057" "REQ-38213-14-058"]
def isf56a : String := "UUUU"
@[req "REQ-38213-14-059" "REQ-38213-14-060" "REQ-38213-14-061" "REQ-38213-14-062"]
def isf56b : String := "UUUU"
@[req "REQ-38213-14-063" "REQ-38213-14-064" "REQ-38213-14-065" "REQ-38213-14-066"]
def isf56c : String := "UUUU"
@[req "REQ-38213-14-067" "REQ-38213-14-068"]
def isf56d : String := "UF"

@[req "REQ-38213-14-069" "REQ-38213-14-070" "REQ-38213-14-071" "REQ-38213-14-072"]
def isf57a : String := "UUUU"
@[req "REQ-38213-14-073" "REQ-38213-14-074" "REQ-38213-14-075" "REQ-38213-14-076"]
def isf57b : String := "UUUU"
@[req "REQ-38213-14-077" "REQ-38213-14-078" "REQ-38213-14-079" "REQ-38213-14-080"]
def isf57c : String := "UUUU"
@[req "REQ-38213-14-081" "REQ-38213-14-082"]
def isf57d : String := "FF"

@[req "REQ-38213-14-083" "REQ-38213-14-084" "REQ-38213-14-085" "REQ-38213-14-086"]
def isf58a : String := "UUUU"
@[req "REQ-38213-14-087" "REQ-38213-14-088" "REQ-38213-14-089" "REQ-38213-14-090"]
def isf58b : String := "UUUU"
@[req "REQ-38213-14-091" "REQ-38213-14-092" "REQ-38213-14-093" "REQ-38213-14-094"]
def isf58c : String := "UUUF"
@[req "REQ-38213-14-095" "REQ-38213-14-096"]
def isf58d : String := "FF"

@[req "REQ-38213-14-097" "REQ-38213-14-098" "REQ-38213-14-099" "REQ-38213-14-100"]
def isf59a : String := "UUUU"
@[req "REQ-38213-14-101" "REQ-38213-14-102" "REQ-38213-14-103" "REQ-38213-14-104"]
def isf59b : String := "UUUU"
@[req "REQ-38213-14-105" "REQ-38213-14-106" "REQ-38213-14-107" "REQ-38213-14-108"]
def isf59c : String := "UUFF"
@[req "REQ-38213-14-109" "REQ-38213-14-110"]
def isf59d : String := "FF"

@[req "REQ-38213-14-111" "REQ-38213-14-112" "REQ-38213-14-113" "REQ-38213-14-114"]
def isf60a : String := "UUUU"
@[req "REQ-38213-14-115" "REQ-38213-14-116" "REQ-38213-14-117" "REQ-38213-14-118"]
def isf60b : String := "UUUU"
@[req "REQ-38213-14-119" "REQ-38213-14-120" "REQ-38213-14-121" "REQ-38213-14-122"]
def isf60c : String := "UFFF"
@[req "REQ-38213-14-123" "REQ-38213-14-124"]
def isf60d : String := "FF"

@[req "REQ-38213-14-125" "REQ-38213-14-126" "REQ-38213-14-127" "REQ-38213-14-128"]
def isf61a : String := "UUUU"
@[req "REQ-38213-14-129" "REQ-38213-14-130" "REQ-38213-14-131" "REQ-38213-14-132"]
def isf61b : String := "UUUU"
@[req "REQ-38213-14-133" "REQ-38213-14-134" "REQ-38213-14-135" "REQ-38213-14-136"]
def isf61c : String := "FFFF"
@[req "REQ-38213-14-137" "REQ-38213-14-138"]
def isf61d : String := "FF"

@[req "REQ-38213-14-139" "REQ-38213-14-140" "REQ-38213-14-141" "REQ-38213-14-142"]
def isf62a : String := "UUUU"
@[req "REQ-38213-14-143" "REQ-38213-14-144" "REQ-38213-14-145" "REQ-38213-14-146"]
def isf62b : String := "UUUF"
@[req "REQ-38213-14-147" "REQ-38213-14-148" "REQ-38213-14-149" "REQ-38213-14-150"]
def isf62c : String := "FFFF"
@[req "REQ-38213-14-151" "REQ-38213-14-152"]
def isf62d : String := "FF"

@[req "REQ-38213-14-153" "REQ-38213-14-154" "REQ-38213-14-155" "REQ-38213-14-156"]
def isf63a : String := "UUUU"
@[req "REQ-38213-14-157" "REQ-38213-14-158" "REQ-38213-14-159" "REQ-38213-14-160"]
def isf63b : String := "UUFF"
@[req "REQ-38213-14-161" "REQ-38213-14-162" "REQ-38213-14-163" "REQ-38213-14-164"]
def isf63c : String := "FFFF"
@[req "REQ-38213-14-165" "REQ-38213-14-166"]
def isf63d : String := "FF"

@[req "REQ-38213-14-167" "REQ-38213-14-168" "REQ-38213-14-169" "REQ-38213-14-170"]
def isf64a : String := "UUUU"
@[req "REQ-38213-14-171" "REQ-38213-14-172" "REQ-38213-14-173" "REQ-38213-14-174"]
def isf64b : String := "UFFF"
@[req "REQ-38213-14-175" "REQ-38213-14-176" "REQ-38213-14-177" "REQ-38213-14-178"]
def isf64c : String := "FFFF"
@[req "REQ-38213-14-179" "REQ-38213-14-180"]
def isf64d : String := "FF"

@[req "REQ-38213-14-181" "REQ-38213-14-182" "REQ-38213-14-183" "REQ-38213-14-184"]
def isf65a : String := "UUUU"
@[req "REQ-38213-14-185" "REQ-38213-14-186" "REQ-38213-14-187" "REQ-38213-14-188"]
def isf65b : String := "FFFF"
@[req "REQ-38213-14-189" "REQ-38213-14-190" "REQ-38213-14-191" "REQ-38213-14-192"]
def isf65c : String := "FFFF"
@[req "REQ-38213-14-193" "REQ-38213-14-194"]
def isf65d : String := "FF"

@[req "REQ-38213-14-195" "REQ-38213-14-196" "REQ-38213-14-197" "REQ-38213-14-198"]
def isf66a : String := "UUUF"
@[req "REQ-38213-14-199" "REQ-38213-14-200" "REQ-38213-14-201" "REQ-38213-14-202"]
def isf66b : String := "FFFF"
@[req "REQ-38213-14-203" "REQ-38213-14-204" "REQ-38213-14-205" "REQ-38213-14-206"]
def isf66c : String := "FFFF"
@[req "REQ-38213-14-207" "REQ-38213-14-208"]
def isf66d : String := "FF"

@[req "REQ-38213-14-209" "REQ-38213-14-210" "REQ-38213-14-211" "REQ-38213-14-212"]
def isf67a : String := "UUFF"
@[req "REQ-38213-14-213" "REQ-38213-14-214" "REQ-38213-14-215" "REQ-38213-14-216"]
def isf67b : String := "FFFF"
@[req "REQ-38213-14-217" "REQ-38213-14-218" "REQ-38213-14-219" "REQ-38213-14-220"]
def isf67c : String := "FFFF"
@[req "REQ-38213-14-221" "REQ-38213-14-222"]
def isf67d : String := "FF"

@[req "REQ-38213-14-223" "REQ-38213-14-224" "REQ-38213-14-225" "REQ-38213-14-226"]
def isf68a : String := "UFFF"
@[req "REQ-38213-14-227" "REQ-38213-14-228" "REQ-38213-14-229" "REQ-38213-14-230"]
def isf68b : String := "FFFF"
@[req "REQ-38213-14-231" "REQ-38213-14-232" "REQ-38213-14-233" "REQ-38213-14-234"]
def isf68c : String := "FFFF"
@[req "REQ-38213-14-235" "REQ-38213-14-236"]
def isf68d : String := "FF"

@[req "REQ-38213-14-237" "REQ-38213-14-238" "REQ-38213-14-239" "REQ-38213-14-240"]
def isf69a : String := "UFFF"
@[req "REQ-38213-14-241" "REQ-38213-14-242" "REQ-38213-14-243" "REQ-38213-14-244"]
def isf69b : String := "FFFF"
@[req "REQ-38213-14-245" "REQ-38213-14-246" "REQ-38213-14-247" "REQ-38213-14-248"]
def isf69c : String := "FFFF"
@[req "REQ-38213-14-249" "REQ-38213-14-250"]
def isf69d : String := "FD"

@[req "REQ-38213-14-251" "REQ-38213-14-252" "REQ-38213-14-253" "REQ-38213-14-254"]
def isf70a : String := "UUFF"
@[req "REQ-38213-14-255" "REQ-38213-14-256" "REQ-38213-14-257" "REQ-38213-14-258"]
def isf70b : String := "FFFF"
@[req "REQ-38213-14-259" "REQ-38213-14-260" "REQ-38213-14-261" "REQ-38213-14-262"]
def isf70c : String := "FFFF"
@[req "REQ-38213-14-263" "REQ-38213-14-264"]
def isf70d : String := "FD"

@[req "REQ-38213-14-265" "REQ-38213-14-266" "REQ-38213-14-267" "REQ-38213-14-268"]
def isf71a : String := "UUUF"
@[req "REQ-38213-14-269" "REQ-38213-14-270" "REQ-38213-14-271" "REQ-38213-14-272"]
def isf71b : String := "FFFF"
@[req "REQ-38213-14-273" "REQ-38213-14-274" "REQ-38213-14-275" "REQ-38213-14-276"]
def isf71c : String := "FFFF"
@[req "REQ-38213-14-277" "REQ-38213-14-278"]
def isf71d : String := "FD"

@[req "REQ-38213-14-279" "REQ-38213-14-280" "REQ-38213-14-281" "REQ-38213-14-282"]
def isf72a : String := "UFFF"
@[req "REQ-38213-14-283" "REQ-38213-14-284" "REQ-38213-14-285" "REQ-38213-14-286"]
def isf72b : String := "FFFF"
@[req "REQ-38213-14-287" "REQ-38213-14-288" "REQ-38213-14-289" "REQ-38213-14-290"]
def isf72c : String := "FFFF"
@[req "REQ-38213-14-291" "REQ-38213-14-292"]
def isf72d : String := "DD"

@[req "REQ-38213-14-293" "REQ-38213-14-294" "REQ-38213-14-295" "REQ-38213-14-296"]
def isf73a : String := "UUFF"
@[req "REQ-38213-14-297" "REQ-38213-14-298" "REQ-38213-14-299" "REQ-38213-14-300"]
def isf73b : String := "FFFF"
@[req "REQ-38213-14-301" "REQ-38213-14-302" "REQ-38213-14-303" "REQ-38213-14-304"]
def isf73c : String := "FFFF"
@[req "REQ-38213-14-305" "REQ-38213-14-306"]
def isf73d : String := "DD"

@[req "REQ-38213-14-307" "REQ-38213-14-308" "REQ-38213-14-309" "REQ-38213-14-310"]
def isf74a : String := "UUUF"
@[req "REQ-38213-14-311" "REQ-38213-14-312" "REQ-38213-14-313" "REQ-38213-14-314"]
def isf74b : String := "FFFF"
@[req "REQ-38213-14-315" "REQ-38213-14-316" "REQ-38213-14-317" "REQ-38213-14-318"]
def isf74c : String := "FFFF"
@[req "REQ-38213-14-319" "REQ-38213-14-320"]
def isf74d : String := "DD"

@[req "REQ-38213-14-321" "REQ-38213-14-322" "REQ-38213-14-323" "REQ-38213-14-324"]
def isf75a : String := "UFFF"
@[req "REQ-38213-14-325" "REQ-38213-14-326" "REQ-38213-14-327" "REQ-38213-14-328"]
def isf75b : String := "FFFF"
@[req "REQ-38213-14-329" "REQ-38213-14-330" "REQ-38213-14-331" "REQ-38213-14-332"]
def isf75c : String := "FFFD"
@[req "REQ-38213-14-333" "REQ-38213-14-334"]
def isf75d : String := "DD"

@[req "REQ-38213-14-335" "REQ-38213-14-336" "REQ-38213-14-337" "REQ-38213-14-338"]
def isf76a : String := "UUFF"
@[req "REQ-38213-14-339" "REQ-38213-14-340" "REQ-38213-14-341" "REQ-38213-14-342"]
def isf76b : String := "FFFF"
@[req "REQ-38213-14-343" "REQ-38213-14-344" "REQ-38213-14-345" "REQ-38213-14-346"]
def isf76c : String := "FFFD"
@[req "REQ-38213-14-347" "REQ-38213-14-348"]
def isf76d : String := "DD"

@[req "REQ-38213-14-349" "REQ-38213-14-350" "REQ-38213-14-351" "REQ-38213-14-352"]
def isf77a : String := "UUUF"
@[req "REQ-38213-14-353" "REQ-38213-14-354" "REQ-38213-14-355" "REQ-38213-14-356"]
def isf77b : String := "FFFF"
@[req "REQ-38213-14-357" "REQ-38213-14-358" "REQ-38213-14-359" "REQ-38213-14-360"]
def isf77c : String := "FFFD"
@[req "REQ-38213-14-361" "REQ-38213-14-362"]
def isf77d : String := "DD"

@[req "REQ-38213-14-363" "REQ-38213-14-364" "REQ-38213-14-365" "REQ-38213-14-366"]
def isf78a : String := "UUUU"
@[req "REQ-38213-14-367" "REQ-38213-14-368" "REQ-38213-14-369" "REQ-38213-14-370"]
def isf78b : String := "UUUU"
@[req "REQ-38213-14-371" "REQ-38213-14-372" "REQ-38213-14-373" "REQ-38213-14-374"]
def isf78c : String := "UUUU"
@[req "REQ-38213-14-375" "REQ-38213-14-376"]
def isf78d : String := "FD"

@[req "REQ-38213-14-377" "REQ-38213-14-378" "REQ-38213-14-379" "REQ-38213-14-380"]
def isf79a : String := "UUUU"
@[req "REQ-38213-14-381" "REQ-38213-14-382" "REQ-38213-14-383" "REQ-38213-14-384"]
def isf79b : String := "UUUU"
@[req "REQ-38213-14-385" "REQ-38213-14-386" "REQ-38213-14-387" "REQ-38213-14-388"]
def isf79c : String := "UUUF"
@[req "REQ-38213-14-389" "REQ-38213-14-390"]
def isf79d : String := "FD"

@[req "REQ-38213-14-391" "REQ-38213-14-392" "REQ-38213-14-393" "REQ-38213-14-394"]
def isf80a : String := "UUUU"
@[req "REQ-38213-14-395" "REQ-38213-14-396" "REQ-38213-14-397" "REQ-38213-14-398"]
def isf80b : String := "UUUU"
@[req "REQ-38213-14-399" "REQ-38213-14-400" "REQ-38213-14-401" "REQ-38213-14-402"]
def isf80c : String := "UUFF"
@[req "REQ-38213-14-403" "REQ-38213-14-404"]
def isf80d : String := "FD"

@[req "REQ-38213-14-405" "REQ-38213-14-406" "REQ-38213-14-407" "REQ-38213-14-408"]
def isf81a : String := "UUUU"
@[req "REQ-38213-14-409" "REQ-38213-14-410" "REQ-38213-14-411" "REQ-38213-14-412"]
def isf81b : String := "UUUU"
@[req "REQ-38213-14-413" "REQ-38213-14-414" "REQ-38213-14-415" "REQ-38213-14-416"]
def isf81c : String := "UUUF"
@[req "REQ-38213-14-417" "REQ-38213-14-418"]
def isf81d : String := "DD"

@[req "REQ-38213-14-419" "REQ-38213-14-420" "REQ-38213-14-421" "REQ-38213-14-422"]
def isf82a : String := "UUUU"
@[req "REQ-38213-14-423" "REQ-38213-14-424" "REQ-38213-14-425" "REQ-38213-14-426"]
def isf82b : String := "UUUU"
@[req "REQ-38213-14-427" "REQ-38213-14-428" "REQ-38213-14-429" "REQ-38213-14-430"]
def isf82c : String := "UUFF"
@[req "REQ-38213-14-431" "REQ-38213-14-432"]
def isf82d : String := "DD"

@[req "REQ-38213-14-433" "REQ-38213-14-434" "REQ-38213-14-435" "REQ-38213-14-436"]
def isf83a : String := "UUUU"
@[req "REQ-38213-14-437" "REQ-38213-14-438" "REQ-38213-14-439" "REQ-38213-14-440"]
def isf83b : String := "UUUU"
@[req "REQ-38213-14-441" "REQ-38213-14-442" "REQ-38213-14-443" "REQ-38213-14-444"]
def isf83c : String := "UFFF"
@[req "REQ-38213-14-445" "REQ-38213-14-446"]
def isf83d : String := "DD"

@[req "REQ-38213-14-447" "REQ-38213-14-448" "REQ-38213-14-449" "REQ-38213-14-450"]
def isf84a : String := "UFDD"
@[req "REQ-38213-14-451" "REQ-38213-14-452" "REQ-38213-14-453" "REQ-38213-14-454"]
def isf84b : String := "DDDD"
@[req "REQ-38213-14-455" "REQ-38213-14-456" "REQ-38213-14-457" "REQ-38213-14-458"]
def isf84c : String := "DDDD"
@[req "REQ-38213-14-459" "REQ-38213-14-460"]
def isf84d : String := "DD"

@[req "REQ-38213-14-461" "REQ-38213-14-462" "REQ-38213-14-463" "REQ-38213-14-464"]
def isf85a : String := "UUFD"
@[req "REQ-38213-14-465" "REQ-38213-14-466" "REQ-38213-14-467" "REQ-38213-14-468"]
def isf85b : String := "DDDD"
@[req "REQ-38213-14-469" "REQ-38213-14-470" "REQ-38213-14-471" "REQ-38213-14-472"]
def isf85c : String := "DDDD"
@[req "REQ-38213-14-473" "REQ-38213-14-474"]
def isf85d : String := "DD"

@[req "REQ-38213-14-475" "REQ-38213-14-476" "REQ-38213-14-477" "REQ-38213-14-478"]
def isf86a : String := "UUUF"
@[req "REQ-38213-14-479" "REQ-38213-14-480" "REQ-38213-14-481" "REQ-38213-14-482"]
def isf86b : String := "DDDD"
@[req "REQ-38213-14-483" "REQ-38213-14-484" "REQ-38213-14-485" "REQ-38213-14-486"]
def isf86c : String := "DDDD"
@[req "REQ-38213-14-487" "REQ-38213-14-488"]
def isf86d : String := "DD"

@[req "REQ-38213-14-489" "REQ-38213-14-490" "REQ-38213-14-491" "REQ-38213-14-492"]
def isf87a : String := "UFFD"
@[req "REQ-38213-14-493" "REQ-38213-14-494" "REQ-38213-14-495" "REQ-38213-14-496"]
def isf87b : String := "DDDD"
@[req "REQ-38213-14-497" "REQ-38213-14-498" "REQ-38213-14-499" "REQ-38213-14-500"]
def isf87c : String := "DDDD"
@[req "REQ-38213-14-501" "REQ-38213-14-502"]
def isf87d : String := "DD"

@[req "REQ-38213-14-503" "REQ-38213-14-504" "REQ-38213-14-505" "REQ-38213-14-506"]
def isf88a : String := "UUFF"
@[req "REQ-38213-14-507" "REQ-38213-14-508" "REQ-38213-14-509" "REQ-38213-14-510"]
def isf88b : String := "DDDD"
@[req "REQ-38213-14-511" "REQ-38213-14-512" "REQ-38213-14-513" "REQ-38213-14-514"]
def isf88c : String := "DDDD"
@[req "REQ-38213-14-515" "REQ-38213-14-516"]
def isf88d : String := "DD"

@[req "REQ-38213-14-517" "REQ-38213-14-518" "REQ-38213-14-519" "REQ-38213-14-520"]
def isf89a : String := "UUUF"
@[req "REQ-38213-14-521" "REQ-38213-14-522" "REQ-38213-14-523" "REQ-38213-14-524"]
def isf89b : String := "FDDD"
@[req "REQ-38213-14-525" "REQ-38213-14-526" "REQ-38213-14-527" "REQ-38213-14-528"]
def isf89c : String := "DDDD"
@[req "REQ-38213-14-529" "REQ-38213-14-530"]
def isf89d : String := "DD"

@[req "REQ-38213-14-531" "REQ-38213-14-532" "REQ-38213-14-533" "REQ-38213-14-534"]
def isf90a : String := "UFFF"
@[req "REQ-38213-14-535" "REQ-38213-14-536" "REQ-38213-14-537" "REQ-38213-14-538"]
def isf90b : String := "DDDD"
@[req "REQ-38213-14-539" "REQ-38213-14-540" "REQ-38213-14-541" "REQ-38213-14-542"]
def isf90c : String := "DDDD"
@[req "REQ-38213-14-543" "REQ-38213-14-544"]
def isf90d : String := "DD"

@[req "REQ-38213-14-545" "REQ-38213-14-546" "REQ-38213-14-547" "REQ-38213-14-548"]
def isf91a : String := "UUFF"
@[req "REQ-38213-14-549" "REQ-38213-14-550" "REQ-38213-14-551" "REQ-38213-14-552"]
def isf91b : String := "FDDD"
@[req "REQ-38213-14-553" "REQ-38213-14-554" "REQ-38213-14-555" "REQ-38213-14-556"]
def isf91c : String := "DDDD"
@[req "REQ-38213-14-557" "REQ-38213-14-558"]
def isf91d : String := "DD"

@[req "REQ-38213-14-559" "REQ-38213-14-560" "REQ-38213-14-561" "REQ-38213-14-562"]
def isf92a : String := "UUUF"
@[req "REQ-38213-14-563" "REQ-38213-14-564" "REQ-38213-14-565" "REQ-38213-14-566"]
def isf92b : String := "FFDD"
@[req "REQ-38213-14-567" "REQ-38213-14-568" "REQ-38213-14-569" "REQ-38213-14-570"]
def isf92c : String := "DDDD"
@[req "REQ-38213-14-571" "REQ-38213-14-572"]
def isf92d : String := "DD"

@[req "REQ-38213-14-573" "REQ-38213-14-574" "REQ-38213-14-575" "REQ-38213-14-576"]
def isf93a : String := "UUUU"
@[req "REQ-38213-14-577" "REQ-38213-14-578" "REQ-38213-14-579" "REQ-38213-14-580"]
def isf93b : String := "UUUU"
@[req "REQ-38213-14-581" "REQ-38213-14-582" "REQ-38213-14-583" "REQ-38213-14-584"]
def isf93c : String := "UFFF"
@[req "REQ-38213-14-585" "REQ-38213-14-586"]
def isf93d : String := "FD"

@[req "REQ-38213-14-587" "REQ-38213-14-588" "REQ-38213-14-589" "REQ-38213-14-590"]
def isf94a : String := "UUUU"
@[req "REQ-38213-14-591" "REQ-38213-14-592" "REQ-38213-14-593" "REQ-38213-14-594"]
def isf94b : String := "UUFF"
@[req "REQ-38213-14-595" "REQ-38213-14-596" "REQ-38213-14-597" "REQ-38213-14-598"]
def isf94c : String := "FFFF"
@[req "REQ-38213-14-599" "REQ-38213-14-600"]
def isf94d : String := "DD"

@[req "REQ-38213-14-601" "REQ-38213-14-602" "REQ-38213-14-603" "REQ-38213-14-604"]
def isf95a : String := "UUUU"
@[req "REQ-38213-14-605" "REQ-38213-14-606" "REQ-38213-14-607" "REQ-38213-14-608"]
def isf95b : String := "UUFF"
@[req "REQ-38213-14-609" "REQ-38213-14-610" "REQ-38213-14-611" "REQ-38213-14-612"]
def isf95c : String := "DDDD"
@[req "REQ-38213-14-613" "REQ-38213-14-614"]
def isf95d : String := "DD"

@[req "REQ-38213-14-615" "REQ-38213-14-616" "REQ-38213-14-617" "REQ-38213-14-618"]
def isf96a : String := "UUUU"
@[req "REQ-38213-14-619" "REQ-38213-14-620" "REQ-38213-14-621" "REQ-38213-14-622"]
def isf96b : String := "UUUD"
@[req "REQ-38213-14-623" "REQ-38213-14-624" "REQ-38213-14-625" "REQ-38213-14-626"]
def isf96c : String := "DDDD"
@[req "REQ-38213-14-627" "REQ-38213-14-628"]
def isf96d : String := "DD"

/-- The 41 rows of the table, slot formats 56 to 96. -/
def iabRowStrings : List String := [
  isf56a ++ isf56b ++ isf56c ++ isf56d,
  isf57a ++ isf57b ++ isf57c ++ isf57d,
  isf58a ++ isf58b ++ isf58c ++ isf58d,
  isf59a ++ isf59b ++ isf59c ++ isf59d,
  isf60a ++ isf60b ++ isf60c ++ isf60d,
  isf61a ++ isf61b ++ isf61c ++ isf61d,
  isf62a ++ isf62b ++ isf62c ++ isf62d,
  isf63a ++ isf63b ++ isf63c ++ isf63d,
  isf64a ++ isf64b ++ isf64c ++ isf64d,
  isf65a ++ isf65b ++ isf65c ++ isf65d,
  isf66a ++ isf66b ++ isf66c ++ isf66d,
  isf67a ++ isf67b ++ isf67c ++ isf67d,
  isf68a ++ isf68b ++ isf68c ++ isf68d,
  isf69a ++ isf69b ++ isf69c ++ isf69d,
  isf70a ++ isf70b ++ isf70c ++ isf70d,
  isf71a ++ isf71b ++ isf71c ++ isf71d,
  isf72a ++ isf72b ++ isf72c ++ isf72d,
  isf73a ++ isf73b ++ isf73c ++ isf73d,
  isf74a ++ isf74b ++ isf74c ++ isf74d,
  isf75a ++ isf75b ++ isf75c ++ isf75d,
  isf76a ++ isf76b ++ isf76c ++ isf76d,
  isf77a ++ isf77b ++ isf77c ++ isf77d,
  isf78a ++ isf78b ++ isf78c ++ isf78d,
  isf79a ++ isf79b ++ isf79c ++ isf79d,
  isf80a ++ isf80b ++ isf80c ++ isf80d,
  isf81a ++ isf81b ++ isf81c ++ isf81d,
  isf82a ++ isf82b ++ isf82c ++ isf82d,
  isf83a ++ isf83b ++ isf83c ++ isf83d,
  isf84a ++ isf84b ++ isf84c ++ isf84d,
  isf85a ++ isf85b ++ isf85c ++ isf85d,
  isf86a ++ isf86b ++ isf86c ++ isf86d,
  isf87a ++ isf87b ++ isf87c ++ isf87d,
  isf88a ++ isf88b ++ isf88c ++ isf88d,
  isf89a ++ isf89b ++ isf89c ++ isf89d,
  isf90a ++ isf90b ++ isf90c ++ isf90d,
  isf91a ++ isf91b ++ isf91c ++ isf91d,
  isf92a ++ isf92b ++ isf92c ++ isf92d,
  isf93a ++ isf93b ++ isf93c ++ isf93d,
  isf94a ++ isf94b ++ isf94c ++ isf94d,
  isf95a ++ isf95b ++ isf95c ++ isf95d,
  isf96a ++ isf96b ++ isf96c ++ isf96d]

end FiveGLean.TS38213.Iab
