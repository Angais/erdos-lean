import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v876 : checked 9 876 = true := by decide +kernel
theorem v1754 : checked 10 1754 = true := by decide +kernel
theorem v3510 : checked 11 3510 = true := by decide +kernel
theorem v7022 : checked 12 7022 = true := by decide +kernel
theorem v14046 : checked 13 14046 = true := by decide +kernel
theorem v28094 : checked 14 28094 = true := by decide +kernel
theorem v56190 : checked 15 56190 = true := by decide +kernel
theorem v112382 : checked 16 112382 = true := by decide +kernel
theorem v224766 : checked 17 224766 = true := by decide +kernel
theorem v449534 : checked 18 449534 = true := by decide +kernel
theorem v899070 : checked 19 899070 = true := by decide +kernel
theorem v1798142 : checked 20 1798142 = true := by decide +kernel
theorem v3596286 : checked 21 3596286 = true := by decide +kernel
theorem v7192574 : checked 22 7192574 = true := by decide +kernel
theorem v7192575 : checked 22 7192575 = true := by decide +kernel
theorem v3596287 : checked 21 3596287 = true := join 21 3596287 (by decide +kernel) v7192574 v7192575
theorem v1798143 : checked 20 1798143 = true := join 20 1798143 (by decide +kernel) v3596286 v3596287
theorem v899071 : checked 19 899071 = true := join 19 899071 (by decide +kernel) v1798142 v1798143
theorem v449535 : checked 18 449535 = true := join 18 449535 (by decide +kernel) v899070 v899071
theorem v224767 : checked 17 224767 = true := join 17 224767 (by decide +kernel) v449534 v449535
theorem v112383 : checked 16 112383 = true := join 16 112383 (by decide +kernel) v224766 v224767
theorem v56191 : checked 15 56191 = true := join 15 56191 (by decide +kernel) v112382 v112383
theorem v28095 : checked 14 28095 = true := join 14 28095 (by decide +kernel) v56190 v56191
theorem v14047 : checked 13 14047 = true := join 13 14047 (by decide +kernel) v28094 v28095
theorem v7023 : checked 12 7023 = true := join 12 7023 (by decide +kernel) v14046 v14047
theorem v3511 : checked 11 3511 = true := join 11 3511 (by decide +kernel) v7022 v7023
theorem v1755 : checked 10 1755 = true := join 10 1755 (by decide +kernel) v3510 v3511
theorem v877 : checked 9 877 = true := join 9 877 (by decide +kernel) v1754 v1755
theorem v438 : checked 8 438 = true := join 8 438 (by decide +kernel) v876 v877
theorem v1756 : checked 10 1756 = true := by decide +kernel
theorem v3514 : checked 11 3514 = true := by decide +kernel
theorem v7030 : checked 12 7030 = true := by decide +kernel
theorem v14062 : checked 13 14062 = true := by decide +kernel
theorem v28126 : checked 14 28126 = true := by decide +kernel
theorem v56254 : checked 15 56254 = true := by decide +kernel
theorem v112510 : checked 16 112510 = true := by decide +kernel
theorem v225022 : checked 17 225022 = true := by decide +kernel
theorem v450046 : checked 18 450046 = true := by decide +kernel
theorem v900094 : checked 19 900094 = true := by decide +kernel
theorem v1800190 : checked 20 1800190 = true := by decide +kernel
theorem v3600382 : checked 21 3600382 = true := by decide +kernel
theorem v7200766 : checked 22 7200766 = true := by decide +kernel
theorem v14401534 : checked 23 14401534 = true := by decide +kernel
theorem v28803070 : checked 24 28803070 = true := by decide +kernel
theorem v57606142 : checked 25 57606142 = true := by decide +kernel
theorem v57606143 : checked 25 57606143 = true := by decide +kernel
theorem v28803071 : checked 24 28803071 = true := join 24 28803071 (by decide +kernel) v57606142 v57606143
theorem v14401535 : checked 23 14401535 = true := join 23 14401535 (by decide +kernel) v28803070 v28803071
theorem v7200767 : checked 22 7200767 = true := join 22 7200767 (by decide +kernel) v14401534 v14401535
theorem v3600383 : checked 21 3600383 = true := join 21 3600383 (by decide +kernel) v7200766 v7200767
theorem v1800191 : checked 20 1800191 = true := join 20 1800191 (by decide +kernel) v3600382 v3600383
theorem v900095 : checked 19 900095 = true := join 19 900095 (by decide +kernel) v1800190 v1800191
theorem v450047 : checked 18 450047 = true := join 18 450047 (by decide +kernel) v900094 v900095
theorem v225023 : checked 17 225023 = true := join 17 225023 (by decide +kernel) v450046 v450047
theorem v112511 : checked 16 112511 = true := join 16 112511 (by decide +kernel) v225022 v225023
theorem v56255 : checked 15 56255 = true := join 15 56255 (by decide +kernel) v112510 v112511
theorem v28127 : checked 14 28127 = true := join 14 28127 (by decide +kernel) v56254 v56255
theorem v14063 : checked 13 14063 = true := join 13 14063 (by decide +kernel) v28126 v28127
theorem v7031 : checked 12 7031 = true := join 12 7031 (by decide +kernel) v14062 v14063
theorem v3515 : checked 11 3515 = true := join 11 3515 (by decide +kernel) v7030 v7031
theorem v1757 : checked 10 1757 = true := join 10 1757 (by decide +kernel) v3514 v3515
theorem v878 : checked 9 878 = true := join 9 878 (by decide +kernel) v1756 v1757
theorem v3516 : checked 11 3516 = true := by decide +kernel
theorem v7034 : checked 12 7034 = true := by decide +kernel
theorem v14070 : checked 13 14070 = true := by decide +kernel
theorem v28142 : checked 14 28142 = true := by decide +kernel
theorem v56286 : checked 15 56286 = true := by decide +kernel
theorem v112574 : checked 16 112574 = true := by decide +kernel
theorem v225150 : checked 17 225150 = true := by decide +kernel
theorem v450302 : checked 18 450302 = true := by decide +kernel
theorem v900606 : checked 19 900606 = true := by decide +kernel
theorem v1801214 : checked 20 1801214 = true := by decide +kernel
theorem v3602430 : checked 21 3602430 = true := by decide +kernel
theorem v7204862 : checked 22 7204862 = true := by decide +kernel
theorem v14409726 : checked 23 14409726 = true := by decide +kernel
theorem v28819454 : checked 24 28819454 = true := by decide +kernel
theorem v28819455 : checked 24 28819455 = true := by decide +kernel
theorem v14409727 : checked 23 14409727 = true := join 23 14409727 (by decide +kernel) v28819454 v28819455
theorem v7204863 : checked 22 7204863 = true := join 22 7204863 (by decide +kernel) v14409726 v14409727
theorem v3602431 : checked 21 3602431 = true := join 21 3602431 (by decide +kernel) v7204862 v7204863
theorem v1801215 : checked 20 1801215 = true := join 20 1801215 (by decide +kernel) v3602430 v3602431
theorem v900607 : checked 19 900607 = true := join 19 900607 (by decide +kernel) v1801214 v1801215
theorem v450303 : checked 18 450303 = true := join 18 450303 (by decide +kernel) v900606 v900607
theorem v225151 : checked 17 225151 = true := join 17 225151 (by decide +kernel) v450302 v450303
theorem v112575 : checked 16 112575 = true := join 16 112575 (by decide +kernel) v225150 v225151
theorem v56287 : checked 15 56287 = true := join 15 56287 (by decide +kernel) v112574 v112575
theorem v28143 : checked 14 28143 = true := join 14 28143 (by decide +kernel) v56286 v56287
theorem v14071 : checked 13 14071 = true := join 13 14071 (by decide +kernel) v28142 v28143
theorem v7035 : checked 12 7035 = true := join 12 7035 (by decide +kernel) v14070 v14071
theorem v3517 : checked 11 3517 = true := join 11 3517 (by decide +kernel) v7034 v7035
theorem v1758 : checked 10 1758 = true := join 10 1758 (by decide +kernel) v3516 v3517
theorem v7036 : checked 12 7036 = true := by decide +kernel
theorem v14074 : checked 13 14074 = true := by decide +kernel
theorem v28150 : checked 14 28150 = true := by decide +kernel
theorem v56302 : checked 15 56302 = true := by decide +kernel
theorem v112606 : checked 16 112606 = true := by decide +kernel
theorem v225214 : checked 17 225214 = true := by decide +kernel
theorem v450430 : checked 18 450430 = true := by decide +kernel
theorem v900862 : checked 19 900862 = true := by decide +kernel
theorem v1801726 : checked 20 1801726 = true := by decide +kernel
theorem v3603454 : checked 21 3603454 = true := by decide +kernel
theorem v7206910 : checked 22 7206910 = true := by decide +kernel
theorem v14413822 : checked 23 14413822 = true := by decide +kernel
theorem v28827646 : checked 24 28827646 = true := by decide +kernel
theorem v57655294 : checked 25 57655294 = true := by decide +kernel
theorem v115310590 : checked 26 115310590 = true := by decide +kernel
theorem v230621182 : checked 27 230621182 = true := by decide +kernel
theorem v461242366 : checked 28 461242366 = true := by decide +kernel
theorem v922484734 : checked 29 922484734 = true := by decide +kernel
theorem v922484735 : checked 29 922484735 = true := by decide +kernel
theorem v461242367 : checked 28 461242367 = true := join 28 461242367 (by decide +kernel) v922484734 v922484735
theorem v230621183 : checked 27 230621183 = true := join 27 230621183 (by decide +kernel) v461242366 v461242367
theorem v115310591 : checked 26 115310591 = true := join 26 115310591 (by decide +kernel) v230621182 v230621183
theorem v57655295 : checked 25 57655295 = true := join 25 57655295 (by decide +kernel) v115310590 v115310591
theorem v28827647 : checked 24 28827647 = true := join 24 28827647 (by decide +kernel) v57655294 v57655295
theorem v14413823 : checked 23 14413823 = true := join 23 14413823 (by decide +kernel) v28827646 v28827647
theorem v7206911 : checked 22 7206911 = true := join 22 7206911 (by decide +kernel) v14413822 v14413823
theorem v3603455 : checked 21 3603455 = true := join 21 3603455 (by decide +kernel) v7206910 v7206911
theorem v1801727 : checked 20 1801727 = true := join 20 1801727 (by decide +kernel) v3603454 v3603455
theorem v900863 : checked 19 900863 = true := join 19 900863 (by decide +kernel) v1801726 v1801727
theorem v450431 : checked 18 450431 = true := join 18 450431 (by decide +kernel) v900862 v900863
theorem v225215 : checked 17 225215 = true := join 17 225215 (by decide +kernel) v450430 v450431
theorem v112607 : checked 16 112607 = true := join 16 112607 (by decide +kernel) v225214 v225215
theorem v56303 : checked 15 56303 = true := join 15 56303 (by decide +kernel) v112606 v112607
theorem v28151 : checked 14 28151 = true := join 14 28151 (by decide +kernel) v56302 v56303
theorem v14075 : checked 13 14075 = true := join 13 14075 (by decide +kernel) v28150 v28151
theorem v7037 : checked 12 7037 = true := join 12 7037 (by decide +kernel) v14074 v14075
theorem v3518 : checked 11 3518 = true := join 11 3518 (by decide +kernel) v7036 v7037

end Erdos789
