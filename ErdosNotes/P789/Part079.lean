import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v507900 : checked 18 507900 = true := by decide +kernel
theorem v2031604 : checked 20 2031604 = true := by decide +kernel
theorem v2031605 : checked 20 2031605 = true := by decide +kernel
theorem v1015802 : checked 19 1015802 = true := join 19 1015802 (by decide +kernel) v2031604 v2031605
theorem v2031606 : checked 20 2031606 = true := by decide +kernel
theorem v4063214 : checked 21 4063214 = true := by decide +kernel
theorem v8126430 : checked 22 8126430 = true := by decide +kernel
theorem v32505724 : checked 24 32505724 = true := by decide +kernel
theorem v65011450 : checked 25 65011450 = true := by decide +kernel
theorem v65011451 : checked 25 65011451 = true := by decide +kernel
theorem v32505725 : checked 24 32505725 = true := join 24 32505725 (by decide +kernel) v65011450 v65011451
theorem v16252862 : checked 23 16252862 = true := join 23 16252862 (by decide +kernel) v32505724 v32505725
theorem v32505726 : checked 24 32505726 = true := by decide +kernel
theorem v65011454 : checked 25 65011454 = true := by decide +kernel
theorem v130022910 : checked 26 130022910 = true := by decide +kernel
theorem v260045822 : checked 27 260045822 = true := by decide +kernel
theorem v520091646 : checked 28 520091646 = true := by decide +kernel
theorem v1040183294 : checked 29 1040183294 = true := by decide +kernel
theorem v2080366590 : checked 30 2080366590 = true := by decide +kernel
theorem v4160733182 : checked 31 4160733182 = true := by decide +kernel
theorem v8321466366 : checked 32 8321466366 = true := by decide +kernel
theorem v16642932734 : checked 33 16642932734 = true := by decide +kernel
theorem v33285865470 : checked 34 33285865470 = true := by decide +kernel
theorem v66571730942 : checked 35 66571730942 = true := by decide +kernel
theorem v133143461886 : checked 36 133143461886 = true := by decide +kernel
theorem v266286923774 : checked 37 266286923774 = true := by decide +kernel
theorem v532573847550 : checked 38 532573847550 = true := by decide +kernel
theorem v1065147695102 : checked 39 1065147695102 = true := by decide +kernel
theorem v2130295390206 : checked 40 2130295390206 = true := by decide +kernel
theorem v4260590780414 : checked 41 4260590780414 = true := by decide +kernel
theorem v8521181560830 : checked 42 8521181560830 = true := by decide +kernel
theorem v17042363121662 : checked 43 17042363121662 = true := by decide +kernel
theorem v34084726243326 : checked 44 34084726243326 = true := by decide +kernel
theorem v68169452486654 : checked 45 68169452486654 = true := by decide +kernel
theorem v136338904973310 : checked 46 136338904973310 = true := by decide +kernel
theorem v272677809946622 : checked 47 272677809946622 = true := by decide +kernel
theorem v272677809946623 : checked 47 272677809946623 = true := by decide +kernel
theorem v136338904973311 : checked 46 136338904973311 = true := join 46 136338904973311 (by decide +kernel) v272677809946622 v272677809946623
theorem v68169452486655 : checked 45 68169452486655 = true := join 45 68169452486655 (by decide +kernel) v136338904973310 v136338904973311
theorem v34084726243327 : checked 44 34084726243327 = true := join 44 34084726243327 (by decide +kernel) v68169452486654 v68169452486655
theorem v17042363121663 : checked 43 17042363121663 = true := join 43 17042363121663 (by decide +kernel) v34084726243326 v34084726243327
theorem v8521181560831 : checked 42 8521181560831 = true := join 42 8521181560831 (by decide +kernel) v17042363121662 v17042363121663
theorem v4260590780415 : checked 41 4260590780415 = true := join 41 4260590780415 (by decide +kernel) v8521181560830 v8521181560831
theorem v2130295390207 : checked 40 2130295390207 = true := join 40 2130295390207 (by decide +kernel) v4260590780414 v4260590780415
theorem v1065147695103 : checked 39 1065147695103 = true := join 39 1065147695103 (by decide +kernel) v2130295390206 v2130295390207
theorem v532573847551 : checked 38 532573847551 = true := join 38 532573847551 (by decide +kernel) v1065147695102 v1065147695103
theorem v266286923775 : checked 37 266286923775 = true := join 37 266286923775 (by decide +kernel) v532573847550 v532573847551
theorem v133143461887 : checked 36 133143461887 = true := join 36 133143461887 (by decide +kernel) v266286923774 v266286923775
theorem v66571730943 : checked 35 66571730943 = true := join 35 66571730943 (by decide +kernel) v133143461886 v133143461887
theorem v33285865471 : checked 34 33285865471 = true := join 34 33285865471 (by decide +kernel) v66571730942 v66571730943
theorem v16642932735 : checked 33 16642932735 = true := join 33 16642932735 (by decide +kernel) v33285865470 v33285865471
theorem v8321466367 : checked 32 8321466367 = true := join 32 8321466367 (by decide +kernel) v16642932734 v16642932735
theorem v4160733183 : checked 31 4160733183 = true := join 31 4160733183 (by decide +kernel) v8321466366 v8321466367
theorem v2080366591 : checked 30 2080366591 = true := join 30 2080366591 (by decide +kernel) v4160733182 v4160733183
theorem v1040183295 : checked 29 1040183295 = true := join 29 1040183295 (by decide +kernel) v2080366590 v2080366591
theorem v520091647 : checked 28 520091647 = true := join 28 520091647 (by decide +kernel) v1040183294 v1040183295
theorem v260045823 : checked 27 260045823 = true := join 27 260045823 (by decide +kernel) v520091646 v520091647
theorem v130022911 : checked 26 130022911 = true := join 26 130022911 (by decide +kernel) v260045822 v260045823
theorem v65011455 : checked 25 65011455 = true := join 25 65011455 (by decide +kernel) v130022910 v130022911
theorem v32505727 : checked 24 32505727 = true := join 24 32505727 (by decide +kernel) v65011454 v65011455
theorem v16252863 : checked 23 16252863 = true := join 23 16252863 (by decide +kernel) v32505726 v32505727
theorem v8126431 : checked 22 8126431 = true := join 22 8126431 (by decide +kernel) v16252862 v16252863
theorem v4063215 : checked 21 4063215 = true := join 21 4063215 (by decide +kernel) v8126430 v8126431
theorem v2031607 : checked 20 2031607 = true := join 20 2031607 (by decide +kernel) v4063214 v4063215
theorem v1015803 : checked 19 1015803 = true := join 19 1015803 (by decide +kernel) v2031606 v2031607
theorem v507901 : checked 18 507901 = true := join 18 507901 (by decide +kernel) v1015802 v1015803
theorem v253950 : checked 17 253950 = true := join 17 253950 (by decide +kernel) v507900 v507901
theorem v1015804 : checked 19 1015804 = true := by decide +kernel
theorem v2031610 : checked 20 2031610 = true := by decide +kernel
theorem v4063222 : checked 21 4063222 = true := by decide +kernel
theorem v8126446 : checked 22 8126446 = true := by decide +kernel
theorem v16252894 : checked 23 16252894 = true := by decide +kernel
theorem v32505790 : checked 24 32505790 = true := by decide +kernel
theorem v65011582 : checked 25 65011582 = true := by decide +kernel
theorem v130023166 : checked 26 130023166 = true := by decide +kernel
theorem v260046334 : checked 27 260046334 = true := by decide +kernel
theorem v520092670 : checked 28 520092670 = true := by decide +kernel
theorem v1040185342 : checked 29 1040185342 = true := by decide +kernel
theorem v2080370686 : checked 30 2080370686 = true := by decide +kernel
theorem v4160741374 : checked 31 4160741374 = true := by decide +kernel
theorem v8321482750 : checked 32 8321482750 = true := by decide +kernel
theorem v16642965502 : checked 33 16642965502 = true := by decide +kernel
theorem v33285931006 : checked 34 33285931006 = true := by decide +kernel
theorem v66571862014 : checked 35 66571862014 = true := by decide +kernel
theorem v133143724030 : checked 36 133143724030 = true := by decide +kernel
theorem v266287448062 : checked 37 266287448062 = true := by decide +kernel
theorem v532574896126 : checked 38 532574896126 = true := by decide +kernel
theorem v1065149792254 : checked 39 1065149792254 = true := by decide +kernel
theorem v2130299584510 : checked 40 2130299584510 = true := by decide +kernel
theorem v4260599169022 : checked 41 4260599169022 = true := by decide +kernel
theorem v8521198338046 : checked 42 8521198338046 = true := by decide +kernel
theorem v17042396676094 : checked 43 17042396676094 = true := by decide +kernel
theorem v34084793352190 : checked 44 34084793352190 = true := by decide +kernel
theorem v34084793352191 : checked 44 34084793352191 = true := by decide +kernel
theorem v17042396676095 : checked 43 17042396676095 = true := join 43 17042396676095 (by decide +kernel) v34084793352190 v34084793352191
theorem v8521198338047 : checked 42 8521198338047 = true := join 42 8521198338047 (by decide +kernel) v17042396676094 v17042396676095
theorem v4260599169023 : checked 41 4260599169023 = true := join 41 4260599169023 (by decide +kernel) v8521198338046 v8521198338047
theorem v2130299584511 : checked 40 2130299584511 = true := join 40 2130299584511 (by decide +kernel) v4260599169022 v4260599169023
theorem v1065149792255 : checked 39 1065149792255 = true := join 39 1065149792255 (by decide +kernel) v2130299584510 v2130299584511
theorem v532574896127 : checked 38 532574896127 = true := join 38 532574896127 (by decide +kernel) v1065149792254 v1065149792255
theorem v266287448063 : checked 37 266287448063 = true := join 37 266287448063 (by decide +kernel) v532574896126 v532574896127
theorem v133143724031 : checked 36 133143724031 = true := join 36 133143724031 (by decide +kernel) v266287448062 v266287448063
theorem v66571862015 : checked 35 66571862015 = true := join 35 66571862015 (by decide +kernel) v133143724030 v133143724031
theorem v33285931007 : checked 34 33285931007 = true := join 34 33285931007 (by decide +kernel) v66571862014 v66571862015
theorem v16642965503 : checked 33 16642965503 = true := join 33 16642965503 (by decide +kernel) v33285931006 v33285931007
theorem v8321482751 : checked 32 8321482751 = true := join 32 8321482751 (by decide +kernel) v16642965502 v16642965503
theorem v4160741375 : checked 31 4160741375 = true := join 31 4160741375 (by decide +kernel) v8321482750 v8321482751
theorem v2080370687 : checked 30 2080370687 = true := join 30 2080370687 (by decide +kernel) v4160741374 v4160741375
theorem v1040185343 : checked 29 1040185343 = true := join 29 1040185343 (by decide +kernel) v2080370686 v2080370687
theorem v520092671 : checked 28 520092671 = true := join 28 520092671 (by decide +kernel) v1040185342 v1040185343
theorem v260046335 : checked 27 260046335 = true := join 27 260046335 (by decide +kernel) v520092670 v520092671
theorem v130023167 : checked 26 130023167 = true := join 26 130023167 (by decide +kernel) v260046334 v260046335
theorem v65011583 : checked 25 65011583 = true := join 25 65011583 (by decide +kernel) v130023166 v130023167
theorem v32505791 : checked 24 32505791 = true := join 24 32505791 (by decide +kernel) v65011582 v65011583
theorem v16252895 : checked 23 16252895 = true := join 23 16252895 (by decide +kernel) v32505790 v32505791
theorem v8126447 : checked 22 8126447 = true := join 22 8126447 (by decide +kernel) v16252894 v16252895
theorem v4063223 : checked 21 4063223 = true := join 21 4063223 (by decide +kernel) v8126446 v8126447
theorem v2031611 : checked 20 2031611 = true := join 20 2031611 (by decide +kernel) v4063222 v4063223
theorem v1015805 : checked 19 1015805 = true := join 19 1015805 (by decide +kernel) v2031610 v2031611
theorem v507902 : checked 18 507902 = true := join 18 507902 (by decide +kernel) v1015804 v1015805
theorem v2031612 : checked 20 2031612 = true := by decide +kernel
theorem v4063226 : checked 21 4063226 = true := by decide +kernel
theorem v16252908 : checked 23 16252908 = true := by decide +kernel
theorem v32505818 : checked 24 32505818 = true := by decide +kernel
theorem v32505819 : checked 24 32505819 = true := by decide +kernel
theorem v16252909 : checked 23 16252909 = true := join 23 16252909 (by decide +kernel) v32505818 v32505819
theorem v8126454 : checked 22 8126454 = true := join 22 8126454 (by decide +kernel) v16252908 v16252909
theorem v16252910 : checked 23 16252910 = true := by decide +kernel
theorem v32505822 : checked 24 32505822 = true := by decide +kernel
theorem v65011646 : checked 25 65011646 = true := by decide +kernel
theorem v130023294 : checked 26 130023294 = true := by decide +kernel
theorem v260046590 : checked 27 260046590 = true := by decide +kernel
theorem v520093182 : checked 28 520093182 = true := by decide +kernel
theorem v1040186366 : checked 29 1040186366 = true := by decide +kernel
theorem v2080372734 : checked 30 2080372734 = true := by decide +kernel
theorem v4160745470 : checked 31 4160745470 = true := by decide +kernel
theorem v8321490942 : checked 32 8321490942 = true := by decide +kernel
theorem v16642981886 : checked 33 16642981886 = true := by decide +kernel
theorem v33285963774 : checked 34 33285963774 = true := by decide +kernel
theorem v66571927550 : checked 35 66571927550 = true := by decide +kernel
theorem v133143855102 : checked 36 133143855102 = true := by decide +kernel
theorem v266287710206 : checked 37 266287710206 = true := by decide +kernel
theorem v532575420414 : checked 38 532575420414 = true := by decide +kernel
theorem v1065150840830 : checked 39 1065150840830 = true := by decide +kernel
theorem v2130301681662 : checked 40 2130301681662 = true := by decide +kernel
theorem v4260603363326 : checked 41 4260603363326 = true := by decide +kernel
theorem v8521206726654 : checked 42 8521206726654 = true := by decide +kernel
theorem v17042413453310 : checked 43 17042413453310 = true := by decide +kernel
theorem v34084826906622 : checked 44 34084826906622 = true := by decide +kernel
theorem v68169653813246 : checked 45 68169653813246 = true := by decide +kernel
theorem v136339307626494 : checked 46 136339307626494 = true := by decide +kernel
theorem v136339307626495 : checked 46 136339307626495 = true := by decide +kernel
theorem v68169653813247 : checked 45 68169653813247 = true := join 45 68169653813247 (by decide +kernel) v136339307626494 v136339307626495
theorem v34084826906623 : checked 44 34084826906623 = true := join 44 34084826906623 (by decide +kernel) v68169653813246 v68169653813247
theorem v17042413453311 : checked 43 17042413453311 = true := join 43 17042413453311 (by decide +kernel) v34084826906622 v34084826906623
theorem v8521206726655 : checked 42 8521206726655 = true := join 42 8521206726655 (by decide +kernel) v17042413453310 v17042413453311
theorem v4260603363327 : checked 41 4260603363327 = true := join 41 4260603363327 (by decide +kernel) v8521206726654 v8521206726655
theorem v2130301681663 : checked 40 2130301681663 = true := join 40 2130301681663 (by decide +kernel) v4260603363326 v4260603363327
theorem v1065150840831 : checked 39 1065150840831 = true := join 39 1065150840831 (by decide +kernel) v2130301681662 v2130301681663
theorem v532575420415 : checked 38 532575420415 = true := join 38 532575420415 (by decide +kernel) v1065150840830 v1065150840831
theorem v266287710207 : checked 37 266287710207 = true := join 37 266287710207 (by decide +kernel) v532575420414 v532575420415
theorem v133143855103 : checked 36 133143855103 = true := join 36 133143855103 (by decide +kernel) v266287710206 v266287710207
theorem v66571927551 : checked 35 66571927551 = true := join 35 66571927551 (by decide +kernel) v133143855102 v133143855103
theorem v33285963775 : checked 34 33285963775 = true := join 34 33285963775 (by decide +kernel) v66571927550 v66571927551
theorem v16642981887 : checked 33 16642981887 = true := join 33 16642981887 (by decide +kernel) v33285963774 v33285963775
theorem v8321490943 : checked 32 8321490943 = true := join 32 8321490943 (by decide +kernel) v16642981886 v16642981887
theorem v4160745471 : checked 31 4160745471 = true := join 31 4160745471 (by decide +kernel) v8321490942 v8321490943
theorem v2080372735 : checked 30 2080372735 = true := join 30 2080372735 (by decide +kernel) v4160745470 v4160745471
theorem v1040186367 : checked 29 1040186367 = true := join 29 1040186367 (by decide +kernel) v2080372734 v2080372735
theorem v520093183 : checked 28 520093183 = true := join 28 520093183 (by decide +kernel) v1040186366 v1040186367
theorem v260046591 : checked 27 260046591 = true := join 27 260046591 (by decide +kernel) v520093182 v520093183
theorem v130023295 : checked 26 130023295 = true := join 26 130023295 (by decide +kernel) v260046590 v260046591
theorem v65011647 : checked 25 65011647 = true := join 25 65011647 (by decide +kernel) v130023294 v130023295
theorem v32505823 : checked 24 32505823 = true := join 24 32505823 (by decide +kernel) v65011646 v65011647
theorem v16252911 : checked 23 16252911 = true := join 23 16252911 (by decide +kernel) v32505822 v32505823
theorem v8126455 : checked 22 8126455 = true := join 22 8126455 (by decide +kernel) v16252910 v16252911
theorem v4063227 : checked 21 4063227 = true := join 21 4063227 (by decide +kernel) v8126454 v8126455
theorem v2031613 : checked 20 2031613 = true := join 20 2031613 (by decide +kernel) v4063226 v4063227
theorem v1015806 : checked 19 1015806 = true := join 19 1015806 (by decide +kernel) v2031612 v2031613

end Erdos789
