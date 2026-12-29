import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v253944 : checked 17 253944 = true := by decide +kernel
theorem v507890 : checked 18 507890 = true := by decide +kernel
theorem v1015782 : checked 19 1015782 = true := by decide +kernel
theorem v2031566 : checked 20 2031566 = true := by decide +kernel
theorem v4063134 : checked 21 4063134 = true := by decide +kernel
theorem v8126270 : checked 22 8126270 = true := by decide +kernel
theorem v16252542 : checked 23 16252542 = true := by decide +kernel
theorem v32505086 : checked 24 32505086 = true := by decide +kernel
theorem v65010174 : checked 25 65010174 = true := by decide +kernel
theorem v65010175 : checked 25 65010175 = true := by decide +kernel
theorem v32505087 : checked 24 32505087 = true := join 24 32505087 (by decide +kernel) v65010174 v65010175
theorem v16252543 : checked 23 16252543 = true := join 23 16252543 (by decide +kernel) v32505086 v32505087
theorem v8126271 : checked 22 8126271 = true := join 22 8126271 (by decide +kernel) v16252542 v16252543
theorem v4063135 : checked 21 4063135 = true := join 21 4063135 (by decide +kernel) v8126270 v8126271
theorem v2031567 : checked 20 2031567 = true := join 20 2031567 (by decide +kernel) v4063134 v4063135
theorem v1015783 : checked 19 1015783 = true := join 19 1015783 (by decide +kernel) v2031566 v2031567
theorem v507891 : checked 18 507891 = true := join 18 507891 (by decide +kernel) v1015782 v1015783
theorem v253945 : checked 17 253945 = true := join 17 253945 (by decide +kernel) v507890 v507891
theorem v126972 : checked 16 126972 = true := join 16 126972 (by decide +kernel) v253944 v253945
theorem v507892 : checked 18 507892 = true := by decide +kernel
theorem v1015786 : checked 19 1015786 = true := by decide +kernel
theorem v2031574 : checked 20 2031574 = true := by decide +kernel
theorem v4063150 : checked 21 4063150 = true := by decide +kernel
theorem v8126302 : checked 22 8126302 = true := by decide +kernel
theorem v16252606 : checked 23 16252606 = true := by decide +kernel
theorem v16252607 : checked 23 16252607 = true := by decide +kernel
theorem v8126303 : checked 22 8126303 = true := join 22 8126303 (by decide +kernel) v16252606 v16252607
theorem v4063151 : checked 21 4063151 = true := join 21 4063151 (by decide +kernel) v8126302 v8126303
theorem v2031575 : checked 20 2031575 = true := join 20 2031575 (by decide +kernel) v4063150 v4063151
theorem v1015787 : checked 19 1015787 = true := join 19 1015787 (by decide +kernel) v2031574 v2031575
theorem v507893 : checked 18 507893 = true := join 18 507893 (by decide +kernel) v1015786 v1015787
theorem v253946 : checked 17 253946 = true := join 17 253946 (by decide +kernel) v507892 v507893
theorem v1015788 : checked 19 1015788 = true := by decide +kernel
theorem v2031578 : checked 20 2031578 = true := by decide +kernel
theorem v4063158 : checked 21 4063158 = true := by decide +kernel
theorem v4063159 : checked 21 4063159 = true := by decide +kernel
theorem v2031579 : checked 20 2031579 = true := join 20 2031579 (by decide +kernel) v4063158 v4063159
theorem v1015789 : checked 19 1015789 = true := join 19 1015789 (by decide +kernel) v2031578 v2031579
theorem v507894 : checked 18 507894 = true := join 18 507894 (by decide +kernel) v1015788 v1015789
theorem v2031580 : checked 20 2031580 = true := by decide +kernel
theorem v4063162 : checked 21 4063162 = true := by decide +kernel
theorem v8126326 : checked 22 8126326 = true := by decide +kernel
theorem v16252654 : checked 23 16252654 = true := by decide +kernel
theorem v32505310 : checked 24 32505310 = true := by decide +kernel
theorem v65010622 : checked 25 65010622 = true := by decide +kernel
theorem v65010623 : checked 25 65010623 = true := by decide +kernel
theorem v32505311 : checked 24 32505311 = true := join 24 32505311 (by decide +kernel) v65010622 v65010623
theorem v16252655 : checked 23 16252655 = true := join 23 16252655 (by decide +kernel) v32505310 v32505311
theorem v8126327 : checked 22 8126327 = true := join 22 8126327 (by decide +kernel) v16252654 v16252655
theorem v4063163 : checked 21 4063163 = true := join 21 4063163 (by decide +kernel) v8126326 v8126327
theorem v2031581 : checked 20 2031581 = true := join 20 2031581 (by decide +kernel) v4063162 v4063163
theorem v1015790 : checked 19 1015790 = true := join 19 1015790 (by decide +kernel) v2031580 v2031581
theorem v4063164 : checked 21 4063164 = true := by decide +kernel
theorem v8126330 : checked 22 8126330 = true := by decide +kernel
theorem v16252662 : checked 23 16252662 = true := by decide +kernel
theorem v32505326 : checked 24 32505326 = true := by decide +kernel
theorem v32505327 : checked 24 32505327 = true := by decide +kernel
theorem v16252663 : checked 23 16252663 = true := join 23 16252663 (by decide +kernel) v32505326 v32505327
theorem v8126331 : checked 22 8126331 = true := join 22 8126331 (by decide +kernel) v16252662 v16252663
theorem v4063165 : checked 21 4063165 = true := join 21 4063165 (by decide +kernel) v8126330 v8126331
theorem v2031582 : checked 20 2031582 = true := join 20 2031582 (by decide +kernel) v4063164 v4063165
theorem v4063166 : checked 21 4063166 = true := by decide +kernel
theorem v16252668 : checked 23 16252668 = true := by decide +kernel
theorem v32505338 : checked 24 32505338 = true := by decide +kernel
theorem v65010678 : checked 25 65010678 = true := by decide +kernel
theorem v130021358 : checked 26 130021358 = true := by decide +kernel
theorem v130021359 : checked 26 130021359 = true := by decide +kernel
theorem v65010679 : checked 25 65010679 = true := join 25 65010679 (by decide +kernel) v130021358 v130021359
theorem v32505339 : checked 24 32505339 = true := join 24 32505339 (by decide +kernel) v65010678 v65010679
theorem v16252669 : checked 23 16252669 = true := join 23 16252669 (by decide +kernel) v32505338 v32505339
theorem v8126334 : checked 22 8126334 = true := join 22 8126334 (by decide +kernel) v16252668 v16252669
theorem v32505340 : checked 24 32505340 = true := by decide +kernel
theorem v32505341 : checked 24 32505341 = true := by decide +kernel
theorem v16252670 : checked 23 16252670 = true := join 23 16252670 (by decide +kernel) v32505340 v32505341
theorem v32505342 : checked 24 32505342 = true := by decide +kernel
theorem v65010686 : checked 25 65010686 = true := by decide +kernel
theorem v130021374 : checked 26 130021374 = true := by decide +kernel
theorem v260042750 : checked 27 260042750 = true := by decide +kernel
theorem v520085502 : checked 28 520085502 = true := by decide +kernel
theorem v1040171006 : checked 29 1040171006 = true := by decide +kernel
theorem v2080342014 : checked 30 2080342014 = true := by decide +kernel
theorem v4160684030 : checked 31 4160684030 = true := by decide +kernel
theorem v8321368062 : checked 32 8321368062 = true := by decide +kernel
theorem v16642736126 : checked 33 16642736126 = true := by decide +kernel
theorem v33285472254 : checked 34 33285472254 = true := by decide +kernel
theorem v66570944510 : checked 35 66570944510 = true := by decide +kernel
theorem v133141889022 : checked 36 133141889022 = true := by decide +kernel
theorem v266283778046 : checked 37 266283778046 = true := by decide +kernel
theorem v532567556094 : checked 38 532567556094 = true := by decide +kernel
theorem v1065135112190 : checked 39 1065135112190 = true := by decide +kernel
theorem v2130270224382 : checked 40 2130270224382 = true := by decide +kernel
theorem v4260540448766 : checked 41 4260540448766 = true := by decide +kernel
theorem v8521080897534 : checked 42 8521080897534 = true := by decide +kernel
theorem v17042161795070 : checked 43 17042161795070 = true := by decide +kernel
theorem v34084323590142 : checked 44 34084323590142 = true := by decide +kernel
theorem v68168647180286 : checked 45 68168647180286 = true := by decide +kernel
theorem v136337294360574 : checked 46 136337294360574 = true := by decide +kernel
theorem v272674588721150 : checked 47 272674588721150 = true := by decide +kernel
theorem v272674588721151 : checked 47 272674588721151 = true := by decide +kernel
theorem v136337294360575 : checked 46 136337294360575 = true := join 46 136337294360575 (by decide +kernel) v272674588721150 v272674588721151
theorem v68168647180287 : checked 45 68168647180287 = true := join 45 68168647180287 (by decide +kernel) v136337294360574 v136337294360575
theorem v34084323590143 : checked 44 34084323590143 = true := join 44 34084323590143 (by decide +kernel) v68168647180286 v68168647180287
theorem v17042161795071 : checked 43 17042161795071 = true := join 43 17042161795071 (by decide +kernel) v34084323590142 v34084323590143
theorem v8521080897535 : checked 42 8521080897535 = true := join 42 8521080897535 (by decide +kernel) v17042161795070 v17042161795071
theorem v4260540448767 : checked 41 4260540448767 = true := join 41 4260540448767 (by decide +kernel) v8521080897534 v8521080897535
theorem v2130270224383 : checked 40 2130270224383 = true := join 40 2130270224383 (by decide +kernel) v4260540448766 v4260540448767
theorem v1065135112191 : checked 39 1065135112191 = true := join 39 1065135112191 (by decide +kernel) v2130270224382 v2130270224383
theorem v532567556095 : checked 38 532567556095 = true := join 38 532567556095 (by decide +kernel) v1065135112190 v1065135112191
theorem v266283778047 : checked 37 266283778047 = true := join 37 266283778047 (by decide +kernel) v532567556094 v532567556095
theorem v133141889023 : checked 36 133141889023 = true := join 36 133141889023 (by decide +kernel) v266283778046 v266283778047
theorem v66570944511 : checked 35 66570944511 = true := join 35 66570944511 (by decide +kernel) v133141889022 v133141889023
theorem v33285472255 : checked 34 33285472255 = true := join 34 33285472255 (by decide +kernel) v66570944510 v66570944511
theorem v16642736127 : checked 33 16642736127 = true := join 33 16642736127 (by decide +kernel) v33285472254 v33285472255
theorem v8321368063 : checked 32 8321368063 = true := join 32 8321368063 (by decide +kernel) v16642736126 v16642736127
theorem v4160684031 : checked 31 4160684031 = true := join 31 4160684031 (by decide +kernel) v8321368062 v8321368063
theorem v2080342015 : checked 30 2080342015 = true := join 30 2080342015 (by decide +kernel) v4160684030 v4160684031
theorem v1040171007 : checked 29 1040171007 = true := join 29 1040171007 (by decide +kernel) v2080342014 v2080342015
theorem v520085503 : checked 28 520085503 = true := join 28 520085503 (by decide +kernel) v1040171006 v1040171007
theorem v260042751 : checked 27 260042751 = true := join 27 260042751 (by decide +kernel) v520085502 v520085503
theorem v130021375 : checked 26 130021375 = true := join 26 130021375 (by decide +kernel) v260042750 v260042751
theorem v65010687 : checked 25 65010687 = true := join 25 65010687 (by decide +kernel) v130021374 v130021375
theorem v32505343 : checked 24 32505343 = true := join 24 32505343 (by decide +kernel) v65010686 v65010687
theorem v16252671 : checked 23 16252671 = true := join 23 16252671 (by decide +kernel) v32505342 v32505343
theorem v8126335 : checked 22 8126335 = true := join 22 8126335 (by decide +kernel) v16252670 v16252671
theorem v4063167 : checked 21 4063167 = true := join 21 4063167 (by decide +kernel) v8126334 v8126335
theorem v2031583 : checked 20 2031583 = true := join 20 2031583 (by decide +kernel) v4063166 v4063167
theorem v1015791 : checked 19 1015791 = true := join 19 1015791 (by decide +kernel) v2031582 v2031583
theorem v507895 : checked 18 507895 = true := join 18 507895 (by decide +kernel) v1015790 v1015791
theorem v253947 : checked 17 253947 = true := join 17 253947 (by decide +kernel) v507894 v507895
theorem v126973 : checked 16 126973 = true := join 16 126973 (by decide +kernel) v253946 v253947
theorem v63486 : checked 15 63486 = true := join 15 63486 (by decide +kernel) v126972 v126973
theorem v507896 : checked 18 507896 = true := by decide +kernel
theorem v507897 : checked 18 507897 = true := by decide +kernel
theorem v253948 : checked 17 253948 = true := join 17 253948 (by decide +kernel) v507896 v507897
theorem v507898 : checked 18 507898 = true := by decide +kernel
theorem v2031596 : checked 20 2031596 = true := by decide +kernel
theorem v2031597 : checked 20 2031597 = true := by decide +kernel
theorem v1015798 : checked 19 1015798 = true := join 19 1015798 (by decide +kernel) v2031596 v2031597
theorem v2031598 : checked 20 2031598 = true := by decide +kernel
theorem v4063198 : checked 21 4063198 = true := by decide +kernel
theorem v8126398 : checked 22 8126398 = true := by decide +kernel
theorem v16252798 : checked 23 16252798 = true := by decide +kernel
theorem v32505598 : checked 24 32505598 = true := by decide +kernel
theorem v65011198 : checked 25 65011198 = true := by decide +kernel
theorem v130022398 : checked 26 130022398 = true := by decide +kernel
theorem v260044798 : checked 27 260044798 = true := by decide +kernel
theorem v520089598 : checked 28 520089598 = true := by decide +kernel
theorem v1040179198 : checked 29 1040179198 = true := by decide +kernel
theorem v2080358398 : checked 30 2080358398 = true := by decide +kernel
theorem v4160716798 : checked 31 4160716798 = true := by decide +kernel
theorem v8321433598 : checked 32 8321433598 = true := by decide +kernel
theorem v16642867198 : checked 33 16642867198 = true := by decide +kernel
theorem v33285734398 : checked 34 33285734398 = true := by decide +kernel
theorem v66571468798 : checked 35 66571468798 = true := by decide +kernel
theorem v133142937598 : checked 36 133142937598 = true := by decide +kernel
theorem v266285875198 : checked 37 266285875198 = true := by decide +kernel
theorem v532571750398 : checked 38 532571750398 = true := by decide +kernel
theorem v1065143500798 : checked 39 1065143500798 = true := by decide +kernel
theorem v2130287001598 : checked 40 2130287001598 = true := by decide +kernel
theorem v4260574003198 : checked 41 4260574003198 = true := by decide +kernel
theorem v8521148006398 : checked 42 8521148006398 = true := by decide +kernel
theorem v17042296012798 : checked 43 17042296012798 = true := by decide +kernel
theorem v34084592025598 : checked 44 34084592025598 = true := by decide +kernel
theorem v68169184051198 : checked 45 68169184051198 = true := by decide +kernel
theorem v136338368102398 : checked 46 136338368102398 = true := by decide +kernel
theorem v136338368102399 : checked 46 136338368102399 = true := by decide +kernel
theorem v68169184051199 : checked 45 68169184051199 = true := join 45 68169184051199 (by decide +kernel) v136338368102398 v136338368102399
theorem v34084592025599 : checked 44 34084592025599 = true := join 44 34084592025599 (by decide +kernel) v68169184051198 v68169184051199
theorem v17042296012799 : checked 43 17042296012799 = true := join 43 17042296012799 (by decide +kernel) v34084592025598 v34084592025599
theorem v8521148006399 : checked 42 8521148006399 = true := join 42 8521148006399 (by decide +kernel) v17042296012798 v17042296012799
theorem v4260574003199 : checked 41 4260574003199 = true := join 41 4260574003199 (by decide +kernel) v8521148006398 v8521148006399
theorem v2130287001599 : checked 40 2130287001599 = true := join 40 2130287001599 (by decide +kernel) v4260574003198 v4260574003199
theorem v1065143500799 : checked 39 1065143500799 = true := join 39 1065143500799 (by decide +kernel) v2130287001598 v2130287001599
theorem v532571750399 : checked 38 532571750399 = true := join 38 532571750399 (by decide +kernel) v1065143500798 v1065143500799
theorem v266285875199 : checked 37 266285875199 = true := join 37 266285875199 (by decide +kernel) v532571750398 v532571750399
theorem v133142937599 : checked 36 133142937599 = true := join 36 133142937599 (by decide +kernel) v266285875198 v266285875199
theorem v66571468799 : checked 35 66571468799 = true := join 35 66571468799 (by decide +kernel) v133142937598 v133142937599
theorem v33285734399 : checked 34 33285734399 = true := join 34 33285734399 (by decide +kernel) v66571468798 v66571468799
theorem v16642867199 : checked 33 16642867199 = true := join 33 16642867199 (by decide +kernel) v33285734398 v33285734399
theorem v8321433599 : checked 32 8321433599 = true := join 32 8321433599 (by decide +kernel) v16642867198 v16642867199
theorem v4160716799 : checked 31 4160716799 = true := join 31 4160716799 (by decide +kernel) v8321433598 v8321433599
theorem v2080358399 : checked 30 2080358399 = true := join 30 2080358399 (by decide +kernel) v4160716798 v4160716799
theorem v1040179199 : checked 29 1040179199 = true := join 29 1040179199 (by decide +kernel) v2080358398 v2080358399
theorem v520089599 : checked 28 520089599 = true := join 28 520089599 (by decide +kernel) v1040179198 v1040179199
theorem v260044799 : checked 27 260044799 = true := join 27 260044799 (by decide +kernel) v520089598 v520089599
theorem v130022399 : checked 26 130022399 = true := join 26 130022399 (by decide +kernel) v260044798 v260044799
theorem v65011199 : checked 25 65011199 = true := join 25 65011199 (by decide +kernel) v130022398 v130022399
theorem v32505599 : checked 24 32505599 = true := join 24 32505599 (by decide +kernel) v65011198 v65011199
theorem v16252799 : checked 23 16252799 = true := join 23 16252799 (by decide +kernel) v32505598 v32505599
theorem v8126399 : checked 22 8126399 = true := join 22 8126399 (by decide +kernel) v16252798 v16252799
theorem v4063199 : checked 21 4063199 = true := join 21 4063199 (by decide +kernel) v8126398 v8126399
theorem v2031599 : checked 20 2031599 = true := join 20 2031599 (by decide +kernel) v4063198 v4063199
theorem v1015799 : checked 19 1015799 = true := join 19 1015799 (by decide +kernel) v2031598 v2031599
theorem v507899 : checked 18 507899 = true := join 18 507899 (by decide +kernel) v1015798 v1015799
theorem v253949 : checked 17 253949 = true := join 17 253949 (by decide +kernel) v507898 v507899
theorem v126974 : checked 16 126974 = true := join 16 126974 (by decide +kernel) v253948 v253949

end Erdos789
