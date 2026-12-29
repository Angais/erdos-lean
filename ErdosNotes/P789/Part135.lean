import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2147418108 : checked 30 2147418108 = true := by decide +kernel
theorem v4294836218 : checked 31 4294836218 = true := by decide +kernel
theorem v8589672438 : checked 32 8589672438 = true := by decide +kernel
theorem v17179344878 : checked 33 17179344878 = true := by decide +kernel
theorem v34358689758 : checked 34 34358689758 = true := by decide +kernel
theorem v68717379518 : checked 35 68717379518 = true := by decide +kernel
theorem v137434759038 : checked 36 137434759038 = true := by decide +kernel
theorem v274869518078 : checked 37 274869518078 = true := by decide +kernel
theorem v549739036158 : checked 38 549739036158 = true := by decide +kernel
theorem v1099478072318 : checked 39 1099478072318 = true := by decide +kernel
theorem v2198956144638 : checked 40 2198956144638 = true := by decide +kernel
theorem v4397912289278 : checked 41 4397912289278 = true := by decide +kernel
theorem v8795824578558 : checked 42 8795824578558 = true := by decide +kernel
theorem v17591649157118 : checked 43 17591649157118 = true := by decide +kernel
theorem v17591649157119 : checked 43 17591649157119 = true := by decide +kernel
theorem v8795824578559 : checked 42 8795824578559 = true := join 42 8795824578559 (by decide +kernel) v17591649157118 v17591649157119
theorem v4397912289279 : checked 41 4397912289279 = true := join 41 4397912289279 (by decide +kernel) v8795824578558 v8795824578559
theorem v2198956144639 : checked 40 2198956144639 = true := join 40 2198956144639 (by decide +kernel) v4397912289278 v4397912289279
theorem v1099478072319 : checked 39 1099478072319 = true := join 39 1099478072319 (by decide +kernel) v2198956144638 v2198956144639
theorem v549739036159 : checked 38 549739036159 = true := join 38 549739036159 (by decide +kernel) v1099478072318 v1099478072319
theorem v274869518079 : checked 37 274869518079 = true := join 37 274869518079 (by decide +kernel) v549739036158 v549739036159
theorem v137434759039 : checked 36 137434759039 = true := join 36 137434759039 (by decide +kernel) v274869518078 v274869518079
theorem v68717379519 : checked 35 68717379519 = true := join 35 68717379519 (by decide +kernel) v137434759038 v137434759039
theorem v34358689759 : checked 34 34358689759 = true := join 34 34358689759 (by decide +kernel) v68717379518 v68717379519
theorem v17179344879 : checked 33 17179344879 = true := join 33 17179344879 (by decide +kernel) v34358689758 v34358689759
theorem v8589672439 : checked 32 8589672439 = true := join 32 8589672439 (by decide +kernel) v17179344878 v17179344879
theorem v4294836219 : checked 31 4294836219 = true := join 31 4294836219 (by decide +kernel) v8589672438 v8589672439
theorem v2147418109 : checked 30 2147418109 = true := join 30 2147418109 (by decide +kernel) v4294836218 v4294836219
theorem v1073709054 : checked 29 1073709054 = true := join 29 1073709054 (by decide +kernel) v2147418108 v2147418109
theorem v4294836220 : checked 31 4294836220 = true := by decide +kernel
theorem v8589672442 : checked 32 8589672442 = true := by decide +kernel
theorem v17179344886 : checked 33 17179344886 = true := by decide +kernel
theorem v34358689774 : checked 34 34358689774 = true := by decide +kernel
theorem v68717379550 : checked 35 68717379550 = true := by decide +kernel
theorem v137434759102 : checked 36 137434759102 = true := by decide +kernel
theorem v274869518206 : checked 37 274869518206 = true := by decide +kernel
theorem v549739036414 : checked 38 549739036414 = true := by decide +kernel
theorem v1099478072830 : checked 39 1099478072830 = true := by decide +kernel
theorem v2198956145662 : checked 40 2198956145662 = true := by decide +kernel
theorem v4397912291326 : checked 41 4397912291326 = true := by decide +kernel
theorem v8795824582654 : checked 42 8795824582654 = true := by decide +kernel
theorem v8795824582655 : checked 42 8795824582655 = true := by decide +kernel
theorem v4397912291327 : checked 41 4397912291327 = true := join 41 4397912291327 (by decide +kernel) v8795824582654 v8795824582655
theorem v2198956145663 : checked 40 2198956145663 = true := join 40 2198956145663 (by decide +kernel) v4397912291326 v4397912291327
theorem v1099478072831 : checked 39 1099478072831 = true := join 39 1099478072831 (by decide +kernel) v2198956145662 v2198956145663
theorem v549739036415 : checked 38 549739036415 = true := join 38 549739036415 (by decide +kernel) v1099478072830 v1099478072831
theorem v274869518207 : checked 37 274869518207 = true := join 37 274869518207 (by decide +kernel) v549739036414 v549739036415
theorem v137434759103 : checked 36 137434759103 = true := join 36 137434759103 (by decide +kernel) v274869518206 v274869518207
theorem v68717379551 : checked 35 68717379551 = true := join 35 68717379551 (by decide +kernel) v137434759102 v137434759103
theorem v34358689775 : checked 34 34358689775 = true := join 34 34358689775 (by decide +kernel) v68717379550 v68717379551
theorem v17179344887 : checked 33 17179344887 = true := join 33 17179344887 (by decide +kernel) v34358689774 v34358689775
theorem v8589672443 : checked 32 8589672443 = true := join 32 8589672443 (by decide +kernel) v17179344886 v17179344887
theorem v4294836221 : checked 31 4294836221 = true := join 31 4294836221 (by decide +kernel) v8589672442 v8589672443
theorem v2147418110 : checked 30 2147418110 = true := join 30 2147418110 (by decide +kernel) v4294836220 v4294836221
theorem v8589672444 : checked 32 8589672444 = true := by decide +kernel
theorem v17179344890 : checked 33 17179344890 = true := by decide +kernel
theorem v34358689782 : checked 34 34358689782 = true := by decide +kernel
theorem v68717379566 : checked 35 68717379566 = true := by decide +kernel
theorem v137434759134 : checked 36 137434759134 = true := by decide +kernel
theorem v274869518270 : checked 37 274869518270 = true := by decide +kernel
theorem v549739036542 : checked 38 549739036542 = true := by decide +kernel
theorem v1099478073086 : checked 39 1099478073086 = true := by decide +kernel
theorem v2198956146174 : checked 40 2198956146174 = true := by decide +kernel
theorem v4397912292350 : checked 41 4397912292350 = true := by decide +kernel
theorem v8795824584702 : checked 42 8795824584702 = true := by decide +kernel
theorem v8795824584703 : checked 42 8795824584703 = true := by decide +kernel
theorem v4397912292351 : checked 41 4397912292351 = true := join 41 4397912292351 (by decide +kernel) v8795824584702 v8795824584703
theorem v2198956146175 : checked 40 2198956146175 = true := join 40 2198956146175 (by decide +kernel) v4397912292350 v4397912292351
theorem v1099478073087 : checked 39 1099478073087 = true := join 39 1099478073087 (by decide +kernel) v2198956146174 v2198956146175
theorem v549739036543 : checked 38 549739036543 = true := join 38 549739036543 (by decide +kernel) v1099478073086 v1099478073087
theorem v274869518271 : checked 37 274869518271 = true := join 37 274869518271 (by decide +kernel) v549739036542 v549739036543
theorem v137434759135 : checked 36 137434759135 = true := join 36 137434759135 (by decide +kernel) v274869518270 v274869518271
theorem v68717379567 : checked 35 68717379567 = true := join 35 68717379567 (by decide +kernel) v137434759134 v137434759135
theorem v34358689783 : checked 34 34358689783 = true := join 34 34358689783 (by decide +kernel) v68717379566 v68717379567
theorem v17179344891 : checked 33 17179344891 = true := join 33 17179344891 (by decide +kernel) v34358689782 v34358689783
theorem v8589672445 : checked 32 8589672445 = true := join 32 8589672445 (by decide +kernel) v17179344890 v17179344891
theorem v4294836222 : checked 31 4294836222 = true := join 31 4294836222 (by decide +kernel) v8589672444 v8589672445
theorem v17179344892 : checked 33 17179344892 = true := by decide +kernel
theorem v34358689786 : checked 34 34358689786 = true := by decide +kernel
theorem v68717379574 : checked 35 68717379574 = true := by decide +kernel
theorem v137434759150 : checked 36 137434759150 = true := by decide +kernel
theorem v274869518302 : checked 37 274869518302 = true := by decide +kernel
theorem v549739036606 : checked 38 549739036606 = true := by decide +kernel
theorem v1099478073214 : checked 39 1099478073214 = true := by decide +kernel
theorem v2198956146430 : checked 40 2198956146430 = true := by decide +kernel
theorem v2198956146431 : checked 40 2198956146431 = true := by decide +kernel
theorem v1099478073215 : checked 39 1099478073215 = true := join 39 1099478073215 (by decide +kernel) v2198956146430 v2198956146431
theorem v549739036607 : checked 38 549739036607 = true := join 38 549739036607 (by decide +kernel) v1099478073214 v1099478073215
theorem v274869518303 : checked 37 274869518303 = true := join 37 274869518303 (by decide +kernel) v549739036606 v549739036607
theorem v137434759151 : checked 36 137434759151 = true := join 36 137434759151 (by decide +kernel) v274869518302 v274869518303
theorem v68717379575 : checked 35 68717379575 = true := join 35 68717379575 (by decide +kernel) v137434759150 v137434759151
theorem v34358689787 : checked 34 34358689787 = true := join 34 34358689787 (by decide +kernel) v68717379574 v68717379575
theorem v17179344893 : checked 33 17179344893 = true := join 33 17179344893 (by decide +kernel) v34358689786 v34358689787
theorem v8589672446 : checked 32 8589672446 = true := join 32 8589672446 (by decide +kernel) v17179344892 v17179344893
theorem v34358689788 : checked 34 34358689788 = true := by decide +kernel
theorem v68717379578 : checked 35 68717379578 = true := by decide +kernel
theorem v137434759158 : checked 36 137434759158 = true := by decide +kernel
theorem v274869518318 : checked 37 274869518318 = true := by decide +kernel
theorem v549739036638 : checked 38 549739036638 = true := by decide +kernel
theorem v1099478073278 : checked 39 1099478073278 = true := by decide +kernel
theorem v2198956146558 : checked 40 2198956146558 = true := by decide +kernel
theorem v4397912293118 : checked 41 4397912293118 = true := by decide +kernel
theorem v8795824586238 : checked 42 8795824586238 = true := by decide +kernel
theorem v17591649172478 : checked 43 17591649172478 = true := by decide +kernel
theorem v35183298344958 : checked 44 35183298344958 = true := by decide +kernel
theorem v35183298344959 : checked 44 35183298344959 = true := by decide +kernel
theorem v17591649172479 : checked 43 17591649172479 = true := join 43 17591649172479 (by decide +kernel) v35183298344958 v35183298344959
theorem v8795824586239 : checked 42 8795824586239 = true := join 42 8795824586239 (by decide +kernel) v17591649172478 v17591649172479
theorem v4397912293119 : checked 41 4397912293119 = true := join 41 4397912293119 (by decide +kernel) v8795824586238 v8795824586239
theorem v2198956146559 : checked 40 2198956146559 = true := join 40 2198956146559 (by decide +kernel) v4397912293118 v4397912293119
theorem v1099478073279 : checked 39 1099478073279 = true := join 39 1099478073279 (by decide +kernel) v2198956146558 v2198956146559
theorem v549739036639 : checked 38 549739036639 = true := join 38 549739036639 (by decide +kernel) v1099478073278 v1099478073279
theorem v274869518319 : checked 37 274869518319 = true := join 37 274869518319 (by decide +kernel) v549739036638 v549739036639
theorem v137434759159 : checked 36 137434759159 = true := join 36 137434759159 (by decide +kernel) v274869518318 v274869518319
theorem v68717379579 : checked 35 68717379579 = true := join 35 68717379579 (by decide +kernel) v137434759158 v137434759159
theorem v34358689789 : checked 34 34358689789 = true := join 34 34358689789 (by decide +kernel) v68717379578 v68717379579
theorem v17179344894 : checked 33 17179344894 = true := join 33 17179344894 (by decide +kernel) v34358689788 v34358689789
theorem v68717379580 : checked 35 68717379580 = true := by decide +kernel
theorem v137434759162 : checked 36 137434759162 = true := by decide +kernel
theorem v274869518326 : checked 37 274869518326 = true := by decide +kernel
theorem v549739036654 : checked 38 549739036654 = true := by decide +kernel
theorem v1099478073310 : checked 39 1099478073310 = true := by decide +kernel
theorem v2198956146622 : checked 40 2198956146622 = true := by decide +kernel
theorem v2198956146623 : checked 40 2198956146623 = true := by decide +kernel
theorem v1099478073311 : checked 39 1099478073311 = true := join 39 1099478073311 (by decide +kernel) v2198956146622 v2198956146623
theorem v549739036655 : checked 38 549739036655 = true := join 38 549739036655 (by decide +kernel) v1099478073310 v1099478073311
theorem v274869518327 : checked 37 274869518327 = true := join 37 274869518327 (by decide +kernel) v549739036654 v549739036655
theorem v137434759163 : checked 36 137434759163 = true := join 36 137434759163 (by decide +kernel) v274869518326 v274869518327
theorem v68717379581 : checked 35 68717379581 = true := join 35 68717379581 (by decide +kernel) v137434759162 v137434759163
theorem v34358689790 : checked 34 34358689790 = true := join 34 34358689790 (by decide +kernel) v68717379580 v68717379581
theorem v137434759164 : checked 36 137434759164 = true := by decide +kernel
theorem v274869518330 : checked 37 274869518330 = true := by decide +kernel
theorem v549739036662 : checked 38 549739036662 = true := by decide +kernel
theorem v1099478073326 : checked 39 1099478073326 = true := by decide +kernel
theorem v2198956146654 : checked 40 2198956146654 = true := by decide +kernel
theorem v4397912293310 : checked 41 4397912293310 = true := by decide +kernel
theorem v8795824586622 : checked 42 8795824586622 = true := by decide +kernel
theorem v17591649173246 : checked 43 17591649173246 = true := by decide +kernel
theorem v17591649173247 : checked 43 17591649173247 = true := by decide +kernel
theorem v8795824586623 : checked 42 8795824586623 = true := join 42 8795824586623 (by decide +kernel) v17591649173246 v17591649173247
theorem v4397912293311 : checked 41 4397912293311 = true := join 41 4397912293311 (by decide +kernel) v8795824586622 v8795824586623
theorem v2198956146655 : checked 40 2198956146655 = true := join 40 2198956146655 (by decide +kernel) v4397912293310 v4397912293311
theorem v1099478073327 : checked 39 1099478073327 = true := join 39 1099478073327 (by decide +kernel) v2198956146654 v2198956146655
theorem v549739036663 : checked 38 549739036663 = true := join 38 549739036663 (by decide +kernel) v1099478073326 v1099478073327
theorem v274869518331 : checked 37 274869518331 = true := join 37 274869518331 (by decide +kernel) v549739036662 v549739036663
theorem v137434759165 : checked 36 137434759165 = true := join 36 137434759165 (by decide +kernel) v274869518330 v274869518331
theorem v68717379582 : checked 35 68717379582 = true := join 35 68717379582 (by decide +kernel) v137434759164 v137434759165
theorem v274869518332 : checked 37 274869518332 = true := by decide +kernel
theorem v549739036666 : checked 38 549739036666 = true := by decide +kernel
theorem v1099478073334 : checked 39 1099478073334 = true := by decide +kernel
theorem v2198956146670 : checked 40 2198956146670 = true := by decide +kernel
theorem v2198956146671 : checked 40 2198956146671 = true := by decide +kernel
theorem v1099478073335 : checked 39 1099478073335 = true := join 39 1099478073335 (by decide +kernel) v2198956146670 v2198956146671
theorem v549739036667 : checked 38 549739036667 = true := join 38 549739036667 (by decide +kernel) v1099478073334 v1099478073335
theorem v274869518333 : checked 37 274869518333 = true := join 37 274869518333 (by decide +kernel) v549739036666 v549739036667
theorem v137434759166 : checked 36 137434759166 = true := join 36 137434759166 (by decide +kernel) v274869518332 v274869518333
theorem v549739036668 : checked 38 549739036668 = true := by decide +kernel
theorem v1099478073338 : checked 39 1099478073338 = true := by decide +kernel
theorem v2198956146678 : checked 40 2198956146678 = true := by decide +kernel
theorem v4397912293358 : checked 41 4397912293358 = true := by decide +kernel
theorem v8795824586718 : checked 42 8795824586718 = true := by decide +kernel
theorem v17591649173438 : checked 43 17591649173438 = true := by decide +kernel
theorem v17591649173439 : checked 43 17591649173439 = true := by decide +kernel
theorem v8795824586719 : checked 42 8795824586719 = true := join 42 8795824586719 (by decide +kernel) v17591649173438 v17591649173439
theorem v4397912293359 : checked 41 4397912293359 = true := join 41 4397912293359 (by decide +kernel) v8795824586718 v8795824586719
theorem v2198956146679 : checked 40 2198956146679 = true := join 40 2198956146679 (by decide +kernel) v4397912293358 v4397912293359
theorem v1099478073339 : checked 39 1099478073339 = true := join 39 1099478073339 (by decide +kernel) v2198956146678 v2198956146679
theorem v549739036669 : checked 38 549739036669 = true := join 38 549739036669 (by decide +kernel) v1099478073338 v1099478073339
theorem v274869518334 : checked 37 274869518334 = true := join 37 274869518334 (by decide +kernel) v549739036668 v549739036669
theorem v1099478073340 : checked 39 1099478073340 = true := by decide +kernel
theorem v2198956146682 : checked 40 2198956146682 = true := by decide +kernel
theorem v4397912293366 : checked 41 4397912293366 = true := by decide +kernel
theorem v4397912293367 : checked 41 4397912293367 = true := by decide +kernel
theorem v2198956146683 : checked 40 2198956146683 = true := join 40 2198956146683 (by decide +kernel) v4397912293366 v4397912293367
theorem v1099478073341 : checked 39 1099478073341 = true := join 39 1099478073341 (by decide +kernel) v2198956146682 v2198956146683
theorem v549739036670 : checked 38 549739036670 = true := join 38 549739036670 (by decide +kernel) v1099478073340 v1099478073341
theorem v2198956146684 : checked 40 2198956146684 = true := by decide +kernel
theorem v4397912293370 : checked 41 4397912293370 = true := by decide +kernel
theorem v8795824586742 : checked 42 8795824586742 = true := by decide +kernel
theorem v8795824586743 : checked 42 8795824586743 = true := by decide +kernel
theorem v4397912293371 : checked 41 4397912293371 = true := join 41 4397912293371 (by decide +kernel) v8795824586742 v8795824586743
theorem v2198956146685 : checked 40 2198956146685 = true := join 40 2198956146685 (by decide +kernel) v4397912293370 v4397912293371
theorem v1099478073342 : checked 39 1099478073342 = true := join 39 1099478073342 (by decide +kernel) v2198956146684 v2198956146685
theorem v4397912293372 : checked 41 4397912293372 = true := by decide +kernel
theorem v8795824586746 : checked 42 8795824586746 = true := by decide +kernel
theorem v17591649173494 : checked 43 17591649173494 = true := by decide +kernel
theorem v35183298346990 : checked 44 35183298346990 = true := by decide +kernel
theorem v35183298346991 : checked 44 35183298346991 = true := by decide +kernel
theorem v17591649173495 : checked 43 17591649173495 = true := join 43 17591649173495 (by decide +kernel) v35183298346990 v35183298346991
theorem v8795824586747 : checked 42 8795824586747 = true := join 42 8795824586747 (by decide +kernel) v17591649173494 v17591649173495
theorem v4397912293373 : checked 41 4397912293373 = true := join 41 4397912293373 (by decide +kernel) v8795824586746 v8795824586747
theorem v2198956146686 : checked 40 2198956146686 = true := join 40 2198956146686 (by decide +kernel) v4397912293372 v4397912293373
theorem v8795824586748 : checked 42 8795824586748 = true := by decide +kernel
theorem v8795824586749 : checked 42 8795824586749 = true := by decide +kernel
theorem v4397912293374 : checked 41 4397912293374 = true := join 41 4397912293374 (by decide +kernel) v8795824586748 v8795824586749
theorem v17591649173500 : checked 43 17591649173500 = true := by decide +kernel
theorem v35183298347002 : checked 44 35183298347002 = true := by decide +kernel
theorem v35183298347003 : checked 44 35183298347003 = true := by decide +kernel
theorem v17591649173501 : checked 43 17591649173501 = true := join 43 17591649173501 (by decide +kernel) v35183298347002 v35183298347003
theorem v8795824586750 : checked 42 8795824586750 = true := join 42 8795824586750 (by decide +kernel) v17591649173500 v17591649173501
theorem v17591649173502 : checked 43 17591649173502 = true := by decide +kernel
theorem v70366596694012 : checked 45 70366596694012 = true := by decide +kernel
theorem v70366596694013 : checked 45 70366596694013 = true := by decide +kernel
theorem v35183298347006 : checked 44 35183298347006 = true := join 44 35183298347006 (by decide +kernel) v70366596694012 v70366596694013
theorem v70366596694014 : checked 45 70366596694014 = true := by decide +kernel
theorem v140733193388030 : checked 46 140733193388030 = true := by decide +kernel
theorem v281466386776062 : checked 47 281466386776062 = true := by decide +kernel
theorem v562932773552126 : checked 48 562932773552126 = true := by decide +kernel
theorem v1125865547104254 : checked 49 1125865547104254 = true := by decide +kernel
theorem v2251731094208510 : checked 50 2251731094208510 = true := by decide +kernel
theorem v4503462188417022 : checked 51 4503462188417022 = true := by decide +kernel
theorem v9006924376834046 : checked 52 9006924376834046 = true := by decide +kernel
theorem v18013848753668094 : checked 53 18013848753668094 = true := by decide +kernel
theorem v18013848753668095 : checked 53 18013848753668095 = true := by decide +kernel
theorem v9006924376834047 : checked 52 9006924376834047 = true := join 52 9006924376834047 (by decide +kernel) v18013848753668094 v18013848753668095
theorem v4503462188417023 : checked 51 4503462188417023 = true := join 51 4503462188417023 (by decide +kernel) v9006924376834046 v9006924376834047
theorem v2251731094208511 : checked 50 2251731094208511 = true := join 50 2251731094208511 (by decide +kernel) v4503462188417022 v4503462188417023
theorem v1125865547104255 : checked 49 1125865547104255 = true := join 49 1125865547104255 (by decide +kernel) v2251731094208510 v2251731094208511
theorem v562932773552127 : checked 48 562932773552127 = true := join 48 562932773552127 (by decide +kernel) v1125865547104254 v1125865547104255
theorem v281466386776063 : checked 47 281466386776063 = true := join 47 281466386776063 (by decide +kernel) v562932773552126 v562932773552127
theorem v140733193388031 : checked 46 140733193388031 = true := join 46 140733193388031 (by decide +kernel) v281466386776062 v281466386776063
theorem v70366596694015 : checked 45 70366596694015 = true := join 45 70366596694015 (by decide +kernel) v140733193388030 v140733193388031
theorem v35183298347007 : checked 44 35183298347007 = true := join 44 35183298347007 (by decide +kernel) v70366596694014 v70366596694015
theorem v17591649173503 : checked 43 17591649173503 = true := join 43 17591649173503 (by decide +kernel) v35183298347006 v35183298347007
theorem v8795824586751 : checked 42 8795824586751 = true := join 42 8795824586751 (by decide +kernel) v17591649173502 v17591649173503
theorem v4397912293375 : checked 41 4397912293375 = true := join 41 4397912293375 (by decide +kernel) v8795824586750 v8795824586751
theorem v2198956146687 : checked 40 2198956146687 = true := join 40 2198956146687 (by decide +kernel) v4397912293374 v4397912293375
theorem v1099478073343 : checked 39 1099478073343 = true := join 39 1099478073343 (by decide +kernel) v2198956146686 v2198956146687
theorem v549739036671 : checked 38 549739036671 = true := join 38 549739036671 (by decide +kernel) v1099478073342 v1099478073343
theorem v274869518335 : checked 37 274869518335 = true := join 37 274869518335 (by decide +kernel) v549739036670 v549739036671
theorem v137434759167 : checked 36 137434759167 = true := join 36 137434759167 (by decide +kernel) v274869518334 v274869518335
theorem v68717379583 : checked 35 68717379583 = true := join 35 68717379583 (by decide +kernel) v137434759166 v137434759167
theorem v34358689791 : checked 34 34358689791 = true := join 34 34358689791 (by decide +kernel) v68717379582 v68717379583
theorem v17179344895 : checked 33 17179344895 = true := join 33 17179344895 (by decide +kernel) v34358689790 v34358689791
theorem v8589672447 : checked 32 8589672447 = true := join 32 8589672447 (by decide +kernel) v17179344894 v17179344895
theorem v4294836223 : checked 31 4294836223 = true := join 31 4294836223 (by decide +kernel) v8589672446 v8589672447
theorem v2147418111 : checked 30 2147418111 = true := join 30 2147418111 (by decide +kernel) v4294836222 v4294836223
theorem v1073709055 : checked 29 1073709055 = true := join 29 1073709055 (by decide +kernel) v2147418110 v2147418111
theorem v536854527 : checked 28 536854527 = true := join 28 536854527 (by decide +kernel) v1073709054 v1073709055
theorem v262136 : checked 17 262136 = true := by decide +kernel
theorem v524274 : checked 18 524274 = true := by decide +kernel
theorem v1048550 : checked 19 1048550 = true := by decide +kernel
theorem v2097102 : checked 20 2097102 = true := by decide +kernel
theorem v4194206 : checked 21 4194206 = true := by decide +kernel
theorem v8388414 : checked 22 8388414 = true := by decide +kernel
theorem v16776830 : checked 23 16776830 = true := by decide +kernel
theorem v33553662 : checked 24 33553662 = true := by decide +kernel
theorem v67107326 : checked 25 67107326 = true := by decide +kernel
theorem v134214654 : checked 26 134214654 = true := by decide +kernel
theorem v268429310 : checked 27 268429310 = true := by decide +kernel
theorem v536858622 : checked 28 536858622 = true := by decide +kernel
theorem v1073717246 : checked 29 1073717246 = true := by decide +kernel
theorem v2147434494 : checked 30 2147434494 = true := by decide +kernel
theorem v4294868990 : checked 31 4294868990 = true := by decide +kernel
theorem v8589737982 : checked 32 8589737982 = true := by decide +kernel
theorem v17179475966 : checked 33 17179475966 = true := by decide +kernel
theorem v34358951934 : checked 34 34358951934 = true := by decide +kernel
theorem v68717903870 : checked 35 68717903870 = true := by decide +kernel
theorem v137435807742 : checked 36 137435807742 = true := by decide +kernel
theorem v274871615486 : checked 37 274871615486 = true := by decide +kernel
theorem v549743230974 : checked 38 549743230974 = true := by decide +kernel
theorem v549743230975 : checked 38 549743230975 = true := by decide +kernel
theorem v274871615487 : checked 37 274871615487 = true := join 37 274871615487 (by decide +kernel) v549743230974 v549743230975
theorem v137435807743 : checked 36 137435807743 = true := join 36 137435807743 (by decide +kernel) v274871615486 v274871615487
theorem v68717903871 : checked 35 68717903871 = true := join 35 68717903871 (by decide +kernel) v137435807742 v137435807743
theorem v34358951935 : checked 34 34358951935 = true := join 34 34358951935 (by decide +kernel) v68717903870 v68717903871
theorem v17179475967 : checked 33 17179475967 = true := join 33 17179475967 (by decide +kernel) v34358951934 v34358951935
theorem v8589737983 : checked 32 8589737983 = true := join 32 8589737983 (by decide +kernel) v17179475966 v17179475967
theorem v4294868991 : checked 31 4294868991 = true := join 31 4294868991 (by decide +kernel) v8589737982 v8589737983
theorem v2147434495 : checked 30 2147434495 = true := join 30 2147434495 (by decide +kernel) v4294868990 v4294868991
theorem v1073717247 : checked 29 1073717247 = true := join 29 1073717247 (by decide +kernel) v2147434494 v2147434495
theorem v536858623 : checked 28 536858623 = true := join 28 536858623 (by decide +kernel) v1073717246 v1073717247
theorem v268429311 : checked 27 268429311 = true := join 27 268429311 (by decide +kernel) v536858622 v536858623
theorem v134214655 : checked 26 134214655 = true := join 26 134214655 (by decide +kernel) v268429310 v268429311
theorem v67107327 : checked 25 67107327 = true := join 25 67107327 (by decide +kernel) v134214654 v134214655
theorem v33553663 : checked 24 33553663 = true := join 24 33553663 (by decide +kernel) v67107326 v67107327
theorem v16776831 : checked 23 16776831 = true := join 23 16776831 (by decide +kernel) v33553662 v33553663
theorem v8388415 : checked 22 8388415 = true := join 22 8388415 (by decide +kernel) v16776830 v16776831
theorem v4194207 : checked 21 4194207 = true := join 21 4194207 (by decide +kernel) v8388414 v8388415
theorem v2097103 : checked 20 2097103 = true := join 20 2097103 (by decide +kernel) v4194206 v4194207
theorem v1048551 : checked 19 1048551 = true := join 19 1048551 (by decide +kernel) v2097102 v2097103
theorem v524275 : checked 18 524275 = true := join 18 524275 (by decide +kernel) v1048550 v1048551
theorem v262137 : checked 17 262137 = true := join 17 262137 (by decide +kernel) v524274 v524275
theorem v131068 : checked 16 131068 = true := join 16 131068 (by decide +kernel) v262136 v262137

end Erdos789
