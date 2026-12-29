import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1784 : checked 10 1784 = true := by decide +kernel
theorem v3570 : checked 11 3570 = true := by decide +kernel
theorem v7142 : checked 12 7142 = true := by decide +kernel
theorem v14286 : checked 13 14286 = true := by decide +kernel
theorem v28574 : checked 14 28574 = true := by decide +kernel
theorem v57150 : checked 15 57150 = true := by decide +kernel
theorem v114302 : checked 16 114302 = true := by decide +kernel
theorem v228606 : checked 17 228606 = true := by decide +kernel
theorem v457214 : checked 18 457214 = true := by decide +kernel
theorem v914430 : checked 19 914430 = true := by decide +kernel
theorem v914431 : checked 19 914431 = true := by decide +kernel
theorem v457215 : checked 18 457215 = true := join 18 457215 (by decide +kernel) v914430 v914431
theorem v228607 : checked 17 228607 = true := join 17 228607 (by decide +kernel) v457214 v457215
theorem v114303 : checked 16 114303 = true := join 16 114303 (by decide +kernel) v228606 v228607
theorem v57151 : checked 15 57151 = true := join 15 57151 (by decide +kernel) v114302 v114303
theorem v28575 : checked 14 28575 = true := join 14 28575 (by decide +kernel) v57150 v57151
theorem v14287 : checked 13 14287 = true := join 13 14287 (by decide +kernel) v28574 v28575
theorem v7143 : checked 12 7143 = true := join 12 7143 (by decide +kernel) v14286 v14287
theorem v3571 : checked 11 3571 = true := join 11 3571 (by decide +kernel) v7142 v7143
theorem v1785 : checked 10 1785 = true := join 10 1785 (by decide +kernel) v3570 v3571
theorem v892 : checked 9 892 = true := join 9 892 (by decide +kernel) v1784 v1785
theorem v3572 : checked 11 3572 = true := by decide +kernel
theorem v7146 : checked 12 7146 = true := by decide +kernel
theorem v14294 : checked 13 14294 = true := by decide +kernel
theorem v28590 : checked 14 28590 = true := by decide +kernel
theorem v57182 : checked 15 57182 = true := by decide +kernel
theorem v114366 : checked 16 114366 = true := by decide +kernel
theorem v114367 : checked 16 114367 = true := by decide +kernel
theorem v57183 : checked 15 57183 = true := join 15 57183 (by decide +kernel) v114366 v114367
theorem v28591 : checked 14 28591 = true := join 14 28591 (by decide +kernel) v57182 v57183
theorem v14295 : checked 13 14295 = true := join 13 14295 (by decide +kernel) v28590 v28591
theorem v7147 : checked 12 7147 = true := join 12 7147 (by decide +kernel) v14294 v14295
theorem v3573 : checked 11 3573 = true := join 11 3573 (by decide +kernel) v7146 v7147
theorem v1786 : checked 10 1786 = true := join 10 1786 (by decide +kernel) v3572 v3573
theorem v7148 : checked 12 7148 = true := by decide +kernel
theorem v14298 : checked 13 14298 = true := by decide +kernel
theorem v28598 : checked 14 28598 = true := by decide +kernel
theorem v57198 : checked 15 57198 = true := by decide +kernel
theorem v114398 : checked 16 114398 = true := by decide +kernel
theorem v228798 : checked 17 228798 = true := by decide +kernel
theorem v457598 : checked 18 457598 = true := by decide +kernel
theorem v915198 : checked 19 915198 = true := by decide +kernel
theorem v1830398 : checked 20 1830398 = true := by decide +kernel
theorem v3660798 : checked 21 3660798 = true := by decide +kernel
theorem v7321598 : checked 22 7321598 = true := by decide +kernel
theorem v14643198 : checked 23 14643198 = true := by decide +kernel
theorem v14643199 : checked 23 14643199 = true := by decide +kernel
theorem v7321599 : checked 22 7321599 = true := join 22 7321599 (by decide +kernel) v14643198 v14643199
theorem v3660799 : checked 21 3660799 = true := join 21 3660799 (by decide +kernel) v7321598 v7321599
theorem v1830399 : checked 20 1830399 = true := join 20 1830399 (by decide +kernel) v3660798 v3660799
theorem v915199 : checked 19 915199 = true := join 19 915199 (by decide +kernel) v1830398 v1830399
theorem v457599 : checked 18 457599 = true := join 18 457599 (by decide +kernel) v915198 v915199
theorem v228799 : checked 17 228799 = true := join 17 228799 (by decide +kernel) v457598 v457599
theorem v114399 : checked 16 114399 = true := join 16 114399 (by decide +kernel) v228798 v228799
theorem v57199 : checked 15 57199 = true := join 15 57199 (by decide +kernel) v114398 v114399
theorem v28599 : checked 14 28599 = true := join 14 28599 (by decide +kernel) v57198 v57199
theorem v14299 : checked 13 14299 = true := join 13 14299 (by decide +kernel) v28598 v28599
theorem v7149 : checked 12 7149 = true := join 12 7149 (by decide +kernel) v14298 v14299
theorem v3574 : checked 11 3574 = true := join 11 3574 (by decide +kernel) v7148 v7149
theorem v14300 : checked 13 14300 = true := by decide +kernel
theorem v28602 : checked 14 28602 = true := by decide +kernel
theorem v57206 : checked 15 57206 = true := by decide +kernel
theorem v114414 : checked 16 114414 = true := by decide +kernel
theorem v228830 : checked 17 228830 = true := by decide +kernel
theorem v457662 : checked 18 457662 = true := by decide +kernel
theorem v457663 : checked 18 457663 = true := by decide +kernel
theorem v228831 : checked 17 228831 = true := join 17 228831 (by decide +kernel) v457662 v457663
theorem v114415 : checked 16 114415 = true := join 16 114415 (by decide +kernel) v228830 v228831
theorem v57207 : checked 15 57207 = true := join 15 57207 (by decide +kernel) v114414 v114415
theorem v28603 : checked 14 28603 = true := join 14 28603 (by decide +kernel) v57206 v57207
theorem v14301 : checked 13 14301 = true := join 13 14301 (by decide +kernel) v28602 v28603
theorem v7150 : checked 12 7150 = true := join 12 7150 (by decide +kernel) v14300 v14301
theorem v28604 : checked 14 28604 = true := by decide +kernel
theorem v57210 : checked 15 57210 = true := by decide +kernel
theorem v114422 : checked 16 114422 = true := by decide +kernel
theorem v228846 : checked 17 228846 = true := by decide +kernel
theorem v457694 : checked 18 457694 = true := by decide +kernel
theorem v915390 : checked 19 915390 = true := by decide +kernel
theorem v915391 : checked 19 915391 = true := by decide +kernel
theorem v457695 : checked 18 457695 = true := join 18 457695 (by decide +kernel) v915390 v915391
theorem v228847 : checked 17 228847 = true := join 17 228847 (by decide +kernel) v457694 v457695
theorem v114423 : checked 16 114423 = true := join 16 114423 (by decide +kernel) v228846 v228847
theorem v57211 : checked 15 57211 = true := join 15 57211 (by decide +kernel) v114422 v114423
theorem v28605 : checked 14 28605 = true := join 14 28605 (by decide +kernel) v57210 v57211
theorem v14302 : checked 13 14302 = true := join 13 14302 (by decide +kernel) v28604 v28605
theorem v57212 : checked 15 57212 = true := by decide +kernel
theorem v114426 : checked 16 114426 = true := by decide +kernel
theorem v114427 : checked 16 114427 = true := by decide +kernel
theorem v57213 : checked 15 57213 = true := join 15 57213 (by decide +kernel) v114426 v114427
theorem v28606 : checked 14 28606 = true := join 14 28606 (by decide +kernel) v57212 v57213
theorem v114428 : checked 16 114428 = true := by decide +kernel
theorem v228858 : checked 17 228858 = true := by decide +kernel
theorem v457718 : checked 18 457718 = true := by decide +kernel
theorem v457719 : checked 18 457719 = true := by decide +kernel
theorem v228859 : checked 17 228859 = true := join 17 228859 (by decide +kernel) v457718 v457719
theorem v114429 : checked 16 114429 = true := join 16 114429 (by decide +kernel) v228858 v228859
theorem v57214 : checked 15 57214 = true := join 15 57214 (by decide +kernel) v114428 v114429
theorem v228860 : checked 17 228860 = true := by decide +kernel
theorem v457722 : checked 18 457722 = true := by decide +kernel
theorem v457723 : checked 18 457723 = true := by decide +kernel
theorem v228861 : checked 17 228861 = true := join 17 228861 (by decide +kernel) v457722 v457723
theorem v114430 : checked 16 114430 = true := join 16 114430 (by decide +kernel) v228860 v228861
theorem v457724 : checked 18 457724 = true := by decide +kernel
theorem v915450 : checked 19 915450 = true := by decide +kernel
theorem v1830902 : checked 20 1830902 = true := by decide +kernel
theorem v3661806 : checked 21 3661806 = true := by decide +kernel
theorem v3661807 : checked 21 3661807 = true := by decide +kernel
theorem v1830903 : checked 20 1830903 = true := join 20 1830903 (by decide +kernel) v3661806 v3661807
theorem v915451 : checked 19 915451 = true := join 19 915451 (by decide +kernel) v1830902 v1830903
theorem v457725 : checked 18 457725 = true := join 18 457725 (by decide +kernel) v915450 v915451
theorem v228862 : checked 17 228862 = true := join 17 228862 (by decide +kernel) v457724 v457725
theorem v915452 : checked 19 915452 = true := by decide +kernel
theorem v1830906 : checked 20 1830906 = true := by decide +kernel
theorem v3661814 : checked 21 3661814 = true := by decide +kernel
theorem v7323630 : checked 22 7323630 = true := by decide +kernel
theorem v7323631 : checked 22 7323631 = true := by decide +kernel
theorem v3661815 : checked 21 3661815 = true := join 21 3661815 (by decide +kernel) v7323630 v7323631
theorem v1830907 : checked 20 1830907 = true := join 20 1830907 (by decide +kernel) v3661814 v3661815
theorem v915453 : checked 19 915453 = true := join 19 915453 (by decide +kernel) v1830906 v1830907
theorem v457726 : checked 18 457726 = true := join 18 457726 (by decide +kernel) v915452 v915453
theorem v915454 : checked 19 915454 = true := by decide +kernel
theorem v1830910 : checked 20 1830910 = true := by decide +kernel
theorem v3661822 : checked 21 3661822 = true := by decide +kernel
theorem v7323646 : checked 22 7323646 = true := by decide +kernel
theorem v14647294 : checked 23 14647294 = true := by decide +kernel
theorem v29294590 : checked 24 29294590 = true := by decide +kernel
theorem v58589182 : checked 25 58589182 = true := by decide +kernel
theorem v117178366 : checked 26 117178366 = true := by decide +kernel
theorem v234356734 : checked 27 234356734 = true := by decide +kernel
theorem v468713470 : checked 28 468713470 = true := by decide +kernel
theorem v937426942 : checked 29 937426942 = true := by decide +kernel
theorem v1874853886 : checked 30 1874853886 = true := by decide +kernel
theorem v3749707774 : checked 31 3749707774 = true := by decide +kernel
theorem v7499415550 : checked 32 7499415550 = true := by decide +kernel
theorem v14998831102 : checked 33 14998831102 = true := by decide +kernel
theorem v29997662206 : checked 34 29997662206 = true := by decide +kernel
theorem v59995324414 : checked 35 59995324414 = true := by decide +kernel
theorem v119990648830 : checked 36 119990648830 = true := by decide +kernel
theorem v239981297662 : checked 37 239981297662 = true := by decide +kernel
theorem v479962595326 : checked 38 479962595326 = true := by decide +kernel
theorem v959925190654 : checked 39 959925190654 = true := by decide +kernel
theorem v1919850381310 : checked 40 1919850381310 = true := by decide +kernel
theorem v3839700762622 : checked 41 3839700762622 = true := by decide +kernel
theorem v7679401525246 : checked 42 7679401525246 = true := by decide +kernel
theorem v15358803050494 : checked 43 15358803050494 = true := by decide +kernel
theorem v30717606100990 : checked 44 30717606100990 = true := by decide +kernel
theorem v30717606100991 : checked 44 30717606100991 = true := by decide +kernel
theorem v15358803050495 : checked 43 15358803050495 = true := join 43 15358803050495 (by decide +kernel) v30717606100990 v30717606100991
theorem v7679401525247 : checked 42 7679401525247 = true := join 42 7679401525247 (by decide +kernel) v15358803050494 v15358803050495
theorem v3839700762623 : checked 41 3839700762623 = true := join 41 3839700762623 (by decide +kernel) v7679401525246 v7679401525247
theorem v1919850381311 : checked 40 1919850381311 = true := join 40 1919850381311 (by decide +kernel) v3839700762622 v3839700762623
theorem v959925190655 : checked 39 959925190655 = true := join 39 959925190655 (by decide +kernel) v1919850381310 v1919850381311
theorem v479962595327 : checked 38 479962595327 = true := join 38 479962595327 (by decide +kernel) v959925190654 v959925190655
theorem v239981297663 : checked 37 239981297663 = true := join 37 239981297663 (by decide +kernel) v479962595326 v479962595327
theorem v119990648831 : checked 36 119990648831 = true := join 36 119990648831 (by decide +kernel) v239981297662 v239981297663
theorem v59995324415 : checked 35 59995324415 = true := join 35 59995324415 (by decide +kernel) v119990648830 v119990648831
theorem v29997662207 : checked 34 29997662207 = true := join 34 29997662207 (by decide +kernel) v59995324414 v59995324415
theorem v14998831103 : checked 33 14998831103 = true := join 33 14998831103 (by decide +kernel) v29997662206 v29997662207
theorem v7499415551 : checked 32 7499415551 = true := join 32 7499415551 (by decide +kernel) v14998831102 v14998831103
theorem v3749707775 : checked 31 3749707775 = true := join 31 3749707775 (by decide +kernel) v7499415550 v7499415551
theorem v1874853887 : checked 30 1874853887 = true := join 30 1874853887 (by decide +kernel) v3749707774 v3749707775
theorem v937426943 : checked 29 937426943 = true := join 29 937426943 (by decide +kernel) v1874853886 v1874853887
theorem v468713471 : checked 28 468713471 = true := join 28 468713471 (by decide +kernel) v937426942 v937426943
theorem v234356735 : checked 27 234356735 = true := join 27 234356735 (by decide +kernel) v468713470 v468713471
theorem v117178367 : checked 26 117178367 = true := join 26 117178367 (by decide +kernel) v234356734 v234356735
theorem v58589183 : checked 25 58589183 = true := join 25 58589183 (by decide +kernel) v117178366 v117178367
theorem v29294591 : checked 24 29294591 = true := join 24 29294591 (by decide +kernel) v58589182 v58589183
theorem v14647295 : checked 23 14647295 = true := join 23 14647295 (by decide +kernel) v29294590 v29294591
theorem v7323647 : checked 22 7323647 = true := join 22 7323647 (by decide +kernel) v14647294 v14647295
theorem v3661823 : checked 21 3661823 = true := join 21 3661823 (by decide +kernel) v7323646 v7323647
theorem v1830911 : checked 20 1830911 = true := join 20 1830911 (by decide +kernel) v3661822 v3661823
theorem v915455 : checked 19 915455 = true := join 19 915455 (by decide +kernel) v1830910 v1830911
theorem v457727 : checked 18 457727 = true := join 18 457727 (by decide +kernel) v915454 v915455
theorem v228863 : checked 17 228863 = true := join 17 228863 (by decide +kernel) v457726 v457727
theorem v114431 : checked 16 114431 = true := join 16 114431 (by decide +kernel) v228862 v228863
theorem v57215 : checked 15 57215 = true := join 15 57215 (by decide +kernel) v114430 v114431
theorem v28607 : checked 14 28607 = true := join 14 28607 (by decide +kernel) v57214 v57215
theorem v14303 : checked 13 14303 = true := join 13 14303 (by decide +kernel) v28606 v28607
theorem v7151 : checked 12 7151 = true := join 12 7151 (by decide +kernel) v14302 v14303
theorem v3575 : checked 11 3575 = true := join 11 3575 (by decide +kernel) v7150 v7151
theorem v1787 : checked 10 1787 = true := join 10 1787 (by decide +kernel) v3574 v3575
theorem v893 : checked 9 893 = true := join 9 893 (by decide +kernel) v1786 v1787
theorem v446 : checked 8 446 = true := join 8 446 (by decide +kernel) v892 v893

end Erdos789
