import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2147352572 : checked 30 2147352572 = true := by decide +kernel
theorem v4294705146 : checked 31 4294705146 = true := by decide +kernel
theorem v8589410294 : checked 32 8589410294 = true := by decide +kernel
theorem v17178820590 : checked 33 17178820590 = true := by decide +kernel
theorem v34357641182 : checked 34 34357641182 = true := by decide +kernel
theorem v68715282366 : checked 35 68715282366 = true := by decide +kernel
theorem v137430564734 : checked 36 137430564734 = true := by decide +kernel
theorem v274861129470 : checked 37 274861129470 = true := by decide +kernel
theorem v549722258942 : checked 38 549722258942 = true := by decide +kernel
theorem v1099444517886 : checked 39 1099444517886 = true := by decide +kernel
theorem v2198889035774 : checked 40 2198889035774 = true := by decide +kernel
theorem v4397778071550 : checked 41 4397778071550 = true := by decide +kernel
theorem v8795556143102 : checked 42 8795556143102 = true := by decide +kernel
theorem v17591112286206 : checked 43 17591112286206 = true := by decide +kernel
theorem v17591112286207 : checked 43 17591112286207 = true := by decide +kernel
theorem v8795556143103 : checked 42 8795556143103 = true := join 42 8795556143103 (by decide +kernel) v17591112286206 v17591112286207
theorem v4397778071551 : checked 41 4397778071551 = true := join 41 4397778071551 (by decide +kernel) v8795556143102 v8795556143103
theorem v2198889035775 : checked 40 2198889035775 = true := join 40 2198889035775 (by decide +kernel) v4397778071550 v4397778071551
theorem v1099444517887 : checked 39 1099444517887 = true := join 39 1099444517887 (by decide +kernel) v2198889035774 v2198889035775
theorem v549722258943 : checked 38 549722258943 = true := join 38 549722258943 (by decide +kernel) v1099444517886 v1099444517887
theorem v274861129471 : checked 37 274861129471 = true := join 37 274861129471 (by decide +kernel) v549722258942 v549722258943
theorem v137430564735 : checked 36 137430564735 = true := join 36 137430564735 (by decide +kernel) v274861129470 v274861129471
theorem v68715282367 : checked 35 68715282367 = true := join 35 68715282367 (by decide +kernel) v137430564734 v137430564735
theorem v34357641183 : checked 34 34357641183 = true := join 34 34357641183 (by decide +kernel) v68715282366 v68715282367
theorem v17178820591 : checked 33 17178820591 = true := join 33 17178820591 (by decide +kernel) v34357641182 v34357641183
theorem v8589410295 : checked 32 8589410295 = true := join 32 8589410295 (by decide +kernel) v17178820590 v17178820591
theorem v4294705147 : checked 31 4294705147 = true := join 31 4294705147 (by decide +kernel) v8589410294 v8589410295
theorem v2147352573 : checked 30 2147352573 = true := join 30 2147352573 (by decide +kernel) v4294705146 v4294705147
theorem v1073676286 : checked 29 1073676286 = true := join 29 1073676286 (by decide +kernel) v2147352572 v2147352573
theorem v4294705148 : checked 31 4294705148 = true := by decide +kernel
theorem v8589410298 : checked 32 8589410298 = true := by decide +kernel
theorem v17178820598 : checked 33 17178820598 = true := by decide +kernel
theorem v34357641198 : checked 34 34357641198 = true := by decide +kernel
theorem v68715282398 : checked 35 68715282398 = true := by decide +kernel
theorem v137430564798 : checked 36 137430564798 = true := by decide +kernel
theorem v274861129598 : checked 37 274861129598 = true := by decide +kernel
theorem v549722259198 : checked 38 549722259198 = true := by decide +kernel
theorem v1099444518398 : checked 39 1099444518398 = true := by decide +kernel
theorem v2198889036798 : checked 40 2198889036798 = true := by decide +kernel
theorem v4397778073598 : checked 41 4397778073598 = true := by decide +kernel
theorem v4397778073599 : checked 41 4397778073599 = true := by decide +kernel
theorem v2198889036799 : checked 40 2198889036799 = true := join 40 2198889036799 (by decide +kernel) v4397778073598 v4397778073599
theorem v1099444518399 : checked 39 1099444518399 = true := join 39 1099444518399 (by decide +kernel) v2198889036798 v2198889036799
theorem v549722259199 : checked 38 549722259199 = true := join 38 549722259199 (by decide +kernel) v1099444518398 v1099444518399
theorem v274861129599 : checked 37 274861129599 = true := join 37 274861129599 (by decide +kernel) v549722259198 v549722259199
theorem v137430564799 : checked 36 137430564799 = true := join 36 137430564799 (by decide +kernel) v274861129598 v274861129599
theorem v68715282399 : checked 35 68715282399 = true := join 35 68715282399 (by decide +kernel) v137430564798 v137430564799
theorem v34357641199 : checked 34 34357641199 = true := join 34 34357641199 (by decide +kernel) v68715282398 v68715282399
theorem v17178820599 : checked 33 17178820599 = true := join 33 17178820599 (by decide +kernel) v34357641198 v34357641199
theorem v8589410299 : checked 32 8589410299 = true := join 32 8589410299 (by decide +kernel) v17178820598 v17178820599
theorem v4294705149 : checked 31 4294705149 = true := join 31 4294705149 (by decide +kernel) v8589410298 v8589410299
theorem v2147352574 : checked 30 2147352574 = true := join 30 2147352574 (by decide +kernel) v4294705148 v4294705149
theorem v8589410300 : checked 32 8589410300 = true := by decide +kernel
theorem v17178820602 : checked 33 17178820602 = true := by decide +kernel
theorem v34357641206 : checked 34 34357641206 = true := by decide +kernel
theorem v68715282414 : checked 35 68715282414 = true := by decide +kernel
theorem v137430564830 : checked 36 137430564830 = true := by decide +kernel
theorem v274861129662 : checked 37 274861129662 = true := by decide +kernel
theorem v549722259326 : checked 38 549722259326 = true := by decide +kernel
theorem v1099444518654 : checked 39 1099444518654 = true := by decide +kernel
theorem v2198889037310 : checked 40 2198889037310 = true := by decide +kernel
theorem v4397778074622 : checked 41 4397778074622 = true := by decide +kernel
theorem v8795556149246 : checked 42 8795556149246 = true := by decide +kernel
theorem v17591112298494 : checked 43 17591112298494 = true := by decide +kernel
theorem v35182224596990 : checked 44 35182224596990 = true := by decide +kernel
theorem v35182224596991 : checked 44 35182224596991 = true := by decide +kernel
theorem v17591112298495 : checked 43 17591112298495 = true := join 43 17591112298495 (by decide +kernel) v35182224596990 v35182224596991
theorem v8795556149247 : checked 42 8795556149247 = true := join 42 8795556149247 (by decide +kernel) v17591112298494 v17591112298495
theorem v4397778074623 : checked 41 4397778074623 = true := join 41 4397778074623 (by decide +kernel) v8795556149246 v8795556149247
theorem v2198889037311 : checked 40 2198889037311 = true := join 40 2198889037311 (by decide +kernel) v4397778074622 v4397778074623
theorem v1099444518655 : checked 39 1099444518655 = true := join 39 1099444518655 (by decide +kernel) v2198889037310 v2198889037311
theorem v549722259327 : checked 38 549722259327 = true := join 38 549722259327 (by decide +kernel) v1099444518654 v1099444518655
theorem v274861129663 : checked 37 274861129663 = true := join 37 274861129663 (by decide +kernel) v549722259326 v549722259327
theorem v137430564831 : checked 36 137430564831 = true := join 36 137430564831 (by decide +kernel) v274861129662 v274861129663
theorem v68715282415 : checked 35 68715282415 = true := join 35 68715282415 (by decide +kernel) v137430564830 v137430564831
theorem v34357641207 : checked 34 34357641207 = true := join 34 34357641207 (by decide +kernel) v68715282414 v68715282415
theorem v17178820603 : checked 33 17178820603 = true := join 33 17178820603 (by decide +kernel) v34357641206 v34357641207
theorem v8589410301 : checked 32 8589410301 = true := join 32 8589410301 (by decide +kernel) v17178820602 v17178820603
theorem v4294705150 : checked 31 4294705150 = true := join 31 4294705150 (by decide +kernel) v8589410300 v8589410301
theorem v17178820604 : checked 33 17178820604 = true := by decide +kernel
theorem v34357641210 : checked 34 34357641210 = true := by decide +kernel
theorem v68715282422 : checked 35 68715282422 = true := by decide +kernel
theorem v137430564846 : checked 36 137430564846 = true := by decide +kernel
theorem v274861129694 : checked 37 274861129694 = true := by decide +kernel
theorem v549722259390 : checked 38 549722259390 = true := by decide +kernel
theorem v1099444518782 : checked 39 1099444518782 = true := by decide +kernel
theorem v2198889037566 : checked 40 2198889037566 = true := by decide +kernel
theorem v2198889037567 : checked 40 2198889037567 = true := by decide +kernel
theorem v1099444518783 : checked 39 1099444518783 = true := join 39 1099444518783 (by decide +kernel) v2198889037566 v2198889037567
theorem v549722259391 : checked 38 549722259391 = true := join 38 549722259391 (by decide +kernel) v1099444518782 v1099444518783
theorem v274861129695 : checked 37 274861129695 = true := join 37 274861129695 (by decide +kernel) v549722259390 v549722259391
theorem v137430564847 : checked 36 137430564847 = true := join 36 137430564847 (by decide +kernel) v274861129694 v274861129695
theorem v68715282423 : checked 35 68715282423 = true := join 35 68715282423 (by decide +kernel) v137430564846 v137430564847
theorem v34357641211 : checked 34 34357641211 = true := join 34 34357641211 (by decide +kernel) v68715282422 v68715282423
theorem v17178820605 : checked 33 17178820605 = true := join 33 17178820605 (by decide +kernel) v34357641210 v34357641211
theorem v8589410302 : checked 32 8589410302 = true := join 32 8589410302 (by decide +kernel) v17178820604 v17178820605
theorem v34357641212 : checked 34 34357641212 = true := by decide +kernel
theorem v68715282426 : checked 35 68715282426 = true := by decide +kernel
theorem v137430564854 : checked 36 137430564854 = true := by decide +kernel
theorem v274861129710 : checked 37 274861129710 = true := by decide +kernel
theorem v549722259422 : checked 38 549722259422 = true := by decide +kernel
theorem v1099444518846 : checked 39 1099444518846 = true := by decide +kernel
theorem v2198889037694 : checked 40 2198889037694 = true := by decide +kernel
theorem v4397778075390 : checked 41 4397778075390 = true := by decide +kernel
theorem v8795556150782 : checked 42 8795556150782 = true := by decide +kernel
theorem v8795556150783 : checked 42 8795556150783 = true := by decide +kernel
theorem v4397778075391 : checked 41 4397778075391 = true := join 41 4397778075391 (by decide +kernel) v8795556150782 v8795556150783
theorem v2198889037695 : checked 40 2198889037695 = true := join 40 2198889037695 (by decide +kernel) v4397778075390 v4397778075391
theorem v1099444518847 : checked 39 1099444518847 = true := join 39 1099444518847 (by decide +kernel) v2198889037694 v2198889037695
theorem v549722259423 : checked 38 549722259423 = true := join 38 549722259423 (by decide +kernel) v1099444518846 v1099444518847
theorem v274861129711 : checked 37 274861129711 = true := join 37 274861129711 (by decide +kernel) v549722259422 v549722259423
theorem v137430564855 : checked 36 137430564855 = true := join 36 137430564855 (by decide +kernel) v274861129710 v274861129711
theorem v68715282427 : checked 35 68715282427 = true := join 35 68715282427 (by decide +kernel) v137430564854 v137430564855
theorem v34357641213 : checked 34 34357641213 = true := join 34 34357641213 (by decide +kernel) v68715282426 v68715282427
theorem v17178820606 : checked 33 17178820606 = true := join 33 17178820606 (by decide +kernel) v34357641212 v34357641213
theorem v68715282428 : checked 35 68715282428 = true := by decide +kernel
theorem v137430564858 : checked 36 137430564858 = true := by decide +kernel
theorem v274861129718 : checked 37 274861129718 = true := by decide +kernel
theorem v549722259438 : checked 38 549722259438 = true := by decide +kernel
theorem v1099444518878 : checked 39 1099444518878 = true := by decide +kernel
theorem v2198889037758 : checked 40 2198889037758 = true := by decide +kernel
theorem v4397778075518 : checked 41 4397778075518 = true := by decide +kernel
theorem v4397778075519 : checked 41 4397778075519 = true := by decide +kernel
theorem v2198889037759 : checked 40 2198889037759 = true := join 40 2198889037759 (by decide +kernel) v4397778075518 v4397778075519
theorem v1099444518879 : checked 39 1099444518879 = true := join 39 1099444518879 (by decide +kernel) v2198889037758 v2198889037759
theorem v549722259439 : checked 38 549722259439 = true := join 38 549722259439 (by decide +kernel) v1099444518878 v1099444518879
theorem v274861129719 : checked 37 274861129719 = true := join 37 274861129719 (by decide +kernel) v549722259438 v549722259439
theorem v137430564859 : checked 36 137430564859 = true := join 36 137430564859 (by decide +kernel) v274861129718 v274861129719
theorem v68715282429 : checked 35 68715282429 = true := join 35 68715282429 (by decide +kernel) v137430564858 v137430564859
theorem v34357641214 : checked 34 34357641214 = true := join 34 34357641214 (by decide +kernel) v68715282428 v68715282429
theorem v137430564860 : checked 36 137430564860 = true := by decide +kernel
theorem v274861129722 : checked 37 274861129722 = true := by decide +kernel
theorem v549722259446 : checked 38 549722259446 = true := by decide +kernel
theorem v1099444518894 : checked 39 1099444518894 = true := by decide +kernel
theorem v2198889037790 : checked 40 2198889037790 = true := by decide +kernel
theorem v4397778075582 : checked 41 4397778075582 = true := by decide +kernel
theorem v8795556151166 : checked 42 8795556151166 = true := by decide +kernel
theorem v17591112302334 : checked 43 17591112302334 = true := by decide +kernel
theorem v35182224604670 : checked 44 35182224604670 = true := by decide +kernel
theorem v35182224604671 : checked 44 35182224604671 = true := by decide +kernel
theorem v17591112302335 : checked 43 17591112302335 = true := join 43 17591112302335 (by decide +kernel) v35182224604670 v35182224604671
theorem v8795556151167 : checked 42 8795556151167 = true := join 42 8795556151167 (by decide +kernel) v17591112302334 v17591112302335
theorem v4397778075583 : checked 41 4397778075583 = true := join 41 4397778075583 (by decide +kernel) v8795556151166 v8795556151167
theorem v2198889037791 : checked 40 2198889037791 = true := join 40 2198889037791 (by decide +kernel) v4397778075582 v4397778075583
theorem v1099444518895 : checked 39 1099444518895 = true := join 39 1099444518895 (by decide +kernel) v2198889037790 v2198889037791
theorem v549722259447 : checked 38 549722259447 = true := join 38 549722259447 (by decide +kernel) v1099444518894 v1099444518895
theorem v274861129723 : checked 37 274861129723 = true := join 37 274861129723 (by decide +kernel) v549722259446 v549722259447
theorem v137430564861 : checked 36 137430564861 = true := join 36 137430564861 (by decide +kernel) v274861129722 v274861129723
theorem v68715282430 : checked 35 68715282430 = true := join 35 68715282430 (by decide +kernel) v137430564860 v137430564861
theorem v274861129724 : checked 37 274861129724 = true := by decide +kernel
theorem v549722259450 : checked 38 549722259450 = true := by decide +kernel
theorem v1099444518902 : checked 39 1099444518902 = true := by decide +kernel
theorem v2198889037806 : checked 40 2198889037806 = true := by decide +kernel
theorem v2198889037807 : checked 40 2198889037807 = true := by decide +kernel
theorem v1099444518903 : checked 39 1099444518903 = true := join 39 1099444518903 (by decide +kernel) v2198889037806 v2198889037807
theorem v549722259451 : checked 38 549722259451 = true := join 38 549722259451 (by decide +kernel) v1099444518902 v1099444518903
theorem v274861129725 : checked 37 274861129725 = true := join 37 274861129725 (by decide +kernel) v549722259450 v549722259451
theorem v137430564862 : checked 36 137430564862 = true := join 36 137430564862 (by decide +kernel) v274861129724 v274861129725
theorem v549722259452 : checked 38 549722259452 = true := by decide +kernel
theorem v1099444518906 : checked 39 1099444518906 = true := by decide +kernel
theorem v2198889037814 : checked 40 2198889037814 = true := by decide +kernel
theorem v4397778075630 : checked 41 4397778075630 = true := by decide +kernel
theorem v4397778075631 : checked 41 4397778075631 = true := by decide +kernel
theorem v2198889037815 : checked 40 2198889037815 = true := join 40 2198889037815 (by decide +kernel) v4397778075630 v4397778075631
theorem v1099444518907 : checked 39 1099444518907 = true := join 39 1099444518907 (by decide +kernel) v2198889037814 v2198889037815
theorem v549722259453 : checked 38 549722259453 = true := join 38 549722259453 (by decide +kernel) v1099444518906 v1099444518907
theorem v274861129726 : checked 37 274861129726 = true := join 37 274861129726 (by decide +kernel) v549722259452 v549722259453
theorem v1099444518908 : checked 39 1099444518908 = true := by decide +kernel
theorem v2198889037818 : checked 40 2198889037818 = true := by decide +kernel
theorem v4397778075638 : checked 41 4397778075638 = true := by decide +kernel
theorem v8795556151278 : checked 42 8795556151278 = true := by decide +kernel
theorem v8795556151279 : checked 42 8795556151279 = true := by decide +kernel
theorem v4397778075639 : checked 41 4397778075639 = true := join 41 4397778075639 (by decide +kernel) v8795556151278 v8795556151279
theorem v2198889037819 : checked 40 2198889037819 = true := join 40 2198889037819 (by decide +kernel) v4397778075638 v4397778075639
theorem v1099444518909 : checked 39 1099444518909 = true := join 39 1099444518909 (by decide +kernel) v2198889037818 v2198889037819
theorem v549722259454 : checked 38 549722259454 = true := join 38 549722259454 (by decide +kernel) v1099444518908 v1099444518909
theorem v2198889037820 : checked 40 2198889037820 = true := by decide +kernel
theorem v4397778075642 : checked 41 4397778075642 = true := by decide +kernel
theorem v8795556151286 : checked 42 8795556151286 = true := by decide +kernel
theorem v17591112302574 : checked 43 17591112302574 = true := by decide +kernel
theorem v17591112302575 : checked 43 17591112302575 = true := by decide +kernel
theorem v8795556151287 : checked 42 8795556151287 = true := join 42 8795556151287 (by decide +kernel) v17591112302574 v17591112302575
theorem v4397778075643 : checked 41 4397778075643 = true := join 41 4397778075643 (by decide +kernel) v8795556151286 v8795556151287
theorem v2198889037821 : checked 40 2198889037821 = true := join 40 2198889037821 (by decide +kernel) v4397778075642 v4397778075643
theorem v1099444518910 : checked 39 1099444518910 = true := join 39 1099444518910 (by decide +kernel) v2198889037820 v2198889037821
theorem v4397778075644 : checked 41 4397778075644 = true := by decide +kernel
theorem v8795556151290 : checked 42 8795556151290 = true := by decide +kernel
theorem v8795556151291 : checked 42 8795556151291 = true := by decide +kernel
theorem v4397778075645 : checked 41 4397778075645 = true := join 41 4397778075645 (by decide +kernel) v8795556151290 v8795556151291
theorem v2198889037822 : checked 40 2198889037822 = true := join 40 2198889037822 (by decide +kernel) v4397778075644 v4397778075645
theorem v4397778075646 : checked 41 4397778075646 = true := by decide +kernel
theorem v17591112302588 : checked 43 17591112302588 = true := by decide +kernel
theorem v35182224605178 : checked 44 35182224605178 = true := by decide +kernel
theorem v70364449210358 : checked 45 70364449210358 = true := by decide +kernel
theorem v140728898420718 : checked 46 140728898420718 = true := by decide +kernel
theorem v140728898420719 : checked 46 140728898420719 = true := by decide +kernel
theorem v70364449210359 : checked 45 70364449210359 = true := join 45 70364449210359 (by decide +kernel) v140728898420718 v140728898420719
theorem v35182224605179 : checked 44 35182224605179 = true := join 44 35182224605179 (by decide +kernel) v70364449210358 v70364449210359
theorem v17591112302589 : checked 43 17591112302589 = true := join 43 17591112302589 (by decide +kernel) v35182224605178 v35182224605179
theorem v8795556151294 : checked 42 8795556151294 = true := join 42 8795556151294 (by decide +kernel) v17591112302588 v17591112302589
theorem v17591112302590 : checked 43 17591112302590 = true := by decide +kernel
theorem v35182224605182 : checked 44 35182224605182 = true := by decide +kernel
theorem v70364449210366 : checked 45 70364449210366 = true := by decide +kernel
theorem v140728898420734 : checked 46 140728898420734 = true := by decide +kernel
theorem v281457796841470 : checked 47 281457796841470 = true := by decide +kernel
theorem v562915593682942 : checked 48 562915593682942 = true := by decide +kernel
theorem v1125831187365886 : checked 49 1125831187365886 = true := by decide +kernel
theorem v2251662374731774 : checked 50 2251662374731774 = true := by decide +kernel
theorem v4503324749463550 : checked 51 4503324749463550 = true := by decide +kernel
theorem v9006649498927102 : checked 52 9006649498927102 = true := by decide +kernel
theorem v18013298997854206 : checked 53 18013298997854206 = true := by decide +kernel
theorem v36026597995708414 : checked 54 36026597995708414 = true := by decide +kernel
theorem v36026597995708415 : checked 54 36026597995708415 = true := by decide +kernel
theorem v18013298997854207 : checked 53 18013298997854207 = true := join 53 18013298997854207 (by decide +kernel) v36026597995708414 v36026597995708415
theorem v9006649498927103 : checked 52 9006649498927103 = true := join 52 9006649498927103 (by decide +kernel) v18013298997854206 v18013298997854207
theorem v4503324749463551 : checked 51 4503324749463551 = true := join 51 4503324749463551 (by decide +kernel) v9006649498927102 v9006649498927103
theorem v2251662374731775 : checked 50 2251662374731775 = true := join 50 2251662374731775 (by decide +kernel) v4503324749463550 v4503324749463551
theorem v1125831187365887 : checked 49 1125831187365887 = true := join 49 1125831187365887 (by decide +kernel) v2251662374731774 v2251662374731775
theorem v562915593682943 : checked 48 562915593682943 = true := join 48 562915593682943 (by decide +kernel) v1125831187365886 v1125831187365887
theorem v281457796841471 : checked 47 281457796841471 = true := join 47 281457796841471 (by decide +kernel) v562915593682942 v562915593682943
theorem v140728898420735 : checked 46 140728898420735 = true := join 46 140728898420735 (by decide +kernel) v281457796841470 v281457796841471
theorem v70364449210367 : checked 45 70364449210367 = true := join 45 70364449210367 (by decide +kernel) v140728898420734 v140728898420735
theorem v35182224605183 : checked 44 35182224605183 = true := join 44 35182224605183 (by decide +kernel) v70364449210366 v70364449210367
theorem v17591112302591 : checked 43 17591112302591 = true := join 43 17591112302591 (by decide +kernel) v35182224605182 v35182224605183
theorem v8795556151295 : checked 42 8795556151295 = true := join 42 8795556151295 (by decide +kernel) v17591112302590 v17591112302591
theorem v4397778075647 : checked 41 4397778075647 = true := join 41 4397778075647 (by decide +kernel) v8795556151294 v8795556151295
theorem v2198889037823 : checked 40 2198889037823 = true := join 40 2198889037823 (by decide +kernel) v4397778075646 v4397778075647
theorem v1099444518911 : checked 39 1099444518911 = true := join 39 1099444518911 (by decide +kernel) v2198889037822 v2198889037823
theorem v549722259455 : checked 38 549722259455 = true := join 38 549722259455 (by decide +kernel) v1099444518910 v1099444518911
theorem v274861129727 : checked 37 274861129727 = true := join 37 274861129727 (by decide +kernel) v549722259454 v549722259455
theorem v137430564863 : checked 36 137430564863 = true := join 36 137430564863 (by decide +kernel) v274861129726 v274861129727
theorem v68715282431 : checked 35 68715282431 = true := join 35 68715282431 (by decide +kernel) v137430564862 v137430564863
theorem v34357641215 : checked 34 34357641215 = true := join 34 34357641215 (by decide +kernel) v68715282430 v68715282431
theorem v17178820607 : checked 33 17178820607 = true := join 33 17178820607 (by decide +kernel) v34357641214 v34357641215
theorem v8589410303 : checked 32 8589410303 = true := join 32 8589410303 (by decide +kernel) v17178820606 v17178820607
theorem v4294705151 : checked 31 4294705151 = true := join 31 4294705151 (by decide +kernel) v8589410302 v8589410303
theorem v2147352575 : checked 30 2147352575 = true := join 30 2147352575 (by decide +kernel) v4294705150 v4294705151
theorem v1073676287 : checked 29 1073676287 = true := join 29 1073676287 (by decide +kernel) v2147352574 v2147352575
theorem v536838143 : checked 28 536838143 = true := join 28 536838143 (by decide +kernel) v1073676286 v1073676287
theorem v131064 : checked 16 131064 = true := by decide +kernel
theorem v262130 : checked 17 262130 = true := by decide +kernel
theorem v524262 : checked 18 524262 = true := by decide +kernel
theorem v1048526 : checked 19 1048526 = true := by decide +kernel
theorem v2097054 : checked 20 2097054 = true := by decide +kernel
theorem v4194110 : checked 21 4194110 = true := by decide +kernel
theorem v8388222 : checked 22 8388222 = true := by decide +kernel
theorem v16776446 : checked 23 16776446 = true := by decide +kernel
theorem v33552894 : checked 24 33552894 = true := by decide +kernel
theorem v67105790 : checked 25 67105790 = true := by decide +kernel
theorem v134211582 : checked 26 134211582 = true := by decide +kernel
theorem v268423166 : checked 27 268423166 = true := by decide +kernel
theorem v536846334 : checked 28 536846334 = true := by decide +kernel
theorem v1073692670 : checked 29 1073692670 = true := by decide +kernel
theorem v2147385342 : checked 30 2147385342 = true := by decide +kernel
theorem v4294770686 : checked 31 4294770686 = true := by decide +kernel
theorem v8589541374 : checked 32 8589541374 = true := by decide +kernel
theorem v17179082750 : checked 33 17179082750 = true := by decide +kernel
theorem v34358165502 : checked 34 34358165502 = true := by decide +kernel
theorem v68716331006 : checked 35 68716331006 = true := by decide +kernel
theorem v137432662014 : checked 36 137432662014 = true := by decide +kernel
theorem v274865324030 : checked 37 274865324030 = true := by decide +kernel
theorem v549730648062 : checked 38 549730648062 = true := by decide +kernel
theorem v1099461296126 : checked 39 1099461296126 = true := by decide +kernel
theorem v2198922592254 : checked 40 2198922592254 = true := by decide +kernel
theorem v2198922592255 : checked 40 2198922592255 = true := by decide +kernel
theorem v1099461296127 : checked 39 1099461296127 = true := join 39 1099461296127 (by decide +kernel) v2198922592254 v2198922592255
theorem v549730648063 : checked 38 549730648063 = true := join 38 549730648063 (by decide +kernel) v1099461296126 v1099461296127
theorem v274865324031 : checked 37 274865324031 = true := join 37 274865324031 (by decide +kernel) v549730648062 v549730648063
theorem v137432662015 : checked 36 137432662015 = true := join 36 137432662015 (by decide +kernel) v274865324030 v274865324031
theorem v68716331007 : checked 35 68716331007 = true := join 35 68716331007 (by decide +kernel) v137432662014 v137432662015
theorem v34358165503 : checked 34 34358165503 = true := join 34 34358165503 (by decide +kernel) v68716331006 v68716331007
theorem v17179082751 : checked 33 17179082751 = true := join 33 17179082751 (by decide +kernel) v34358165502 v34358165503
theorem v8589541375 : checked 32 8589541375 = true := join 32 8589541375 (by decide +kernel) v17179082750 v17179082751
theorem v4294770687 : checked 31 4294770687 = true := join 31 4294770687 (by decide +kernel) v8589541374 v8589541375
theorem v2147385343 : checked 30 2147385343 = true := join 30 2147385343 (by decide +kernel) v4294770686 v4294770687
theorem v1073692671 : checked 29 1073692671 = true := join 29 1073692671 (by decide +kernel) v2147385342 v2147385343
theorem v536846335 : checked 28 536846335 = true := join 28 536846335 (by decide +kernel) v1073692670 v1073692671
theorem v268423167 : checked 27 268423167 = true := join 27 268423167 (by decide +kernel) v536846334 v536846335
theorem v134211583 : checked 26 134211583 = true := join 26 134211583 (by decide +kernel) v268423166 v268423167
theorem v67105791 : checked 25 67105791 = true := join 25 67105791 (by decide +kernel) v134211582 v134211583
theorem v33552895 : checked 24 33552895 = true := join 24 33552895 (by decide +kernel) v67105790 v67105791
theorem v16776447 : checked 23 16776447 = true := join 23 16776447 (by decide +kernel) v33552894 v33552895
theorem v8388223 : checked 22 8388223 = true := join 22 8388223 (by decide +kernel) v16776446 v16776447
theorem v4194111 : checked 21 4194111 = true := join 21 4194111 (by decide +kernel) v8388222 v8388223
theorem v2097055 : checked 20 2097055 = true := join 20 2097055 (by decide +kernel) v4194110 v4194111
theorem v1048527 : checked 19 1048527 = true := join 19 1048527 (by decide +kernel) v2097054 v2097055
theorem v524263 : checked 18 524263 = true := join 18 524263 (by decide +kernel) v1048526 v1048527
theorem v262131 : checked 17 262131 = true := join 17 262131 (by decide +kernel) v524262 v524263
theorem v131065 : checked 16 131065 = true := join 16 131065 (by decide +kernel) v262130 v262131
theorem v65532 : checked 15 65532 = true := join 15 65532 (by decide +kernel) v131064 v131065

end Erdos789
