import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v8172 : checked 12 8172 = true := by decide +kernel
theorem v32692 : checked 14 32692 = true := by decide +kernel
theorem v65386 : checked 15 65386 = true := by decide +kernel
theorem v130774 : checked 16 130774 = true := by decide +kernel
theorem v261550 : checked 17 261550 = true := by decide +kernel
theorem v523102 : checked 18 523102 = true := by decide +kernel
theorem v523103 : checked 18 523103 = true := by decide +kernel
theorem v261551 : checked 17 261551 = true := join 17 261551 (by decide +kernel) v523102 v523103
theorem v130775 : checked 16 130775 = true := join 16 130775 (by decide +kernel) v261550 v261551
theorem v65387 : checked 15 65387 = true := join 15 65387 (by decide +kernel) v130774 v130775
theorem v32693 : checked 14 32693 = true := join 14 32693 (by decide +kernel) v65386 v65387
theorem v16346 : checked 13 16346 = true := join 13 16346 (by decide +kernel) v32692 v32693
theorem v32694 : checked 14 32694 = true := by decide +kernel
theorem v65390 : checked 15 65390 = true := by decide +kernel
theorem v130782 : checked 16 130782 = true := by decide +kernel
theorem v261566 : checked 17 261566 = true := by decide +kernel
theorem v523134 : checked 18 523134 = true := by decide +kernel
theorem v1046270 : checked 19 1046270 = true := by decide +kernel
theorem v2092542 : checked 20 2092542 = true := by decide +kernel
theorem v4185086 : checked 21 4185086 = true := by decide +kernel
theorem v8370174 : checked 22 8370174 = true := by decide +kernel
theorem v16740350 : checked 23 16740350 = true := by decide +kernel
theorem v33480702 : checked 24 33480702 = true := by decide +kernel
theorem v66961406 : checked 25 66961406 = true := by decide +kernel
theorem v133922814 : checked 26 133922814 = true := by decide +kernel
theorem v267845630 : checked 27 267845630 = true := by decide +kernel
theorem v535691262 : checked 28 535691262 = true := by decide +kernel
theorem v1071382526 : checked 29 1071382526 = true := by decide +kernel
theorem v2142765054 : checked 30 2142765054 = true := by decide +kernel
theorem v4285530110 : checked 31 4285530110 = true := by decide +kernel
theorem v8571060222 : checked 32 8571060222 = true := by decide +kernel
theorem v17142120446 : checked 33 17142120446 = true := by decide +kernel
theorem v34284240894 : checked 34 34284240894 = true := by decide +kernel
theorem v68568481790 : checked 35 68568481790 = true := by decide +kernel
theorem v137136963582 : checked 36 137136963582 = true := by decide +kernel
theorem v274273927166 : checked 37 274273927166 = true := by decide +kernel
theorem v548547854334 : checked 38 548547854334 = true := by decide +kernel
theorem v1097095708670 : checked 39 1097095708670 = true := by decide +kernel
theorem v2194191417342 : checked 40 2194191417342 = true := by decide +kernel
theorem v4388382834686 : checked 41 4388382834686 = true := by decide +kernel
theorem v8776765669374 : checked 42 8776765669374 = true := by decide +kernel
theorem v17553531338750 : checked 43 17553531338750 = true := by decide +kernel
theorem v17553531338751 : checked 43 17553531338751 = true := by decide +kernel
theorem v8776765669375 : checked 42 8776765669375 = true := join 42 8776765669375 (by decide +kernel) v17553531338750 v17553531338751
theorem v4388382834687 : checked 41 4388382834687 = true := join 41 4388382834687 (by decide +kernel) v8776765669374 v8776765669375
theorem v2194191417343 : checked 40 2194191417343 = true := join 40 2194191417343 (by decide +kernel) v4388382834686 v4388382834687
theorem v1097095708671 : checked 39 1097095708671 = true := join 39 1097095708671 (by decide +kernel) v2194191417342 v2194191417343
theorem v548547854335 : checked 38 548547854335 = true := join 38 548547854335 (by decide +kernel) v1097095708670 v1097095708671
theorem v274273927167 : checked 37 274273927167 = true := join 37 274273927167 (by decide +kernel) v548547854334 v548547854335
theorem v137136963583 : checked 36 137136963583 = true := join 36 137136963583 (by decide +kernel) v274273927166 v274273927167
theorem v68568481791 : checked 35 68568481791 = true := join 35 68568481791 (by decide +kernel) v137136963582 v137136963583
theorem v34284240895 : checked 34 34284240895 = true := join 34 34284240895 (by decide +kernel) v68568481790 v68568481791
theorem v17142120447 : checked 33 17142120447 = true := join 33 17142120447 (by decide +kernel) v34284240894 v34284240895
theorem v8571060223 : checked 32 8571060223 = true := join 32 8571060223 (by decide +kernel) v17142120446 v17142120447
theorem v4285530111 : checked 31 4285530111 = true := join 31 4285530111 (by decide +kernel) v8571060222 v8571060223
theorem v2142765055 : checked 30 2142765055 = true := join 30 2142765055 (by decide +kernel) v4285530110 v4285530111
theorem v1071382527 : checked 29 1071382527 = true := join 29 1071382527 (by decide +kernel) v2142765054 v2142765055
theorem v535691263 : checked 28 535691263 = true := join 28 535691263 (by decide +kernel) v1071382526 v1071382527
theorem v267845631 : checked 27 267845631 = true := join 27 267845631 (by decide +kernel) v535691262 v535691263
theorem v133922815 : checked 26 133922815 = true := join 26 133922815 (by decide +kernel) v267845630 v267845631
theorem v66961407 : checked 25 66961407 = true := join 25 66961407 (by decide +kernel) v133922814 v133922815
theorem v33480703 : checked 24 33480703 = true := join 24 33480703 (by decide +kernel) v66961406 v66961407
theorem v16740351 : checked 23 16740351 = true := join 23 16740351 (by decide +kernel) v33480702 v33480703
theorem v8370175 : checked 22 8370175 = true := join 22 8370175 (by decide +kernel) v16740350 v16740351
theorem v4185087 : checked 21 4185087 = true := join 21 4185087 (by decide +kernel) v8370174 v8370175
theorem v2092543 : checked 20 2092543 = true := join 20 2092543 (by decide +kernel) v4185086 v4185087
theorem v1046271 : checked 19 1046271 = true := join 19 1046271 (by decide +kernel) v2092542 v2092543
theorem v523135 : checked 18 523135 = true := join 18 523135 (by decide +kernel) v1046270 v1046271
theorem v261567 : checked 17 261567 = true := join 17 261567 (by decide +kernel) v523134 v523135
theorem v130783 : checked 16 130783 = true := join 16 130783 (by decide +kernel) v261566 v261567
theorem v65391 : checked 15 65391 = true := join 15 65391 (by decide +kernel) v130782 v130783
theorem v32695 : checked 14 32695 = true := join 14 32695 (by decide +kernel) v65390 v65391
theorem v16347 : checked 13 16347 = true := join 13 16347 (by decide +kernel) v32694 v32695
theorem v8173 : checked 12 8173 = true := join 12 8173 (by decide +kernel) v16346 v16347
theorem v4086 : checked 11 4086 = true := join 11 4086 (by decide +kernel) v8172 v8173
theorem v16348 : checked 13 16348 = true := by decide +kernel
theorem v32698 : checked 14 32698 = true := by decide +kernel
theorem v65398 : checked 15 65398 = true := by decide +kernel
theorem v130798 : checked 16 130798 = true := by decide +kernel
theorem v261598 : checked 17 261598 = true := by decide +kernel
theorem v523198 : checked 18 523198 = true := by decide +kernel
theorem v1046398 : checked 19 1046398 = true := by decide +kernel
theorem v2092798 : checked 20 2092798 = true := by decide +kernel
theorem v4185598 : checked 21 4185598 = true := by decide +kernel
theorem v8371198 : checked 22 8371198 = true := by decide +kernel
theorem v16742398 : checked 23 16742398 = true := by decide +kernel
theorem v33484798 : checked 24 33484798 = true := by decide +kernel
theorem v66969598 : checked 25 66969598 = true := by decide +kernel
theorem v133939198 : checked 26 133939198 = true := by decide +kernel
theorem v267878398 : checked 27 267878398 = true := by decide +kernel
theorem v535756798 : checked 28 535756798 = true := by decide +kernel
theorem v1071513598 : checked 29 1071513598 = true := by decide +kernel
theorem v2143027198 : checked 30 2143027198 = true := by decide +kernel
theorem v4286054398 : checked 31 4286054398 = true := by decide +kernel
theorem v8572108798 : checked 32 8572108798 = true := by decide +kernel
theorem v17144217598 : checked 33 17144217598 = true := by decide +kernel
theorem v34288435198 : checked 34 34288435198 = true := by decide +kernel
theorem v68576870398 : checked 35 68576870398 = true := by decide +kernel
theorem v137153740798 : checked 36 137153740798 = true := by decide +kernel
theorem v274307481598 : checked 37 274307481598 = true := by decide +kernel
theorem v548614963198 : checked 38 548614963198 = true := by decide +kernel
theorem v1097229926398 : checked 39 1097229926398 = true := by decide +kernel
theorem v2194459852798 : checked 40 2194459852798 = true := by decide +kernel
theorem v4388919705598 : checked 41 4388919705598 = true := by decide +kernel
theorem v4388919705599 : checked 41 4388919705599 = true := by decide +kernel
theorem v2194459852799 : checked 40 2194459852799 = true := join 40 2194459852799 (by decide +kernel) v4388919705598 v4388919705599
theorem v1097229926399 : checked 39 1097229926399 = true := join 39 1097229926399 (by decide +kernel) v2194459852798 v2194459852799
theorem v548614963199 : checked 38 548614963199 = true := join 38 548614963199 (by decide +kernel) v1097229926398 v1097229926399
theorem v274307481599 : checked 37 274307481599 = true := join 37 274307481599 (by decide +kernel) v548614963198 v548614963199
theorem v137153740799 : checked 36 137153740799 = true := join 36 137153740799 (by decide +kernel) v274307481598 v274307481599
theorem v68576870399 : checked 35 68576870399 = true := join 35 68576870399 (by decide +kernel) v137153740798 v137153740799
theorem v34288435199 : checked 34 34288435199 = true := join 34 34288435199 (by decide +kernel) v68576870398 v68576870399
theorem v17144217599 : checked 33 17144217599 = true := join 33 17144217599 (by decide +kernel) v34288435198 v34288435199
theorem v8572108799 : checked 32 8572108799 = true := join 32 8572108799 (by decide +kernel) v17144217598 v17144217599
theorem v4286054399 : checked 31 4286054399 = true := join 31 4286054399 (by decide +kernel) v8572108798 v8572108799
theorem v2143027199 : checked 30 2143027199 = true := join 30 2143027199 (by decide +kernel) v4286054398 v4286054399
theorem v1071513599 : checked 29 1071513599 = true := join 29 1071513599 (by decide +kernel) v2143027198 v2143027199
theorem v535756799 : checked 28 535756799 = true := join 28 535756799 (by decide +kernel) v1071513598 v1071513599
theorem v267878399 : checked 27 267878399 = true := join 27 267878399 (by decide +kernel) v535756798 v535756799
theorem v133939199 : checked 26 133939199 = true := join 26 133939199 (by decide +kernel) v267878398 v267878399
theorem v66969599 : checked 25 66969599 = true := join 25 66969599 (by decide +kernel) v133939198 v133939199
theorem v33484799 : checked 24 33484799 = true := join 24 33484799 (by decide +kernel) v66969598 v66969599
theorem v16742399 : checked 23 16742399 = true := join 23 16742399 (by decide +kernel) v33484798 v33484799
theorem v8371199 : checked 22 8371199 = true := join 22 8371199 (by decide +kernel) v16742398 v16742399
theorem v4185599 : checked 21 4185599 = true := join 21 4185599 (by decide +kernel) v8371198 v8371199
theorem v2092799 : checked 20 2092799 = true := join 20 2092799 (by decide +kernel) v4185598 v4185599
theorem v1046399 : checked 19 1046399 = true := join 19 1046399 (by decide +kernel) v2092798 v2092799
theorem v523199 : checked 18 523199 = true := join 18 523199 (by decide +kernel) v1046398 v1046399
theorem v261599 : checked 17 261599 = true := join 17 261599 (by decide +kernel) v523198 v523199
theorem v130799 : checked 16 130799 = true := join 16 130799 (by decide +kernel) v261598 v261599
theorem v65399 : checked 15 65399 = true := join 15 65399 (by decide +kernel) v130798 v130799
theorem v32699 : checked 14 32699 = true := join 14 32699 (by decide +kernel) v65398 v65399
theorem v16349 : checked 13 16349 = true := join 13 16349 (by decide +kernel) v32698 v32699
theorem v8174 : checked 12 8174 = true := join 12 8174 (by decide +kernel) v16348 v16349
theorem v32700 : checked 14 32700 = true := by decide +kernel
theorem v65402 : checked 15 65402 = true := by decide +kernel
theorem v130806 : checked 16 130806 = true := by decide +kernel
theorem v261614 : checked 17 261614 = true := by decide +kernel
theorem v523230 : checked 18 523230 = true := by decide +kernel
theorem v1046462 : checked 19 1046462 = true := by decide +kernel
theorem v2092926 : checked 20 2092926 = true := by decide +kernel
theorem v4185854 : checked 21 4185854 = true := by decide +kernel
theorem v8371710 : checked 22 8371710 = true := by decide +kernel
theorem v16743422 : checked 23 16743422 = true := by decide +kernel
theorem v33486846 : checked 24 33486846 = true := by decide +kernel
theorem v66973694 : checked 25 66973694 = true := by decide +kernel
theorem v133947390 : checked 26 133947390 = true := by decide +kernel
theorem v267894782 : checked 27 267894782 = true := by decide +kernel
theorem v535789566 : checked 28 535789566 = true := by decide +kernel
theorem v1071579134 : checked 29 1071579134 = true := by decide +kernel
theorem v2143158270 : checked 30 2143158270 = true := by decide +kernel
theorem v4286316542 : checked 31 4286316542 = true := by decide +kernel
theorem v8572633086 : checked 32 8572633086 = true := by decide +kernel
theorem v17145266174 : checked 33 17145266174 = true := by decide +kernel
theorem v34290532350 : checked 34 34290532350 = true := by decide +kernel
theorem v68581064702 : checked 35 68581064702 = true := by decide +kernel
theorem v137162129406 : checked 36 137162129406 = true := by decide +kernel
theorem v274324258814 : checked 37 274324258814 = true := by decide +kernel
theorem v548648517630 : checked 38 548648517630 = true := by decide +kernel
theorem v1097297035262 : checked 39 1097297035262 = true := by decide +kernel
theorem v2194594070526 : checked 40 2194594070526 = true := by decide +kernel
theorem v4389188141054 : checked 41 4389188141054 = true := by decide +kernel
theorem v8778376282110 : checked 42 8778376282110 = true := by decide +kernel
theorem v17556752564222 : checked 43 17556752564222 = true := by decide +kernel
theorem v17556752564223 : checked 43 17556752564223 = true := by decide +kernel
theorem v8778376282111 : checked 42 8778376282111 = true := join 42 8778376282111 (by decide +kernel) v17556752564222 v17556752564223
theorem v4389188141055 : checked 41 4389188141055 = true := join 41 4389188141055 (by decide +kernel) v8778376282110 v8778376282111
theorem v2194594070527 : checked 40 2194594070527 = true := join 40 2194594070527 (by decide +kernel) v4389188141054 v4389188141055
theorem v1097297035263 : checked 39 1097297035263 = true := join 39 1097297035263 (by decide +kernel) v2194594070526 v2194594070527
theorem v548648517631 : checked 38 548648517631 = true := join 38 548648517631 (by decide +kernel) v1097297035262 v1097297035263
theorem v274324258815 : checked 37 274324258815 = true := join 37 274324258815 (by decide +kernel) v548648517630 v548648517631
theorem v137162129407 : checked 36 137162129407 = true := join 36 137162129407 (by decide +kernel) v274324258814 v274324258815
theorem v68581064703 : checked 35 68581064703 = true := join 35 68581064703 (by decide +kernel) v137162129406 v137162129407
theorem v34290532351 : checked 34 34290532351 = true := join 34 34290532351 (by decide +kernel) v68581064702 v68581064703
theorem v17145266175 : checked 33 17145266175 = true := join 33 17145266175 (by decide +kernel) v34290532350 v34290532351
theorem v8572633087 : checked 32 8572633087 = true := join 32 8572633087 (by decide +kernel) v17145266174 v17145266175
theorem v4286316543 : checked 31 4286316543 = true := join 31 4286316543 (by decide +kernel) v8572633086 v8572633087
theorem v2143158271 : checked 30 2143158271 = true := join 30 2143158271 (by decide +kernel) v4286316542 v4286316543
theorem v1071579135 : checked 29 1071579135 = true := join 29 1071579135 (by decide +kernel) v2143158270 v2143158271
theorem v535789567 : checked 28 535789567 = true := join 28 535789567 (by decide +kernel) v1071579134 v1071579135
theorem v267894783 : checked 27 267894783 = true := join 27 267894783 (by decide +kernel) v535789566 v535789567
theorem v133947391 : checked 26 133947391 = true := join 26 133947391 (by decide +kernel) v267894782 v267894783
theorem v66973695 : checked 25 66973695 = true := join 25 66973695 (by decide +kernel) v133947390 v133947391
theorem v33486847 : checked 24 33486847 = true := join 24 33486847 (by decide +kernel) v66973694 v66973695
theorem v16743423 : checked 23 16743423 = true := join 23 16743423 (by decide +kernel) v33486846 v33486847
theorem v8371711 : checked 22 8371711 = true := join 22 8371711 (by decide +kernel) v16743422 v16743423
theorem v4185855 : checked 21 4185855 = true := join 21 4185855 (by decide +kernel) v8371710 v8371711
theorem v2092927 : checked 20 2092927 = true := join 20 2092927 (by decide +kernel) v4185854 v4185855
theorem v1046463 : checked 19 1046463 = true := join 19 1046463 (by decide +kernel) v2092926 v2092927
theorem v523231 : checked 18 523231 = true := join 18 523231 (by decide +kernel) v1046462 v1046463
theorem v261615 : checked 17 261615 = true := join 17 261615 (by decide +kernel) v523230 v523231
theorem v130807 : checked 16 130807 = true := join 16 130807 (by decide +kernel) v261614 v261615
theorem v65403 : checked 15 65403 = true := join 15 65403 (by decide +kernel) v130806 v130807
theorem v32701 : checked 14 32701 = true := join 14 32701 (by decide +kernel) v65402 v65403
theorem v16350 : checked 13 16350 = true := join 13 16350 (by decide +kernel) v32700 v32701

end Erdos789
