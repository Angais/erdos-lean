import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v67108856 : checked 25 67108856 = true := by decide +kernel
theorem v134217714 : checked 26 134217714 = true := by decide +kernel
theorem v268435430 : checked 27 268435430 = true := by decide +kernel
theorem v536870862 : checked 28 536870862 = true := by decide +kernel
theorem v1073741726 : checked 29 1073741726 = true := by decide +kernel
theorem v2147483454 : checked 30 2147483454 = true := by decide +kernel
theorem v4294966910 : checked 31 4294966910 = true := by decide +kernel
theorem v8589933822 : checked 32 8589933822 = true := by decide +kernel
theorem v17179867646 : checked 33 17179867646 = true := by decide +kernel
theorem v34359735294 : checked 34 34359735294 = true := by decide +kernel
theorem v68719470590 : checked 35 68719470590 = true := by decide +kernel
theorem v137438941182 : checked 36 137438941182 = true := by decide +kernel
theorem v274877882366 : checked 37 274877882366 = true := by decide +kernel
theorem v549755764734 : checked 38 549755764734 = true := by decide +kernel
theorem v1099511529470 : checked 39 1099511529470 = true := by decide +kernel
theorem v2199023058942 : checked 40 2199023058942 = true := by decide +kernel
theorem v4398046117886 : checked 41 4398046117886 = true := by decide +kernel
theorem v4398046117887 : checked 41 4398046117887 = true := by decide +kernel
theorem v2199023058943 : checked 40 2199023058943 = true := join 40 2199023058943 (by decide +kernel) v4398046117886 v4398046117887
theorem v1099511529471 : checked 39 1099511529471 = true := join 39 1099511529471 (by decide +kernel) v2199023058942 v2199023058943
theorem v549755764735 : checked 38 549755764735 = true := join 38 549755764735 (by decide +kernel) v1099511529470 v1099511529471
theorem v274877882367 : checked 37 274877882367 = true := join 37 274877882367 (by decide +kernel) v549755764734 v549755764735
theorem v137438941183 : checked 36 137438941183 = true := join 36 137438941183 (by decide +kernel) v274877882366 v274877882367
theorem v68719470591 : checked 35 68719470591 = true := join 35 68719470591 (by decide +kernel) v137438941182 v137438941183
theorem v34359735295 : checked 34 34359735295 = true := join 34 34359735295 (by decide +kernel) v68719470590 v68719470591
theorem v17179867647 : checked 33 17179867647 = true := join 33 17179867647 (by decide +kernel) v34359735294 v34359735295
theorem v8589933823 : checked 32 8589933823 = true := join 32 8589933823 (by decide +kernel) v17179867646 v17179867647
theorem v4294966911 : checked 31 4294966911 = true := join 31 4294966911 (by decide +kernel) v8589933822 v8589933823
theorem v2147483455 : checked 30 2147483455 = true := join 30 2147483455 (by decide +kernel) v4294966910 v4294966911
theorem v1073741727 : checked 29 1073741727 = true := join 29 1073741727 (by decide +kernel) v2147483454 v2147483455
theorem v536870863 : checked 28 536870863 = true := join 28 536870863 (by decide +kernel) v1073741726 v1073741727
theorem v268435431 : checked 27 268435431 = true := join 27 268435431 (by decide +kernel) v536870862 v536870863
theorem v134217715 : checked 26 134217715 = true := join 26 134217715 (by decide +kernel) v268435430 v268435431
theorem v67108857 : checked 25 67108857 = true := join 25 67108857 (by decide +kernel) v134217714 v134217715
theorem v33554428 : checked 24 33554428 = true := join 24 33554428 (by decide +kernel) v67108856 v67108857
theorem v134217716 : checked 26 134217716 = true := by decide +kernel
theorem v268435434 : checked 27 268435434 = true := by decide +kernel
theorem v536870870 : checked 28 536870870 = true := by decide +kernel
theorem v1073741742 : checked 29 1073741742 = true := by decide +kernel
theorem v2147483486 : checked 30 2147483486 = true := by decide +kernel
theorem v4294966974 : checked 31 4294966974 = true := by decide +kernel
theorem v8589933950 : checked 32 8589933950 = true := by decide +kernel
theorem v17179867902 : checked 33 17179867902 = true := by decide +kernel
theorem v34359735806 : checked 34 34359735806 = true := by decide +kernel
theorem v68719471614 : checked 35 68719471614 = true := by decide +kernel
theorem v137438943230 : checked 36 137438943230 = true := by decide +kernel
theorem v274877886462 : checked 37 274877886462 = true := by decide +kernel
theorem v549755772926 : checked 38 549755772926 = true := by decide +kernel
theorem v1099511545854 : checked 39 1099511545854 = true := by decide +kernel
theorem v2199023091710 : checked 40 2199023091710 = true := by decide +kernel
theorem v4398046183422 : checked 41 4398046183422 = true := by decide +kernel
theorem v8796092366846 : checked 42 8796092366846 = true := by decide +kernel
theorem v8796092366847 : checked 42 8796092366847 = true := by decide +kernel
theorem v4398046183423 : checked 41 4398046183423 = true := join 41 4398046183423 (by decide +kernel) v8796092366846 v8796092366847
theorem v2199023091711 : checked 40 2199023091711 = true := join 40 2199023091711 (by decide +kernel) v4398046183422 v4398046183423
theorem v1099511545855 : checked 39 1099511545855 = true := join 39 1099511545855 (by decide +kernel) v2199023091710 v2199023091711
theorem v549755772927 : checked 38 549755772927 = true := join 38 549755772927 (by decide +kernel) v1099511545854 v1099511545855
theorem v274877886463 : checked 37 274877886463 = true := join 37 274877886463 (by decide +kernel) v549755772926 v549755772927
theorem v137438943231 : checked 36 137438943231 = true := join 36 137438943231 (by decide +kernel) v274877886462 v274877886463
theorem v68719471615 : checked 35 68719471615 = true := join 35 68719471615 (by decide +kernel) v137438943230 v137438943231
theorem v34359735807 : checked 34 34359735807 = true := join 34 34359735807 (by decide +kernel) v68719471614 v68719471615
theorem v17179867903 : checked 33 17179867903 = true := join 33 17179867903 (by decide +kernel) v34359735806 v34359735807
theorem v8589933951 : checked 32 8589933951 = true := join 32 8589933951 (by decide +kernel) v17179867902 v17179867903
theorem v4294966975 : checked 31 4294966975 = true := join 31 4294966975 (by decide +kernel) v8589933950 v8589933951
theorem v2147483487 : checked 30 2147483487 = true := join 30 2147483487 (by decide +kernel) v4294966974 v4294966975
theorem v1073741743 : checked 29 1073741743 = true := join 29 1073741743 (by decide +kernel) v2147483486 v2147483487
theorem v536870871 : checked 28 536870871 = true := join 28 536870871 (by decide +kernel) v1073741742 v1073741743
theorem v268435435 : checked 27 268435435 = true := join 27 268435435 (by decide +kernel) v536870870 v536870871
theorem v134217717 : checked 26 134217717 = true := join 26 134217717 (by decide +kernel) v268435434 v268435435
theorem v67108858 : checked 25 67108858 = true := join 25 67108858 (by decide +kernel) v134217716 v134217717
theorem v268435436 : checked 27 268435436 = true := by decide +kernel
theorem v536870874 : checked 28 536870874 = true := by decide +kernel
theorem v1073741750 : checked 29 1073741750 = true := by decide +kernel
theorem v2147483502 : checked 30 2147483502 = true := by decide +kernel
theorem v4294967006 : checked 31 4294967006 = true := by decide +kernel
theorem v8589934014 : checked 32 8589934014 = true := by decide +kernel
theorem v17179868030 : checked 33 17179868030 = true := by decide +kernel
theorem v34359736062 : checked 34 34359736062 = true := by decide +kernel
theorem v68719472126 : checked 35 68719472126 = true := by decide +kernel
theorem v137438944254 : checked 36 137438944254 = true := by decide +kernel
theorem v274877888510 : checked 37 274877888510 = true := by decide +kernel
theorem v549755777022 : checked 38 549755777022 = true := by decide +kernel
theorem v1099511554046 : checked 39 1099511554046 = true := by decide +kernel
theorem v2199023108094 : checked 40 2199023108094 = true := by decide +kernel
theorem v4398046216190 : checked 41 4398046216190 = true := by decide +kernel
theorem v4398046216191 : checked 41 4398046216191 = true := by decide +kernel
theorem v2199023108095 : checked 40 2199023108095 = true := join 40 2199023108095 (by decide +kernel) v4398046216190 v4398046216191
theorem v1099511554047 : checked 39 1099511554047 = true := join 39 1099511554047 (by decide +kernel) v2199023108094 v2199023108095
theorem v549755777023 : checked 38 549755777023 = true := join 38 549755777023 (by decide +kernel) v1099511554046 v1099511554047
theorem v274877888511 : checked 37 274877888511 = true := join 37 274877888511 (by decide +kernel) v549755777022 v549755777023
theorem v137438944255 : checked 36 137438944255 = true := join 36 137438944255 (by decide +kernel) v274877888510 v274877888511
theorem v68719472127 : checked 35 68719472127 = true := join 35 68719472127 (by decide +kernel) v137438944254 v137438944255
theorem v34359736063 : checked 34 34359736063 = true := join 34 34359736063 (by decide +kernel) v68719472126 v68719472127
theorem v17179868031 : checked 33 17179868031 = true := join 33 17179868031 (by decide +kernel) v34359736062 v34359736063
theorem v8589934015 : checked 32 8589934015 = true := join 32 8589934015 (by decide +kernel) v17179868030 v17179868031
theorem v4294967007 : checked 31 4294967007 = true := join 31 4294967007 (by decide +kernel) v8589934014 v8589934015
theorem v2147483503 : checked 30 2147483503 = true := join 30 2147483503 (by decide +kernel) v4294967006 v4294967007
theorem v1073741751 : checked 29 1073741751 = true := join 29 1073741751 (by decide +kernel) v2147483502 v2147483503
theorem v536870875 : checked 28 536870875 = true := join 28 536870875 (by decide +kernel) v1073741750 v1073741751
theorem v268435437 : checked 27 268435437 = true := join 27 268435437 (by decide +kernel) v536870874 v536870875
theorem v134217718 : checked 26 134217718 = true := join 26 134217718 (by decide +kernel) v268435436 v268435437
theorem v536870876 : checked 28 536870876 = true := by decide +kernel
theorem v1073741754 : checked 29 1073741754 = true := by decide +kernel
theorem v2147483510 : checked 30 2147483510 = true := by decide +kernel
theorem v4294967022 : checked 31 4294967022 = true := by decide +kernel
theorem v8589934046 : checked 32 8589934046 = true := by decide +kernel
theorem v17179868094 : checked 33 17179868094 = true := by decide +kernel
theorem v34359736190 : checked 34 34359736190 = true := by decide +kernel
theorem v68719472382 : checked 35 68719472382 = true := by decide +kernel
theorem v137438944766 : checked 36 137438944766 = true := by decide +kernel
theorem v274877889534 : checked 37 274877889534 = true := by decide +kernel
theorem v549755779070 : checked 38 549755779070 = true := by decide +kernel
theorem v1099511558142 : checked 39 1099511558142 = true := by decide +kernel
theorem v2199023116286 : checked 40 2199023116286 = true := by decide +kernel
theorem v4398046232574 : checked 41 4398046232574 = true := by decide +kernel
theorem v8796092465150 : checked 42 8796092465150 = true := by decide +kernel
theorem v8796092465151 : checked 42 8796092465151 = true := by decide +kernel
theorem v4398046232575 : checked 41 4398046232575 = true := join 41 4398046232575 (by decide +kernel) v8796092465150 v8796092465151
theorem v2199023116287 : checked 40 2199023116287 = true := join 40 2199023116287 (by decide +kernel) v4398046232574 v4398046232575
theorem v1099511558143 : checked 39 1099511558143 = true := join 39 1099511558143 (by decide +kernel) v2199023116286 v2199023116287
theorem v549755779071 : checked 38 549755779071 = true := join 38 549755779071 (by decide +kernel) v1099511558142 v1099511558143
theorem v274877889535 : checked 37 274877889535 = true := join 37 274877889535 (by decide +kernel) v549755779070 v549755779071
theorem v137438944767 : checked 36 137438944767 = true := join 36 137438944767 (by decide +kernel) v274877889534 v274877889535
theorem v68719472383 : checked 35 68719472383 = true := join 35 68719472383 (by decide +kernel) v137438944766 v137438944767
theorem v34359736191 : checked 34 34359736191 = true := join 34 34359736191 (by decide +kernel) v68719472382 v68719472383
theorem v17179868095 : checked 33 17179868095 = true := join 33 17179868095 (by decide +kernel) v34359736190 v34359736191
theorem v8589934047 : checked 32 8589934047 = true := join 32 8589934047 (by decide +kernel) v17179868094 v17179868095
theorem v4294967023 : checked 31 4294967023 = true := join 31 4294967023 (by decide +kernel) v8589934046 v8589934047
theorem v2147483511 : checked 30 2147483511 = true := join 30 2147483511 (by decide +kernel) v4294967022 v4294967023
theorem v1073741755 : checked 29 1073741755 = true := join 29 1073741755 (by decide +kernel) v2147483510 v2147483511
theorem v536870877 : checked 28 536870877 = true := join 28 536870877 (by decide +kernel) v1073741754 v1073741755
theorem v268435438 : checked 27 268435438 = true := join 27 268435438 (by decide +kernel) v536870876 v536870877
theorem v1073741756 : checked 29 1073741756 = true := by decide +kernel
theorem v2147483514 : checked 30 2147483514 = true := by decide +kernel
theorem v4294967030 : checked 31 4294967030 = true := by decide +kernel
theorem v8589934062 : checked 32 8589934062 = true := by decide +kernel
theorem v17179868126 : checked 33 17179868126 = true := by decide +kernel
theorem v34359736254 : checked 34 34359736254 = true := by decide +kernel
theorem v68719472510 : checked 35 68719472510 = true := by decide +kernel
theorem v137438945022 : checked 36 137438945022 = true := by decide +kernel
theorem v274877890046 : checked 37 274877890046 = true := by decide +kernel
theorem v549755780094 : checked 38 549755780094 = true := by decide +kernel
theorem v1099511560190 : checked 39 1099511560190 = true := by decide +kernel
theorem v1099511560191 : checked 39 1099511560191 = true := by decide +kernel
theorem v549755780095 : checked 38 549755780095 = true := join 38 549755780095 (by decide +kernel) v1099511560190 v1099511560191
theorem v274877890047 : checked 37 274877890047 = true := join 37 274877890047 (by decide +kernel) v549755780094 v549755780095
theorem v137438945023 : checked 36 137438945023 = true := join 36 137438945023 (by decide +kernel) v274877890046 v274877890047
theorem v68719472511 : checked 35 68719472511 = true := join 35 68719472511 (by decide +kernel) v137438945022 v137438945023
theorem v34359736255 : checked 34 34359736255 = true := join 34 34359736255 (by decide +kernel) v68719472510 v68719472511
theorem v17179868127 : checked 33 17179868127 = true := join 33 17179868127 (by decide +kernel) v34359736254 v34359736255
theorem v8589934063 : checked 32 8589934063 = true := join 32 8589934063 (by decide +kernel) v17179868126 v17179868127
theorem v4294967031 : checked 31 4294967031 = true := join 31 4294967031 (by decide +kernel) v8589934062 v8589934063
theorem v2147483515 : checked 30 2147483515 = true := join 30 2147483515 (by decide +kernel) v4294967030 v4294967031
theorem v1073741757 : checked 29 1073741757 = true := join 29 1073741757 (by decide +kernel) v2147483514 v2147483515
theorem v536870878 : checked 28 536870878 = true := join 28 536870878 (by decide +kernel) v1073741756 v1073741757
theorem v2147483516 : checked 30 2147483516 = true := by decide +kernel
theorem v4294967034 : checked 31 4294967034 = true := by decide +kernel
theorem v8589934070 : checked 32 8589934070 = true := by decide +kernel
theorem v17179868142 : checked 33 17179868142 = true := by decide +kernel
theorem v34359736286 : checked 34 34359736286 = true := by decide +kernel
theorem v68719472574 : checked 35 68719472574 = true := by decide +kernel
theorem v137438945150 : checked 36 137438945150 = true := by decide +kernel
theorem v274877890302 : checked 37 274877890302 = true := by decide +kernel
theorem v549755780606 : checked 38 549755780606 = true := by decide +kernel
theorem v1099511561214 : checked 39 1099511561214 = true := by decide +kernel
theorem v2199023122430 : checked 40 2199023122430 = true := by decide +kernel
theorem v4398046244862 : checked 41 4398046244862 = true := by decide +kernel
theorem v8796092489726 : checked 42 8796092489726 = true := by decide +kernel
theorem v17592184979454 : checked 43 17592184979454 = true := by decide +kernel
theorem v35184369958910 : checked 44 35184369958910 = true := by decide +kernel
theorem v35184369958911 : checked 44 35184369958911 = true := by decide +kernel
theorem v17592184979455 : checked 43 17592184979455 = true := join 43 17592184979455 (by decide +kernel) v35184369958910 v35184369958911
theorem v8796092489727 : checked 42 8796092489727 = true := join 42 8796092489727 (by decide +kernel) v17592184979454 v17592184979455
theorem v4398046244863 : checked 41 4398046244863 = true := join 41 4398046244863 (by decide +kernel) v8796092489726 v8796092489727
theorem v2199023122431 : checked 40 2199023122431 = true := join 40 2199023122431 (by decide +kernel) v4398046244862 v4398046244863
theorem v1099511561215 : checked 39 1099511561215 = true := join 39 1099511561215 (by decide +kernel) v2199023122430 v2199023122431
theorem v549755780607 : checked 38 549755780607 = true := join 38 549755780607 (by decide +kernel) v1099511561214 v1099511561215
theorem v274877890303 : checked 37 274877890303 = true := join 37 274877890303 (by decide +kernel) v549755780606 v549755780607
theorem v137438945151 : checked 36 137438945151 = true := join 36 137438945151 (by decide +kernel) v274877890302 v274877890303
theorem v68719472575 : checked 35 68719472575 = true := join 35 68719472575 (by decide +kernel) v137438945150 v137438945151
theorem v34359736287 : checked 34 34359736287 = true := join 34 34359736287 (by decide +kernel) v68719472574 v68719472575
theorem v17179868143 : checked 33 17179868143 = true := join 33 17179868143 (by decide +kernel) v34359736286 v34359736287
theorem v8589934071 : checked 32 8589934071 = true := join 32 8589934071 (by decide +kernel) v17179868142 v17179868143
theorem v4294967035 : checked 31 4294967035 = true := join 31 4294967035 (by decide +kernel) v8589934070 v8589934071
theorem v2147483517 : checked 30 2147483517 = true := join 30 2147483517 (by decide +kernel) v4294967034 v4294967035
theorem v1073741758 : checked 29 1073741758 = true := join 29 1073741758 (by decide +kernel) v2147483516 v2147483517

end Erdos789
