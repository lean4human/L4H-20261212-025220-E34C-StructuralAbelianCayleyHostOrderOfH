import Mixed27CertPart32Bundle

namespace E34C.Mixed27
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 9
  · intro d hd hd2
    have hc : Fintype.card A = 27 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 9 choices state4475 rootedOrder = false
    exact tree4475
end E34C.Mixed27
#print axioms E34C.Mixed27.no_host
