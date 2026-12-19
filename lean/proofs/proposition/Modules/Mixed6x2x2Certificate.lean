import Mixed6x2x2Tree16Bundle

namespace E34C.Mixed6x2x2
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 6
  · intro d hd hd2
    have hc : Fintype.card A = 24 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 6 choices state185 rootedOrder = false
    exact tree185
end E34C.Mixed6x2x2
#print axioms E34C.Mixed6x2x2.no_host
