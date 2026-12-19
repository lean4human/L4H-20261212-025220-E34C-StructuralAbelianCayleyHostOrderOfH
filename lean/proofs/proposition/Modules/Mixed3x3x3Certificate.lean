import Mixed3x3x3Tree0Bundle

namespace E34C.Mixed3x3x3
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 9
  · intro d hd hd2
    have hc : Fintype.card A = 27 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 9 choices state9 rootedOrder = false
    exact tree9
end E34C.Mixed3x3x3
#print axioms E34C.Mixed3x3x3.no_host
