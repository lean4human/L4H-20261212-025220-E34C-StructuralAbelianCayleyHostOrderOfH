import Mixed26Compact10Bundle

namespace E34C.Mixed26
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 8
  · intro d hd hd2
    have hc : Fintype.card A = 26 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 8 choices state5261 rootedOrder = false
    exact tree5261
end E34C.Mixed26
#print axioms E34C.Mixed26.no_host
