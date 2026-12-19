import Sorted31Compact10Bundle

namespace E34C.Sorted31
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 18
  · intro d hd hd2
    have hc : Fintype.card A = 31 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 18 choices state7114 rootedOrder = false
    exact tree7114
end E34C.Sorted31
#print axioms E34C.Sorted31.no_host
