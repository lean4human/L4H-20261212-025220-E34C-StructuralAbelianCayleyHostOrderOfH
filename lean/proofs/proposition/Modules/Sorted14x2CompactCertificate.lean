import Sorted14x2Compact6Bundle

namespace E34C.Sorted14x2
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 12
  · intro d hd hd2
    have hc : Fintype.card A = 28 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 12 choices state4677 rootedOrder = false
    exact tree4677
end E34C.Sorted14x2
#print axioms E34C.Sorted14x2.no_host
