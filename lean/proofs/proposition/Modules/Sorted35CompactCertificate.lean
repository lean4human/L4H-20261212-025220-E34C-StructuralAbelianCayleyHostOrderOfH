import Sorted35Compact80Bundle

namespace E34C.Sorted35
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 22
  · intro d hd hd2
    have hc : Fintype.card A = 35 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 22 choices state46000 rootedOrder = false
    exact tree46000
end E34C.Sorted35
#print axioms E34C.Sorted35.no_host
