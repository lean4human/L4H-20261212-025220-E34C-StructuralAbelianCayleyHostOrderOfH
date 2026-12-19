import Sorted34Compact78Bundle

namespace E34C.Sorted34
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 21
  · intro d hd hd2
    have hc : Fintype.card A = 34 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 21 choices state47509 rootedOrder = false
    exact tree47509
end E34C.Sorted34
#print axioms E34C.Sorted34.no_host
