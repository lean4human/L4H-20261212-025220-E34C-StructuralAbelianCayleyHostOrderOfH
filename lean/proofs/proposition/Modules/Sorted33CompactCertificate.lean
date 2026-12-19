import Sorted33Compact42Bundle

namespace E34C.Sorted33
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 20
  · intro d hd hd2
    have hc : Fintype.card A = 33 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 20 choices state26250 rootedOrder = false
    exact tree26250
end E34C.Sorted33
#print axioms E34C.Sorted33.no_host
