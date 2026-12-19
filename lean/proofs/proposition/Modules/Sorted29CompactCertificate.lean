import Sorted29Compact4Bundle

namespace E34C.Sorted29
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 16
  · intro d hd hd2
    have hc : Fintype.card A = 29 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 16 choices state4172 rootedOrder = false
    exact tree4172
end E34C.Sorted29
#print axioms E34C.Sorted29.no_host
