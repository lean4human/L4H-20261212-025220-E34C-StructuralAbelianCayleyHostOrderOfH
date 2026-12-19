import Sorted30Compact36Bundle

namespace E34C.Sorted30
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_sorted_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 17
  · intro d hd hd2
    have hc : Fintype.card A = 30 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 17 choices state26637 rootedOrder = false
    exact tree26637
end E34C.Sorted30
#print axioms E34C.Sorted30.no_host
