import High4AutoTree65Bundle

namespace E34C.High4Auto
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_min_search vs all_mem nodup productCode code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 19
  · intro d hd hd2
    have hc : Fintype.card A = 32 := by decide
    rw [hc] at hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 19 choices state3908 rootedOrder = false
    exact tree3908
end E34C.High4Auto
#print axioms E34C.High4Auto.no_host
