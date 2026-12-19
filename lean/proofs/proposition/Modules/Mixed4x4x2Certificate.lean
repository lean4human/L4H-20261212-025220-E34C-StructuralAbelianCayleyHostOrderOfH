import Mixed4x4x2CertPart20Bundle

namespace E34C.Mixed4x4x2
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_min_search vs all_mem nodup code code_inj
    (fun a => (code_bound a).trans (by decide)) diff diff_code actions actions_valid 19
  · intro d hd hd2
    have hc : Fintype.card A = 32 := by decide
    rw [hc] at hd hd2
    omega
  · rw [vs_code]
    change encodedSearch all diff 19 choices state5237 rootedOrder = false
    exact tree5237
end E34C.Mixed4x4x2
#print axioms E34C.Mixed4x4x2.no_host
