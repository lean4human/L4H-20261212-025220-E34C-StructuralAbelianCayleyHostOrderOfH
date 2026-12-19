import High1x5Block0Bundle
import High1x5Block8Bundle
import High1x5Block16Bundle
import High1x5Block24Bundle
import High1x5Block32Bundle
import High1x5Block40Bundle
import High1x5Block44Bundle
import High1x5Block45Bundle
import High1x5Block46Bundle

namespace E34C.High1x5
theorem no_host : ¬ E34CModel.hasCayleyHost A := by
  apply no_host_of_exact_flag_search vs all_mem nodup vecs vecs_all productCode code_inj 19
  · intro d hd
    have hc : Fintype.card A = 32 := by decide
    change d + 13 ≤ Fintype.card A at hd
    rw [hc] at hd
    omega
  · rw [codes_cover, List.any_map]
    change codes.any (fun l => prunedSearch vs productCode 19 (tupleChoices vs (l.map (codeVector 5))) (encodePartial productCode (centerPartial A)) rootedOrder) = false
    simp only [← verify_eq]
    simp only [codes, List.any_append, block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46]
    rfl
end E34C.High1x5
#print axioms E34C.High1x5.no_host
