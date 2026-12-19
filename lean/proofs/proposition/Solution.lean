import Target
import FinalReduction
import FinalTransport
import Z24Certificate
import Sorted12x2CompactCertificate
import Mixed6x2x2Certificate
import Mixed25Certificate
import Mixed5x5Certificate
import Mixed26CompactCertificate
import Mixed27Certificate
import Mixed9x3Certificate
import Mixed3x3x3Certificate
import Sorted28CompactCertificate
import Sorted14x2CompactCertificate
import Sorted29CompactCertificate
import Sorted30CompactCertificate
import Sorted31CompactCertificate
import Sorted32CompactCertificate
import Sorted16x2CompactCertificate
import Sorted8x4CompactCertificate
import Sorted8x2x2CompactCertificate
import Mixed4x4x2Certificate
import High4AutoCertificate
import High1x5Certificate
import Sorted33CompactCertificate
import Sorted34CompactCertificate
import Sorted35CompactCertificate

open E34C

private theorem checked_model : E34CModel.target := by
  apply reduce_to_standard
  intro l hl
  simp only [standardShapes, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => Z24.no_host (transport (factorSingle 24) h)
  · exact Sorted12x2.no_host
  · exact Mixed6x2x2.no_host
  · exact Mixed25.no_host
  · exact Mixed5x5.no_host
  · exact Mixed26.no_host
  · exact Mixed27.no_host
  · exact Mixed9x3.no_host
  · exact Mixed3x3x3.no_host
  · exact Sorted28.no_host
  · exact Sorted14x2.no_host
  · exact Sorted29.no_host
  · exact Sorted30.no_host
  · exact Sorted31.no_host
  · exact Sorted32.no_host
  · exact Sorted16x2.no_host
  · exact Sorted8x4.no_host
  · exact Sorted8x2x2.no_host
  · exact Mixed4x4x2.no_host
  · exact fun h => High4Auto.no_host (transport (highMixedEquiv) h)
  · exact fun h => High1x5.no_host (transport (highElementaryEquiv) h)
  · exact Sorted33.no_host
  · exact Sorted34.no_host
  · exact Sorted35.no_host

theorem wishpool_proof : wishpool_target_prop := by
  change E34CModel.target
  exact checked_model

#print axioms wishpool_proof
