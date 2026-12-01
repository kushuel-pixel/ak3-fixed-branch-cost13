import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard31
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert31_2 : checkSlice cand31 cutMask31 40 20 = true := by decide +kernel
#print axioms cutCert31_2
end AK3.FactorLower.Shortlist
