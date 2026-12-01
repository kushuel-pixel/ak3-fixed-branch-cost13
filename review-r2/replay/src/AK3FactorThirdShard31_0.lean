import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard31
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert31_0 : checkSlice cand31 cutMask31 0 20 = true := by decide +kernel
#print axioms cutCert31_0
end AK3.FactorLower.Shortlist
