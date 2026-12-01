import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard05
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert05_2 : checkSlice cand05 cutMask05 40 20 = true := by decide +kernel
#print axioms cutCert05_2
end AK3.FactorLower.Shortlist
