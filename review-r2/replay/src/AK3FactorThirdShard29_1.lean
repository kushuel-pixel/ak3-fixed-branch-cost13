import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard29
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert29_1 : checkSlice cand29 cutMask29 20 20 = true := by decide +kernel
#print axioms cutCert29_1
end AK3.FactorLower.Shortlist
