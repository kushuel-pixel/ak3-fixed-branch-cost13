import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard29
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert29_2 : checkSlice cand29 cutMask29 40 20 = true := by decide +kernel
#print axioms cutCert29_2
end AK3.FactorLower.Shortlist
