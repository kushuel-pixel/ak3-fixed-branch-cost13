import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard33
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert33_1 : checkSlice cand33 cutMask33 20 20 = true := by decide +kernel
#print axioms cutCert33_1
end AK3.FactorLower.Shortlist
