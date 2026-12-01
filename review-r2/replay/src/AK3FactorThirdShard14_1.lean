import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard14
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert14_1 : checkSlice cand14 cutMask14 20 20 = true := by decide +kernel
#print axioms cutCert14_1
end AK3.FactorLower.Shortlist
