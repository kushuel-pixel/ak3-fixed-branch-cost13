import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard28
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert28_2 : checkSlice cand28 cutMask28 40 20 = true := by decide +kernel
#print axioms cutCert28_2
end AK3.FactorLower.Shortlist
