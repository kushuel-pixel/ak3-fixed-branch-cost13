import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard03
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert03_0 : checkSlice cand03 cutMask03 0 20 = true := by decide +kernel
#print axioms cutCert03_0
end AK3.FactorLower.Shortlist
