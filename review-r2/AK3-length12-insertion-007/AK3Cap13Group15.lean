import AK3Cap13Shard0405
import AK3Cap13Shard0406
import AK3Cap13Shard0407
import AK3Cap13Shard0408
import AK3Cap13Shard0409
import AK3Cap13Shard0410
import AK3Cap13Shard0411
import AK3Cap13Shard0412
import AK3Cap13Shard0413
import AK3Cap13Shard0414
import AK3Cap13Shard0415
import AK3Cap13Shard0416
import AK3Cap13Shard0417
import AK3Cap13Shard0418
import AK3Cap13Shard0419
import AK3Cap13Shard0420
import AK3Cap13Shard0421
import AK3Cap13Shard0422
import AK3Cap13Shard0423
import AK3Cap13Shard0424
import AK3Cap13Shard0425
import AK3Cap13Shard0426
import AK3Cap13Shard0427
import AK3Cap13Shard0428
import AK3Cap13Shard0429
import AK3Cap13Shard0430
import AK3Cap13Shard0431
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group15 : List (List Int) := [suffix405,suffix406,suffix407,suffix408,suffix409,suffix410,suffix411,suffix412,suffix413,suffix414,suffix415,suffix416,suffix417,suffix418,suffix419,suffix420,suffix421,suffix422,suffix423,suffix424,suffix425,suffix426,suffix427,suffix428,suffix429,suffix430,suffix431]
theorem groupClose15 (b v : List Int) (hb : b ∈ group15) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group15,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close405 v hv
  · subst b; exact close406 v hv
  · subst b; exact close407 v hv
  · subst b; exact close408 v hv
  · subst b; exact close409 v hv
  · subst b; exact close410 v hv
  · subst b; exact close411 v hv
  · subst b; exact close412 v hv
  · subst b; exact close413 v hv
  · subst b; exact close414 v hv
  · subst b; exact close415 v hv
  · subst b; exact close416 v hv
  · subst b; exact close417 v hv
  · subst b; exact close418 v hv
  · subst b; exact close419 v hv
  · subst b; exact close420 v hv
  · subst b; exact close421 v hv
  · subst b; exact close422 v hv
  · subst b; exact close423 v hv
  · subst b; exact close424 v hv
  · subst b; exact close425 v hv
  · subst b; exact close426 v hv
  · subst b; exact close427 v hv
  · subst b; exact close428 v hv
  · subst b; exact close429 v hv
  · subst b; exact close430 v hv
  · subst b; exact close431 v hv
end AK3.Cost13.Batch
