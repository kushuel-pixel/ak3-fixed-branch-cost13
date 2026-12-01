import AK3Cap13Shard0324
import AK3Cap13Shard0325
import AK3Cap13Shard0326
import AK3Cap13Shard0327
import AK3Cap13Shard0328
import AK3Cap13Shard0329
import AK3Cap13Shard0330
import AK3Cap13Shard0331
import AK3Cap13Shard0332
import AK3Cap13Shard0333
import AK3Cap13Shard0334
import AK3Cap13Shard0335
import AK3Cap13Shard0336
import AK3Cap13Shard0337
import AK3Cap13Shard0338
import AK3Cap13Shard0339
import AK3Cap13Shard0340
import AK3Cap13Shard0341
import AK3Cap13Shard0342
import AK3Cap13Shard0343
import AK3Cap13Shard0344
import AK3Cap13Shard0345
import AK3Cap13Shard0346
import AK3Cap13Shard0347
import AK3Cap13Shard0348
import AK3Cap13Shard0349
import AK3Cap13Shard0350
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group12 : List (List Int) := [suffix324,suffix325,suffix326,suffix327,suffix328,suffix329,suffix330,suffix331,suffix332,suffix333,suffix334,suffix335,suffix336,suffix337,suffix338,suffix339,suffix340,suffix341,suffix342,suffix343,suffix344,suffix345,suffix346,suffix347,suffix348,suffix349,suffix350]
theorem groupClose12 (b v : List Int) (hb : b ∈ group12) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group12,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close324 v hv
  · subst b; exact close325 v hv
  · subst b; exact close326 v hv
  · subst b; exact close327 v hv
  · subst b; exact close328 v hv
  · subst b; exact close329 v hv
  · subst b; exact close330 v hv
  · subst b; exact close331 v hv
  · subst b; exact close332 v hv
  · subst b; exact close333 v hv
  · subst b; exact close334 v hv
  · subst b; exact close335 v hv
  · subst b; exact close336 v hv
  · subst b; exact close337 v hv
  · subst b; exact close338 v hv
  · subst b; exact close339 v hv
  · subst b; exact close340 v hv
  · subst b; exact close341 v hv
  · subst b; exact close342 v hv
  · subst b; exact close343 v hv
  · subst b; exact close344 v hv
  · subst b; exact close345 v hv
  · subst b; exact close346 v hv
  · subst b; exact close347 v hv
  · subst b; exact close348 v hv
  · subst b; exact close349 v hv
  · subst b; exact close350 v hv
end AK3.Cost13.Batch
