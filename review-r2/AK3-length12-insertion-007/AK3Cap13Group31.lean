import AK3Cap13Shard0837
import AK3Cap13Shard0838
import AK3Cap13Shard0839
import AK3Cap13Shard0840
import AK3Cap13Shard0841
import AK3Cap13Shard0842
import AK3Cap13Shard0843
import AK3Cap13Shard0844
import AK3Cap13Shard0845
import AK3Cap13Shard0846
import AK3Cap13Shard0847
import AK3Cap13Shard0848
import AK3Cap13Shard0849
import AK3Cap13Shard0850
import AK3Cap13Shard0851
import AK3Cap13Shard0852
import AK3Cap13Shard0853
import AK3Cap13Shard0854
import AK3Cap13Shard0855
import AK3Cap13Shard0856
import AK3Cap13Shard0857
import AK3Cap13Shard0858
import AK3Cap13Shard0859
import AK3Cap13Shard0860
import AK3Cap13Shard0861
import AK3Cap13Shard0862
import AK3Cap13Shard0863
namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def group31 : List (List Int) := [suffix837,suffix838,suffix839,suffix840,suffix841,suffix842,suffix843,suffix844,suffix845,suffix846,suffix847,suffix848,suffix849,suffix850,suffix851,suffix852,suffix853,suffix854,suffix855,suffix856,suffix857,suffix858,suffix859,suffix860,suffix861,suffix862,suffix863]
theorem groupClose31 (b v : List Int) (hb : b ∈ group31) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by
  simp only [group31,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst b; exact close837 v hv
  · subst b; exact close838 v hv
  · subst b; exact close839 v hv
  · subst b; exact close840 v hv
  · subst b; exact close841 v hv
  · subst b; exact close842 v hv
  · subst b; exact close843 v hv
  · subst b; exact close844 v hv
  · subst b; exact close845 v hv
  · subst b; exact close846 v hv
  · subst b; exact close847 v hv
  · subst b; exact close848 v hv
  · subst b; exact close849 v hv
  · subst b; exact close850 v hv
  · subst b; exact close851 v hv
  · subst b; exact close852 v hv
  · subst b; exact close853 v hv
  · subst b; exact close854 v hv
  · subst b; exact close855 v hv
  · subst b; exact close856 v hv
  · subst b; exact close857 v hv
  · subst b; exact close858 v hv
  · subst b; exact close859 v hv
  · subst b; exact close860 v hv
  · subst b; exact close861 v hv
  · subst b; exact close862 v hv
  · subst b; exact close863 v hv
end AK3.Cost13.Batch
