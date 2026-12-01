import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix740 : List Int := [6,-1,-6,-1,-1,6]
private def w740_0 : List Int := [-6,-1,-1,-1,-1,-1,6,-1,-6,-1,-1,6]
private theorem k740_0 : ClosedSkeleton12 w740_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_1 : List Int := [-1,-1,-1,-1,-6,-1,6,-1,-6,-1,-1,6]
private theorem k740_1 : ClosedSkeleton12 w740_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_2 : List Int := [6,6,6,6,6,1,6,-1,-6,-1,-1,6]
private theorem k740_2 : ClosedSkeleton12 w740_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_3 : List Int := [-6,-6,1,-6,-1,6,6,-1,-6,-1,-1,6]
private theorem k740_3 : ClosedSkeleton12 w740_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_4 : List Int := [6,1,-6,1,1,6,6,-1,-6,-1,-1,6]
private theorem k740_4 : ClosedSkeleton12 w740_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w740_5 : List Int := [-1,-6,-1,6,6,6,6,-1,-6,-1,-1,6]
private theorem k740_5 : ClosedSkeleton12 w740_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket740 : List (List Int) := [w740_0,w740_1,w740_2,w740_3,w740_4,w740_5]
private theorem cov740 : dfaShardWords suffix740 6 = bucket740 := by decide +kernel
theorem close740 (v : List Int) (hv : v ∈ dfaShardWords suffix740 6) : ClosedSkeleton12 v := by
  rw [cov740] at hv
  simp only [bucket740,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k740_0
  · exact hv.symm ▸ k740_1
  · exact hv.symm ▸ k740_2
  · exact hv.symm ▸ k740_3
  · exact hv.symm ▸ k740_4
  · exact hv.symm ▸ k740_5
#print axioms close740
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix741 : List Int := [1,1,-6,-1,-1,6]
private def w741_0 : List Int := [-6,1,6,1,1,1,1,1,-6,-1,-1,6]
private theorem k741_0 : ClosedSkeleton12 w741_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_1 : List Int := [6,6,1,6,1,1,1,1,-6,-1,-1,6]
private theorem k741_1 : ClosedSkeleton12 w741_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_2 : List Int := [-1,-6,-1,-6,-6,1,1,1,-6,-1,-1,6]
private theorem k741_2 : ClosedSkeleton12 w741_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_3 : List Int := [1,1,-6,-1,6,1,1,1,-6,-1,-1,6]
private theorem k741_3 : ClosedSkeleton12 w741_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_4 : List Int := [6,-1,-1,-6,-1,-6,1,1,-6,-1,-1,6]
private theorem k741_4 : ClosedSkeleton12 w741_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_5 : List Int := [-1,-6,1,1,-6,-6,1,1,-6,-1,-1,6]
private theorem k741_5 : ClosedSkeleton12 w741_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_6 : List Int := [1,1,6,6,-1,6,1,1,-6,-1,-1,6]
private theorem k741_6 : ClosedSkeleton12 w741_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_7 : List Int := [-1,6,6,1,1,6,1,1,-6,-1,-1,6]
private theorem k741_7 : ClosedSkeleton12 w741_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w741_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w741_7 28 (by decide +kernel))
private def w741_8 : List Int := [-6,-6,-6,-6,1,6,1,1,-6,-1,-1,6]
private theorem k741_8 : ClosedSkeleton12 w741_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w741_9 : List Int := [6,1,-6,-1,6,6,1,1,-6,-1,-1,6]
private theorem k741_9 : ClosedSkeleton12 w741_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w741_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w741_9 28 (by decide +kernel))
def bucket741 : List (List Int) := [w741_0,w741_1,w741_2,w741_3,w741_4,w741_5,w741_6,w741_7,w741_8,w741_9]
private theorem cov741 : dfaShardWords suffix741 6 = bucket741 := by decide +kernel
theorem close741 (v : List Int) (hv : v ∈ dfaShardWords suffix741 6) : ClosedSkeleton12 v := by
  rw [cov741] at hv
  simp only [bucket741,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k741_0
  · exact hv.symm ▸ k741_1
  · exact hv.symm ▸ k741_2
  · exact hv.symm ▸ k741_3
  · exact hv.symm ▸ k741_4
  · exact hv.symm ▸ k741_5
  · exact hv.symm ▸ k741_6
  · exact hv.symm ▸ k741_7
  · exact hv.symm ▸ k741_8
  · exact hv.symm ▸ k741_9
#print axioms close741
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix742 : List Int := [-6,1,-6,-1,-1,6]
private def w742_0 : List Int := [-1,6,-1,-6,-1,-1,-6,1,-6,-1,-1,6]
private theorem k742_0 : ClosedSkeleton12 w742_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_0 28 (by decide +kernel))
private def w742_1 : List Int := [1,6,-1,6,-1,-1,-6,1,-6,-1,-1,6]
private theorem k742_1 : ClosedSkeleton12 w742_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_1 28 (by decide +kernel))
private def w742_2 : List Int := [-6,-6,-1,-1,-6,-1,-6,1,-6,-1,-1,6]
private theorem k742_2 : ClosedSkeleton12 w742_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_2 28 (by decide +kernel))
private def w742_3 : List Int := [1,-6,-6,1,6,-1,-6,1,-6,-1,-1,6]
private theorem k742_3 : ClosedSkeleton12 w742_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_4 : List Int := [6,-1,-1,6,6,-1,-6,1,-6,-1,-1,6]
private theorem k742_4 : ClosedSkeleton12 w742_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_4 28 (by decide +kernel))
private def w742_5 : List Int := [1,6,1,6,1,1,-6,1,-6,-1,-1,6]
private theorem k742_5 : ClosedSkeleton12 w742_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w742_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w742_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w742_5 28 (by decide +kernel))
private def w742_6 : List Int := [6,1,6,6,1,1,-6,1,-6,-1,-1,6]
private theorem k742_6 : ClosedSkeleton12 w742_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_7 : List Int := [-1,-6,-6,-1,-6,1,-6,1,-6,-1,-1,6]
private theorem k742_7 : ClosedSkeleton12 w742_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_8 : List Int := [1,-6,-6,-1,6,1,-6,1,-6,-1,-1,6]
private theorem k742_8 : ClosedSkeleton12 w742_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_9 : List Int := [-1,-1,-1,-6,1,-6,-6,1,-6,-1,-1,6]
private theorem k742_9 : ClosedSkeleton12 w742_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_10 : List Int := [1,1,1,-6,1,-6,-6,1,-6,-1,-1,6]
private theorem k742_10 : ClosedSkeleton12 w742_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w742_11 : List Int := [-6,1,-6,-6,-6,-6,-6,1,-6,-1,-1,6]
private theorem k742_11 : ClosedSkeleton12 w742_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket742 : List (List Int) := [w742_0,w742_1,w742_2,w742_3,w742_4,w742_5,w742_6,w742_7,w742_8,w742_9,w742_10,w742_11]
private theorem cov742 : dfaShardWords suffix742 6 = bucket742 := by decide +kernel
theorem close742 (v : List Int) (hv : v ∈ dfaShardWords suffix742 6) : ClosedSkeleton12 v := by
  rw [cov742] at hv
  simp only [bucket742,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k742_0
  · exact hv.symm ▸ k742_1
  · exact hv.symm ▸ k742_2
  · exact hv.symm ▸ k742_3
  · exact hv.symm ▸ k742_4
  · exact hv.symm ▸ k742_5
  · exact hv.symm ▸ k742_6
  · exact hv.symm ▸ k742_7
  · exact hv.symm ▸ k742_8
  · exact hv.symm ▸ k742_9
  · exact hv.symm ▸ k742_10
  · exact hv.symm ▸ k742_11
#print axioms close742
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix743 : List Int := [6,1,-6,-1,-1,6]
private def w743_0 : List Int := [-6,-1,-1,-1,-1,-1,6,1,-6,-1,-1,6]
private theorem k743_0 : ClosedSkeleton12 w743_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w743_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w743_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w743_0 28 (by decide +kernel))
private def w743_1 : List Int := [-1,-1,-1,-1,-6,-1,6,1,-6,-1,-1,6]
private theorem k743_1 : ClosedSkeleton12 w743_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w743_2 : List Int := [6,6,6,6,6,1,6,1,-6,-1,-1,6]
private theorem k743_2 : ClosedSkeleton12 w743_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w743_3 : List Int := [-6,-6,1,-6,-1,6,6,1,-6,-1,-1,6]
private theorem k743_3 : ClosedSkeleton12 w743_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w743_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w743_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w743_3 28 (by decide +kernel))
private def w743_4 : List Int := [6,1,-6,1,1,6,6,1,-6,-1,-1,6]
private theorem k743_4 : ClosedSkeleton12 w743_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w743_5 : List Int := [-1,-6,-1,6,6,6,6,1,-6,-1,-1,6]
private theorem k743_5 : ClosedSkeleton12 w743_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket743 : List (List Int) := [w743_0,w743_1,w743_2,w743_3,w743_4,w743_5]
private theorem cov743 : dfaShardWords suffix743 6 = bucket743 := by decide +kernel
theorem close743 (v : List Int) (hv : v ∈ dfaShardWords suffix743 6) : ClosedSkeleton12 v := by
  rw [cov743] at hv
  simp only [bucket743,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k743_0
  · exact hv.symm ▸ k743_1
  · exact hv.symm ▸ k743_2
  · exact hv.symm ▸ k743_3
  · exact hv.symm ▸ k743_4
  · exact hv.symm ▸ k743_5
#print axioms close743
end AK3.Cost13.Batch
