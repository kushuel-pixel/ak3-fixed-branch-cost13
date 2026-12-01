import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix267 : List Int := [-1,6,6,1,1,1]
private def w267_0 : List Int := [6,6,-1,-6,-1,-1,-1,6,6,1,1,1]
private theorem k267_0 : ClosedSkeleton12 w267_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_1 : List Int := [-1,-1,6,-1,-6,-1,-1,6,6,1,1,1]
private theorem k267_1 : ClosedSkeleton12 w267_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_2 : List Int := [1,6,-1,6,6,-1,-1,6,6,1,1,1]
private theorem k267_2 : ClosedSkeleton12 w267_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_3 : List Int := [-1,-6,-6,-1,-1,-6,-1,6,6,1,1,1]
private theorem k267_3 : ClosedSkeleton12 w267_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_3 28 (by decide +kernel))
private def w267_4 : List Int := [-6,1,1,-6,1,-6,-1,6,6,1,1,1]
private theorem k267_4 : ClosedSkeleton12 w267_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_5 : List Int := [1,1,-6,-6,1,-6,-1,6,6,1,1,1]
private theorem k267_5 : ClosedSkeleton12 w267_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_6 : List Int := [-1,6,-1,-1,-6,-6,-1,6,6,1,1,1]
private theorem k267_6 : ClosedSkeleton12 w267_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w267_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w267_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w267_6 28 (by decide +kernel))
private def w267_7 : List Int := [-6,-1,-6,1,-6,-6,-1,6,6,1,1,1]
private theorem k267_7 : ClosedSkeleton12 w267_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_8 : List Int := [-1,-6,-6,-1,-1,6,-1,6,6,1,1,1]
private theorem k267_8 : ClosedSkeleton12 w267_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_9 : List Int := [-6,1,1,-6,1,6,-1,6,6,1,1,1]
private theorem k267_9 : ClosedSkeleton12 w267_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_10 : List Int := [1,1,-6,-6,1,6,-1,6,6,1,1,1]
private theorem k267_10 : ClosedSkeleton12 w267_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_11 : List Int := [-1,6,-1,-1,6,6,-1,6,6,1,1,1]
private theorem k267_11 : ClosedSkeleton12 w267_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w267_12 : List Int := [-6,-1,-6,1,6,6,-1,6,6,1,1,1]
private theorem k267_12 : ClosedSkeleton12 w267_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket267 : List (List Int) := [w267_0,w267_1,w267_2,w267_3,w267_4,w267_5,w267_6,w267_7,w267_8,w267_9,w267_10,w267_11,w267_12]
private theorem cov267 : dfaShardWords suffix267 6 = bucket267 := by decide +kernel
theorem close267 (v : List Int) (hv : v ∈ dfaShardWords suffix267 6) : ClosedSkeleton12 v := by
  rw [cov267] at hv
  simp only [bucket267,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k267_0
  · exact hv.symm ▸ k267_1
  · exact hv.symm ▸ k267_2
  · exact hv.symm ▸ k267_3
  · exact hv.symm ▸ k267_4
  · exact hv.symm ▸ k267_5
  · exact hv.symm ▸ k267_6
  · exact hv.symm ▸ k267_7
  · exact hv.symm ▸ k267_8
  · exact hv.symm ▸ k267_9
  · exact hv.symm ▸ k267_10
  · exact hv.symm ▸ k267_11
  · exact hv.symm ▸ k267_12
#print axioms close267
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix268 : List Int := [1,6,6,1,1,1]
private def w268_0 : List Int := [6,6,-1,-6,1,1,1,6,6,1,1,1]
private theorem k268_0 : ClosedSkeleton12 w268_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_1 : List Int := [1,1,6,1,-6,1,1,6,6,1,1,1]
private theorem k268_1 : ClosedSkeleton12 w268_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_2 : List Int := [-1,6,1,-6,-6,1,1,6,6,1,1,1]
private theorem k268_2 : ClosedSkeleton12 w268_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_3 : List Int := [1,1,6,1,6,1,1,6,6,1,1,1]
private theorem k268_3 : ClosedSkeleton12 w268_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_4 : List Int := [-1,6,1,6,6,1,1,6,6,1,1,1]
private theorem k268_4 : ClosedSkeleton12 w268_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_5 : List Int := [-1,-1,-6,-6,-1,-6,1,6,6,1,1,1]
private theorem k268_5 : ClosedSkeleton12 w268_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w268_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w268_5 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w268_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w268_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_5 28 (by decide +kernel))
private def w268_6 : List Int := [1,-6,-6,1,1,-6,1,6,6,1,1,1]
private theorem k268_6 : ClosedSkeleton12 w268_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w268_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w268_6 28 (by decide +kernel))
private def w268_7 : List Int := [6,-1,-1,6,1,-6,1,6,6,1,1,1]
private theorem k268_7 : ClosedSkeleton12 w268_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_8 : List Int := [-6,1,-6,-1,-6,-6,1,6,6,1,1,1]
private theorem k268_8 : ClosedSkeleton12 w268_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_9 : List Int := [6,1,-6,1,-6,-6,1,6,6,1,1,1]
private theorem k268_9 : ClosedSkeleton12 w268_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_10 : List Int := [-6,-1,-1,-6,-1,6,1,6,6,1,1,1]
private theorem k268_10 : ClosedSkeleton12 w268_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_11 : List Int := [6,-1,-1,-6,1,6,1,6,6,1,1,1]
private theorem k268_11 : ClosedSkeleton12 w268_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_12 : List Int := [1,6,1,1,6,6,1,6,6,1,1,1]
private theorem k268_12 : ClosedSkeleton12 w268_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w268_13 : List Int := [6,1,6,1,6,6,1,6,6,1,1,1]
private theorem k268_13 : ClosedSkeleton12 w268_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket268 : List (List Int) := [w268_0,w268_1,w268_2,w268_3,w268_4,w268_5,w268_6,w268_7,w268_8,w268_9,w268_10,w268_11,w268_12,w268_13]
private theorem cov268 : dfaShardWords suffix268 6 = bucket268 := by decide +kernel
theorem close268 (v : List Int) (hv : v ∈ dfaShardWords suffix268 6) : ClosedSkeleton12 v := by
  rw [cov268] at hv
  simp only [bucket268,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k268_0
  · exact hv.symm ▸ k268_1
  · exact hv.symm ▸ k268_2
  · exact hv.symm ▸ k268_3
  · exact hv.symm ▸ k268_4
  · exact hv.symm ▸ k268_5
  · exact hv.symm ▸ k268_6
  · exact hv.symm ▸ k268_7
  · exact hv.symm ▸ k268_8
  · exact hv.symm ▸ k268_9
  · exact hv.symm ▸ k268_10
  · exact hv.symm ▸ k268_11
  · exact hv.symm ▸ k268_12
  · exact hv.symm ▸ k268_13
#print axioms close268
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix269 : List Int := [6,6,6,1,1,1]
private def w269_0 : List Int := [1,-6,-1,6,-1,-1,6,6,6,1,1,1]
private theorem k269_0 : ClosedSkeleton12 w269_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w269_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_0 28 (by decide +kernel))
private def w269_1 : List Int := [1,-6,1,6,-1,-1,6,6,6,1,1,1]
private theorem k269_1 : ClosedSkeleton12 w269_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_1 28 (by decide +kernel))
private def w269_2 : List Int := [-1,6,6,1,6,-1,6,6,6,1,1,1]
private theorem k269_2 : ClosedSkeleton12 w269_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_3 : List Int := [-1,-6,1,6,1,1,6,6,6,1,1,1]
private theorem k269_3 : ClosedSkeleton12 w269_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w269_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w269_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_3 28 (by decide +kernel))
private def w269_4 : List Int := [-1,-1,-6,-6,-6,1,6,6,6,1,1,1]
private theorem k269_4 : ClosedSkeleton12 w269_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_5 : List Int := [1,6,6,-1,6,1,6,6,6,1,1,1]
private theorem k269_5 : ClosedSkeleton12 w269_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_6 : List Int := [1,6,6,1,6,1,6,6,6,1,1,1]
private theorem k269_6 : ClosedSkeleton12 w269_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_7 : List Int := [-1,-1,6,6,6,1,6,6,6,1,1,1]
private theorem k269_7 : ClosedSkeleton12 w269_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_8 : List Int := [-1,-6,-1,-1,-1,6,6,6,6,1,1,1]
private theorem k269_8 : ClosedSkeleton12 w269_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_9 : List Int := [-1,-1,-1,-6,-1,6,6,6,6,1,1,1]
private theorem k269_9 : ClosedSkeleton12 w269_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w269_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w269_9 28 (by decide +kernel))
private def w269_10 : List Int := [1,1,1,-6,-1,6,6,6,6,1,1,1]
private theorem k269_10 : ClosedSkeleton12 w269_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_11 : List Int := [-1,-6,1,1,1,6,6,6,6,1,1,1]
private theorem k269_11 : ClosedSkeleton12 w269_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w269_12 : List Int := [-6,-1,6,6,6,6,6,6,6,1,1,1]
private theorem k269_12 : ClosedSkeleton12 w269_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket269 : List (List Int) := [w269_0,w269_1,w269_2,w269_3,w269_4,w269_5,w269_6,w269_7,w269_8,w269_9,w269_10,w269_11,w269_12]
private theorem cov269 : dfaShardWords suffix269 6 = bucket269 := by decide +kernel
theorem close269 (v : List Int) (hv : v ∈ dfaShardWords suffix269 6) : ClosedSkeleton12 v := by
  rw [cov269] at hv
  simp only [bucket269,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k269_0
  · exact hv.symm ▸ k269_1
  · exact hv.symm ▸ k269_2
  · exact hv.symm ▸ k269_3
  · exact hv.symm ▸ k269_4
  · exact hv.symm ▸ k269_5
  · exact hv.symm ▸ k269_6
  · exact hv.symm ▸ k269_7
  · exact hv.symm ▸ k269_8
  · exact hv.symm ▸ k269_9
  · exact hv.symm ▸ k269_10
  · exact hv.symm ▸ k269_11
  · exact hv.symm ▸ k269_12
#print axioms close269
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix270 : List Int := [-1,-1,-1,-6,1,1]
private def w270_0 : List Int := [6,1,1,-6,-1,-1,-1,-1,-1,-6,1,1]
private theorem k270_0 : ClosedSkeleton12 w270_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_1 : List Int := [6,1,1,6,-1,-1,-1,-1,-1,-6,1,1]
private theorem k270_1 : ClosedSkeleton12 w270_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_2 : List Int := [1,6,-1,-1,-6,-1,-1,-1,-1,-6,1,1]
private theorem k270_2 : ClosedSkeleton12 w270_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_3 : List Int := [-6,1,-6,1,6,-1,-1,-1,-1,-6,1,1]
private theorem k270_3 : ClosedSkeleton12 w270_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_4 : List Int := [1,1,-6,-1,-1,-6,-1,-1,-1,-6,1,1]
private theorem k270_4 : ClosedSkeleton12 w270_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_5 : List Int := [1,-6,-1,6,-1,6,-1,-1,-1,-6,1,1]
private theorem k270_5 : ClosedSkeleton12 w270_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w270_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 28 (by decide +kernel))
private def w270_6 : List Int := [1,-6,1,6,-1,6,-1,-1,-1,-6,1,1]
private theorem k270_6 : ClosedSkeleton12 w270_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_7 : List Int := [-6,-1,-6,-6,1,6,-1,-1,-1,-6,1,1]
private theorem k270_7 : ClosedSkeleton12 w270_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w270_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w270_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_7 28 (by decide +kernel))
private def w270_8 : List Int := [-1,6,6,1,6,6,-1,-1,-1,-6,1,1]
private theorem k270_8 : ClosedSkeleton12 w270_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket270 : List (List Int) := [w270_0,w270_1,w270_2,w270_3,w270_4,w270_5,w270_6,w270_7,w270_8]
private theorem cov270 : dfaShardWords suffix270 6 = bucket270 := by decide +kernel
theorem close270 (v : List Int) (hv : v ∈ dfaShardWords suffix270 6) : ClosedSkeleton12 v := by
  rw [cov270] at hv
  simp only [bucket270,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k270_0
  · exact hv.symm ▸ k270_1
  · exact hv.symm ▸ k270_2
  · exact hv.symm ▸ k270_3
  · exact hv.symm ▸ k270_4
  · exact hv.symm ▸ k270_5
  · exact hv.symm ▸ k270_6
  · exact hv.symm ▸ k270_7
  · exact hv.symm ▸ k270_8
#print axioms close270
end AK3.Cost13.Batch
