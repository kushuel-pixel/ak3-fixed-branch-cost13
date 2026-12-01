import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix920 : List Int := [6,1,1,1,6,6]
private def w920_0 : List Int := [1,-6,-1,6,-1,-1,6,1,1,1,6,6]
private theorem k920_0 : ClosedSkeleton12 w920_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_1 : List Int := [1,-6,1,6,-1,-1,6,1,1,1,6,6]
private theorem k920_1 : ClosedSkeleton12 w920_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_2 : List Int := [-1,6,6,1,6,-1,6,1,1,1,6,6]
private theorem k920_2 : ClosedSkeleton12 w920_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_3 : List Int := [-1,-6,1,6,1,1,6,1,1,1,6,6]
private theorem k920_3 : ClosedSkeleton12 w920_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_4 : List Int := [-1,-1,-6,-6,-6,1,6,1,1,1,6,6]
private theorem k920_4 : ClosedSkeleton12 w920_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_4 28 (by decide +kernel))
private def w920_5 : List Int := [1,6,6,-1,6,1,6,1,1,1,6,6]
private theorem k920_5 : ClosedSkeleton12 w920_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_6 : List Int := [1,6,6,1,6,1,6,1,1,1,6,6]
private theorem k920_6 : ClosedSkeleton12 w920_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w920_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_6 28 (by decide +kernel))
private def w920_7 : List Int := [-1,-1,6,6,6,1,6,1,1,1,6,6]
private theorem k920_7 : ClosedSkeleton12 w920_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_8 : List Int := [-1,-6,-1,-1,-1,6,6,1,1,1,6,6]
private theorem k920_8 : ClosedSkeleton12 w920_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_9 : List Int := [-1,-1,-1,-6,-1,6,6,1,1,1,6,6]
private theorem k920_9 : ClosedSkeleton12 w920_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_10 : List Int := [1,1,1,-6,-1,6,6,1,1,1,6,6]
private theorem k920_10 : ClosedSkeleton12 w920_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_11 : List Int := [-1,-6,1,1,1,6,6,1,1,1,6,6]
private theorem k920_11 : ClosedSkeleton12 w920_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w920_12 : List Int := [-6,-1,6,6,6,6,6,1,1,1,6,6]
private theorem k920_12 : ClosedSkeleton12 w920_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w920_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w920_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w920_12 28 (by decide +kernel))
def bucket920 : List (List Int) := [w920_0,w920_1,w920_2,w920_3,w920_4,w920_5,w920_6,w920_7,w920_8,w920_9,w920_10,w920_11,w920_12]
private theorem cov920 : dfaShardWords suffix920 6 = bucket920 := by decide +kernel
theorem close920 (v : List Int) (hv : v ∈ dfaShardWords suffix920 6) : ClosedSkeleton12 v := by
  rw [cov920] at hv
  simp only [bucket920,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k920_0
  · exact hv.symm ▸ k920_1
  · exact hv.symm ▸ k920_2
  · exact hv.symm ▸ k920_3
  · exact hv.symm ▸ k920_4
  · exact hv.symm ▸ k920_5
  · exact hv.symm ▸ k920_6
  · exact hv.symm ▸ k920_7
  · exact hv.symm ▸ k920_8
  · exact hv.symm ▸ k920_9
  · exact hv.symm ▸ k920_10
  · exact hv.symm ▸ k920_11
  · exact hv.symm ▸ k920_12
#print axioms close920
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix921 : List Int := [-1,-6,1,1,6,6]
private def w921_0 : List Int := [6,6,-1,6,6,-1,-1,-6,1,1,6,6]
private theorem k921_0 : ClosedSkeleton12 w921_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w921_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w921_0 28 (by decide +kernel))
private def w921_1 : List Int := [-1,6,6,6,6,-1,-1,-6,1,1,6,6]
private theorem k921_1 : ClosedSkeleton12 w921_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w921_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w921_1 28 (by decide +kernel))
private def w921_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-6,1,1,6,6]
private theorem k921_2 : ClosedSkeleton12 w921_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_3 : List Int := [1,-6,1,-6,-1,-6,-1,-6,1,1,6,6]
private theorem k921_3 : ClosedSkeleton12 w921_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_4 : List Int := [-1,-1,6,1,1,-6,-1,-6,1,1,6,6]
private theorem k921_4 : ClosedSkeleton12 w921_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_5 : List Int := [6,1,-6,-6,1,-6,-1,-6,1,1,6,6]
private theorem k921_5 : ClosedSkeleton12 w921_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-6,1,1,6,6]
private theorem k921_6 : ClosedSkeleton12 w921_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_7 : List Int := [-6,1,6,6,-1,6,-1,-6,1,1,6,6]
private theorem k921_7 : ClosedSkeleton12 w921_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_8 : List Int := [1,6,1,6,1,6,-1,-6,1,1,6,6]
private theorem k921_8 : ClosedSkeleton12 w921_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_9 : List Int := [6,1,6,6,1,6,-1,-6,1,1,6,6]
private theorem k921_9 : ClosedSkeleton12 w921_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w921_10 : List Int := [1,-6,-6,-1,6,6,-1,-6,1,1,6,6]
private theorem k921_10 : ClosedSkeleton12 w921_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket921 : List (List Int) := [w921_0,w921_1,w921_2,w921_3,w921_4,w921_5,w921_6,w921_7,w921_8,w921_9,w921_10]
private theorem cov921 : dfaShardWords suffix921 6 = bucket921 := by decide +kernel
theorem close921 (v : List Int) (hv : v ∈ dfaShardWords suffix921 6) : ClosedSkeleton12 v := by
  rw [cov921] at hv
  simp only [bucket921,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k921_0
  · exact hv.symm ▸ k921_1
  · exact hv.symm ▸ k921_2
  · exact hv.symm ▸ k921_3
  · exact hv.symm ▸ k921_4
  · exact hv.symm ▸ k921_5
  · exact hv.symm ▸ k921_6
  · exact hv.symm ▸ k921_7
  · exact hv.symm ▸ k921_8
  · exact hv.symm ▸ k921_9
  · exact hv.symm ▸ k921_10
#print axioms close921
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix922 : List Int := [1,-6,1,1,6,6]
private def w922_0 : List Int := [-1,-6,-6,1,1,1,1,-6,1,1,6,6]
private theorem k922_0 : ClosedSkeleton12 w922_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_1 : List Int := [1,6,1,1,-6,1,1,-6,1,1,6,6]
private theorem k922_1 : ClosedSkeleton12 w922_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_2 : List Int := [6,1,6,1,-6,1,1,-6,1,1,6,6]
private theorem k922_2 : ClosedSkeleton12 w922_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_3 : List Int := [-6,1,-6,-1,6,1,1,-6,1,1,6,6]
private theorem k922_3 : ClosedSkeleton12 w922_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w922_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w922_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_3 28 (by decide +kernel))
private def w922_4 : List Int := [6,1,-6,1,6,1,1,-6,1,1,6,6]
private theorem k922_4 : ClosedSkeleton12 w922_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_5 : List Int := [-6,-1,-1,-1,-1,-6,1,-6,1,1,6,6]
private theorem k922_5 : ClosedSkeleton12 w922_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_6 : List Int := [-1,-1,-1,-1,-6,-6,1,-6,1,1,6,6]
private theorem k922_6 : ClosedSkeleton12 w922_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_7 : List Int := [-1,-6,1,6,-1,6,1,-6,1,1,6,6]
private theorem k922_7 : ClosedSkeleton12 w922_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_8 : List Int := [-6,-6,-6,1,1,6,1,-6,1,1,6,6]
private theorem k922_8 : ClosedSkeleton12 w922_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w922_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_8 28 (by decide +kernel))
private def w922_9 : List Int := [6,6,6,1,1,6,1,-6,1,1,6,6]
private theorem k922_9 : ClosedSkeleton12 w922_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_10 : List Int := [1,-6,-1,6,1,6,1,-6,1,1,6,6]
private theorem k922_10 : ClosedSkeleton12 w922_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w922_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w922_10 28 (by decide +kernel))
private def w922_11 : List Int := [1,-6,1,6,1,6,1,-6,1,1,6,6]
private theorem k922_11 : ClosedSkeleton12 w922_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_12 : List Int := [6,6,1,1,6,6,1,-6,1,1,6,6]
private theorem k922_12 : ClosedSkeleton12 w922_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w922_13 : List Int := [1,1,6,6,6,6,1,-6,1,1,6,6]
private theorem k922_13 : ClosedSkeleton12 w922_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket922 : List (List Int) := [w922_0,w922_1,w922_2,w922_3,w922_4,w922_5,w922_6,w922_7,w922_8,w922_9,w922_10,w922_11,w922_12,w922_13]
private theorem cov922 : dfaShardWords suffix922 6 = bucket922 := by decide +kernel
theorem close922 (v : List Int) (hv : v ∈ dfaShardWords suffix922 6) : ClosedSkeleton12 v := by
  rw [cov922] at hv
  simp only [bucket922,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k922_0
  · exact hv.symm ▸ k922_1
  · exact hv.symm ▸ k922_2
  · exact hv.symm ▸ k922_3
  · exact hv.symm ▸ k922_4
  · exact hv.symm ▸ k922_5
  · exact hv.symm ▸ k922_6
  · exact hv.symm ▸ k922_7
  · exact hv.symm ▸ k922_8
  · exact hv.symm ▸ k922_9
  · exact hv.symm ▸ k922_10
  · exact hv.symm ▸ k922_11
  · exact hv.symm ▸ k922_12
  · exact hv.symm ▸ k922_13
#print axioms close922
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix923 : List Int := [-6,-6,1,1,6,6]
private def w923_0 : List Int := [6,6,-1,-6,-1,-1,-6,-6,1,1,6,6]
private theorem k923_0 : ClosedSkeleton12 w923_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-6,1,1,6,6]
private theorem k923_1 : ClosedSkeleton12 w923_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_2 : List Int := [1,6,-1,6,6,-1,-6,-6,1,1,6,6]
private theorem k923_2 : ClosedSkeleton12 w923_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_2 28 (by decide +kernel))
private def w923_3 : List Int := [-1,6,1,1,1,1,-6,-6,1,1,6,6]
private theorem k923_3 : ClosedSkeleton12 w923_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_3 28 (by decide +kernel))
private def w923_4 : List Int := [-6,-6,-6,-1,6,1,-6,-6,1,1,6,6]
private theorem k923_4 : ClosedSkeleton12 w923_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w923_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w923_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w923_4 28 (by decide +kernel))
private def w923_5 : List Int := [6,6,6,-1,6,1,-6,-6,1,1,6,6]
private theorem k923_5 : ClosedSkeleton12 w923_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-6,1,1,6,6]
private theorem k923_6 : ClosedSkeleton12 w923_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_7 : List Int := [-6,1,1,-6,1,-6,-6,-6,1,1,6,6]
private theorem k923_7 : ClosedSkeleton12 w923_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_8 : List Int := [1,1,-6,-6,1,-6,-6,-6,1,1,6,6]
private theorem k923_8 : ClosedSkeleton12 w923_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-6,1,1,6,6]
private theorem k923_9 : ClosedSkeleton12 w923_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w923_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-6,1,1,6,6]
private theorem k923_10 : ClosedSkeleton12 w923_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket923 : List (List Int) := [w923_0,w923_1,w923_2,w923_3,w923_4,w923_5,w923_6,w923_7,w923_8,w923_9,w923_10]
private theorem cov923 : dfaShardWords suffix923 6 = bucket923 := by decide +kernel
theorem close923 (v : List Int) (hv : v ∈ dfaShardWords suffix923 6) : ClosedSkeleton12 v := by
  rw [cov923] at hv
  simp only [bucket923,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k923_0
  · exact hv.symm ▸ k923_1
  · exact hv.symm ▸ k923_2
  · exact hv.symm ▸ k923_3
  · exact hv.symm ▸ k923_4
  · exact hv.symm ▸ k923_5
  · exact hv.symm ▸ k923_6
  · exact hv.symm ▸ k923_7
  · exact hv.symm ▸ k923_8
  · exact hv.symm ▸ k923_9
  · exact hv.symm ▸ k923_10
#print axioms close923
end AK3.Cost13.Batch
