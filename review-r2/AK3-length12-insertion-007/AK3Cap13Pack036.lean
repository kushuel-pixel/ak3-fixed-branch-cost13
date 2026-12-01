import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix147 : List Int := [-1,-6,1,-6,-6,-1]
private def w147_0 : List Int := [-1,-1,-1,-1,-1,-1,-1,-6,1,-6,-6,-1]
private theorem k147_0 : ClosedSkeleton12 w147_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w147_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_0 28 (by decide +kernel))
private def w147_1 : List Int := [-6,1,1,6,-1,-1,-1,-6,1,-6,-6,-1]
private theorem k147_1 : ClosedSkeleton12 w147_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_2 : List Int := [6,1,6,-1,-6,-1,-1,-6,1,-6,-6,-1]
private theorem k147_2 : ClosedSkeleton12 w147_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_3 : List Int := [1,-6,-1,-1,6,-1,-1,-6,1,-6,-6,-1]
private theorem k147_3 : ClosedSkeleton12 w147_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_4 : List Int := [1,-6,1,1,6,-1,-1,-6,1,-6,-6,-1]
private theorem k147_4 : ClosedSkeleton12 w147_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w147_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_4 28 (by decide +kernel))
private def w147_5 : List Int := [1,6,1,-6,-1,-6,-1,-6,1,-6,-6,-1]
private theorem k147_5 : ClosedSkeleton12 w147_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_6 : List Int := [6,-1,-6,-6,1,-6,-1,-6,1,-6,-6,-1]
private theorem k147_6 : ClosedSkeleton12 w147_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_7 : List Int := [6,-1,6,6,1,-6,-1,-6,1,-6,-6,-1]
private theorem k147_7 : ClosedSkeleton12 w147_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_8 : List Int := [-1,6,6,1,-6,-6,-1,-6,1,-6,-6,-1]
private theorem k147_8 : ClosedSkeleton12 w147_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_8 28 (by decide +kernel))
private def w147_9 : List Int := [-6,-6,-6,-6,-6,-6,-1,-6,1,-6,-6,-1]
private theorem k147_9 : ClosedSkeleton12 w147_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_9 28 (by decide +kernel))
private def w147_10 : List Int := [1,1,-6,-1,-1,6,-1,-6,1,-6,-6,-1]
private theorem k147_10 : ClosedSkeleton12 w147_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w147_11 : List Int := [6,6,6,6,6,6,-1,-6,1,-6,-6,-1]
private theorem k147_11 : ClosedSkeleton12 w147_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w147_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w147_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w147_11 28 (by decide +kernel))
def bucket147 : List (List Int) := [w147_0,w147_1,w147_2,w147_3,w147_4,w147_5,w147_6,w147_7,w147_8,w147_9,w147_10,w147_11]
private theorem cov147 : dfaShardWords suffix147 6 = bucket147 := by decide +kernel
theorem close147 (v : List Int) (hv : v ∈ dfaShardWords suffix147 6) : ClosedSkeleton12 v := by
  rw [cov147] at hv
  simp only [bucket147,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k147_0
  · exact hv.symm ▸ k147_1
  · exact hv.symm ▸ k147_2
  · exact hv.symm ▸ k147_3
  · exact hv.symm ▸ k147_4
  · exact hv.symm ▸ k147_5
  · exact hv.symm ▸ k147_6
  · exact hv.symm ▸ k147_7
  · exact hv.symm ▸ k147_8
  · exact hv.symm ▸ k147_9
  · exact hv.symm ▸ k147_10
  · exact hv.symm ▸ k147_11
#print axioms close147
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix148 : List Int := [1,-6,1,-6,-6,-1]
private def w148_0 : List Int := [-6,1,1,6,1,1,1,-6,1,-6,-6,-1]
private theorem k148_0 : ClosedSkeleton12 w148_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w148_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_0 28 (by decide +kernel))
private def w148_1 : List Int := [6,-1,-6,1,-6,1,1,-6,1,-6,-6,-1]
private theorem k148_1 : ClosedSkeleton12 w148_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_2 : List Int := [6,-1,6,1,-6,1,1,-6,1,-6,-6,-1]
private theorem k148_2 : ClosedSkeleton12 w148_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_3 : List Int := [-1,-6,-1,-1,6,1,1,-6,1,-6,-6,-1]
private theorem k148_3 : ClosedSkeleton12 w148_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_4 : List Int := [6,1,-6,-6,-1,-6,1,-6,1,-6,-6,-1]
private theorem k148_4 : ClosedSkeleton12 w148_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_5 : List Int := [-1,6,-1,6,1,-6,1,-6,1,-6,-6,-1]
private theorem k148_5 : ClosedSkeleton12 w148_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w148_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w148_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w148_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w148_5 28 (by decide +kernel))
private def w148_6 : List Int := [1,6,6,-1,-6,-6,1,-6,1,-6,-6,-1]
private theorem k148_6 : ClosedSkeleton12 w148_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_7 : List Int := [1,6,6,1,-6,-6,1,-6,1,-6,-6,-1]
private theorem k148_7 : ClosedSkeleton12 w148_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_8 : List Int := [-1,-1,-6,-1,-1,6,1,-6,1,-6,-6,-1]
private theorem k148_8 : ClosedSkeleton12 w148_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w148_9 : List Int := [-1,-1,-6,1,1,6,1,-6,1,-6,-6,-1]
private theorem k148_9 : ClosedSkeleton12 w148_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket148 : List (List Int) := [w148_0,w148_1,w148_2,w148_3,w148_4,w148_5,w148_6,w148_7,w148_8,w148_9]
private theorem cov148 : dfaShardWords suffix148 6 = bucket148 := by decide +kernel
theorem close148 (v : List Int) (hv : v ∈ dfaShardWords suffix148 6) : ClosedSkeleton12 v := by
  rw [cov148] at hv
  simp only [bucket148,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k148_0
  · exact hv.symm ▸ k148_1
  · exact hv.symm ▸ k148_2
  · exact hv.symm ▸ k148_3
  · exact hv.symm ▸ k148_4
  · exact hv.symm ▸ k148_5
  · exact hv.symm ▸ k148_6
  · exact hv.symm ▸ k148_7
  · exact hv.symm ▸ k148_8
  · exact hv.symm ▸ k148_9
#print axioms close148
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix149 : List Int := [-6,-6,1,-6,-6,-1]
private def w149_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,-6,1,-6,-6,-1]
private theorem k149_0 : ClosedSkeleton12 w149_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w149_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w149_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_0 28 (by decide +kernel))
private def w149_1 : List Int := [1,1,6,1,-6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_1 : ClosedSkeleton12 w149_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_2 : List Int := [-1,6,1,-6,-6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_2 : ClosedSkeleton12 w149_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_3 : List Int := [1,1,6,1,6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_3 : ClosedSkeleton12 w149_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w149_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w149_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w149_3 28 (by decide +kernel))
private def w149_4 : List Int := [-1,6,1,6,6,-1,-6,-6,1,-6,-6,-1]
private theorem k149_4 : ClosedSkeleton12 w149_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_5 : List Int := [-6,-1,-6,1,1,1,-6,-6,1,-6,-6,-1]
private theorem k149_5 : ClosedSkeleton12 w149_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_6 : List Int := [-1,-1,6,-1,-6,1,-6,-6,1,-6,-6,-1]
private theorem k149_6 : ClosedSkeleton12 w149_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_7 : List Int := [1,6,-1,6,6,1,-6,-6,1,-6,-6,-1]
private theorem k149_7 : ClosedSkeleton12 w149_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,-6,1,-6,-6,-1]
private theorem k149_8 : ClosedSkeleton12 w149_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w149_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,-6,1,-6,-6,-1]
private theorem k149_9 : ClosedSkeleton12 w149_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket149 : List (List Int) := [w149_0,w149_1,w149_2,w149_3,w149_4,w149_5,w149_6,w149_7,w149_8,w149_9]
private theorem cov149 : dfaShardWords suffix149 6 = bucket149 := by decide +kernel
theorem close149 (v : List Int) (hv : v ∈ dfaShardWords suffix149 6) : ClosedSkeleton12 v := by
  rw [cov149] at hv
  simp only [bucket149,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k149_0
  · exact hv.symm ▸ k149_1
  · exact hv.symm ▸ k149_2
  · exact hv.symm ▸ k149_3
  · exact hv.symm ▸ k149_4
  · exact hv.symm ▸ k149_5
  · exact hv.symm ▸ k149_6
  · exact hv.symm ▸ k149_7
  · exact hv.symm ▸ k149_8
  · exact hv.symm ▸ k149_9
#print axioms close149
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix150 : List Int := [-1,6,1,-6,-6,-1]
private def w150_0 : List Int := [-6,1,1,-6,-1,-1,-1,6,1,-6,-6,-1]
private theorem k150_0 : ClosedSkeleton12 w150_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_1 : List Int := [1,1,-6,-6,-1,-1,-1,6,1,-6,-6,-1]
private theorem k150_1 : ClosedSkeleton12 w150_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_2 : List Int := [1,6,1,1,-6,-1,-1,6,1,-6,-6,-1]
private theorem k150_2 : ClosedSkeleton12 w150_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_3 : List Int := [6,1,6,1,-6,-1,-1,6,1,-6,-6,-1]
private theorem k150_3 : ClosedSkeleton12 w150_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_4 : List Int := [-6,1,-6,-1,6,-1,-1,6,1,-6,-6,-1]
private theorem k150_4 : ClosedSkeleton12 w150_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_5 : List Int := [6,1,-6,1,6,-1,-1,6,1,-6,-6,-1]
private theorem k150_5 : ClosedSkeleton12 w150_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_6 : List Int := [1,1,6,-1,-1,-6,-1,6,1,-6,-6,-1]
private theorem k150_6 : ClosedSkeleton12 w150_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_7 : List Int := [1,6,-1,-6,-1,-6,-1,6,1,-6,-6,-1]
private theorem k150_7 : ClosedSkeleton12 w150_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_7 28 (by decide +kernel))
private def w150_8 : List Int := [-6,-1,6,6,1,-6,-1,6,1,-6,-6,-1]
private theorem k150_8 : ClosedSkeleton12 w150_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_9 : List Int := [-1,-6,-6,1,-6,-6,-1,6,1,-6,-6,-1]
private theorem k150_9 : ClosedSkeleton12 w150_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w150_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_9 28 (by decide +kernel))
private def w150_10 : List Int := [1,1,6,-1,-1,6,-1,6,1,-6,-6,-1]
private theorem k150_10 : ClosedSkeleton12 w150_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_11 : List Int := [1,6,-1,-6,-1,6,-1,6,1,-6,-6,-1]
private theorem k150_11 : ClosedSkeleton12 w150_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w150_12 : List Int := [-6,-1,6,6,1,6,-1,6,1,-6,-6,-1]
private theorem k150_12 : ClosedSkeleton12 w150_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w150_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w150_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w150_12 28 (by decide +kernel))
private def w150_13 : List Int := [-1,-6,-6,1,6,6,-1,6,1,-6,-6,-1]
private theorem k150_13 : ClosedSkeleton12 w150_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket150 : List (List Int) := [w150_0,w150_1,w150_2,w150_3,w150_4,w150_5,w150_6,w150_7,w150_8,w150_9,w150_10,w150_11,w150_12,w150_13]
private theorem cov150 : dfaShardWords suffix150 6 = bucket150 := by decide +kernel
theorem close150 (v : List Int) (hv : v ∈ dfaShardWords suffix150 6) : ClosedSkeleton12 v := by
  rw [cov150] at hv
  simp only [bucket150,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k150_0
  · exact hv.symm ▸ k150_1
  · exact hv.symm ▸ k150_2
  · exact hv.symm ▸ k150_3
  · exact hv.symm ▸ k150_4
  · exact hv.symm ▸ k150_5
  · exact hv.symm ▸ k150_6
  · exact hv.symm ▸ k150_7
  · exact hv.symm ▸ k150_8
  · exact hv.symm ▸ k150_9
  · exact hv.symm ▸ k150_10
  · exact hv.symm ▸ k150_11
  · exact hv.symm ▸ k150_12
  · exact hv.symm ▸ k150_13
#print axioms close150
end AK3.Cost13.Batch
