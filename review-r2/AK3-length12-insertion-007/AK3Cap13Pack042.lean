import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix171 : List Int := [-1,-1,-6,-1,6,-1]
private def w171_0 : List Int := [-6,-1,-1,6,-1,-1,-1,-1,-6,-1,6,-1]
private theorem k171_0 : ClosedSkeleton12 w171_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_1 : List Int := [6,1,-6,-1,-6,-1,-1,-1,-6,-1,6,-1]
private theorem k171_1 : ClosedSkeleton12 w171_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_2 : List Int := [6,6,1,-6,-6,-1,-1,-1,-6,-1,6,-1]
private theorem k171_2 : ClosedSkeleton12 w171_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_3 : List Int := [-1,-6,1,1,6,-1,-1,-1,-6,-1,6,-1]
private theorem k171_3 : ClosedSkeleton12 w171_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_4 : List Int := [1,6,1,6,-1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_4 : ClosedSkeleton12 w171_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_5 : List Int := [6,1,6,6,-1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_5 : ClosedSkeleton12 w171_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_6 : List Int := [-1,6,-1,-6,1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_6 : ClosedSkeleton12 w171_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_7 : List Int := [1,6,-1,6,1,-6,-1,-1,-6,-1,6,-1]
private theorem k171_7 : ClosedSkeleton12 w171_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_8 : List Int := [6,6,-1,-1,-6,-6,-1,-1,-6,-1,6,-1]
private theorem k171_8 : ClosedSkeleton12 w171_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_9 : List Int := [-1,6,6,-1,-6,-6,-1,-1,-6,-1,6,-1]
private theorem k171_9 : ClosedSkeleton12 w171_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w171_10 : List Int := [-6,1,1,1,1,6,-1,-1,-6,-1,6,-1]
private theorem k171_10 : ClosedSkeleton12 w171_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w171_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w171_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w171_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w171_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w171_10 28 (by decide +kernel))
private def w171_11 : List Int := [1,1,-6,1,1,6,-1,-1,-6,-1,6,-1]
private theorem k171_11 : ClosedSkeleton12 w171_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket171 : List (List Int) := [w171_0,w171_1,w171_2,w171_3,w171_4,w171_5,w171_6,w171_7,w171_8,w171_9,w171_10,w171_11]
private theorem cov171 : dfaShardWords suffix171 6 = bucket171 := by decide +kernel
theorem close171 (v : List Int) (hv : v ∈ dfaShardWords suffix171 6) : ClosedSkeleton12 v := by
  rw [cov171] at hv
  simp only [bucket171,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k171_0
  · exact hv.symm ▸ k171_1
  · exact hv.symm ▸ k171_2
  · exact hv.symm ▸ k171_3
  · exact hv.symm ▸ k171_4
  · exact hv.symm ▸ k171_5
  · exact hv.symm ▸ k171_6
  · exact hv.symm ▸ k171_7
  · exact hv.symm ▸ k171_8
  · exact hv.symm ▸ k171_9
  · exact hv.symm ▸ k171_10
  · exact hv.symm ▸ k171_11
#print axioms close171
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix172 : List Int := [-6,-1,-6,-1,6,-1]
private def w172_0 : List Int := [-6,1,-6,-1,-1,-1,-6,-1,-6,-1,6,-1]
private theorem k172_0 : ClosedSkeleton12 w172_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w172_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_0 28 (by decide +kernel))
private def w172_1 : List Int := [1,6,1,-6,-6,-1,-6,-1,-6,-1,6,-1]
private theorem k172_1 : ClosedSkeleton12 w172_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w172_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_1 28 (by decide +kernel))
private def w172_2 : List Int := [-1,-1,6,1,6,-1,-6,-1,-6,-1,6,-1]
private theorem k172_2 : ClosedSkeleton12 w172_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_3 : List Int := [-6,1,-6,1,1,1,-6,-1,-6,-1,6,-1]
private theorem k172_3 : ClosedSkeleton12 w172_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w172_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_3 28 (by decide +kernel))
private def w172_4 : List Int := [-6,-6,1,-6,1,1,-6,-1,-6,-1,6,-1]
private theorem k172_4 : ClosedSkeleton12 w172_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_5 : List Int := [1,1,6,-1,-6,1,-6,-1,-6,-1,6,-1]
private theorem k172_5 : ClosedSkeleton12 w172_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_6 : List Int := [1,6,-1,-6,-6,1,-6,-1,-6,-1,6,-1]
private theorem k172_6 : ClosedSkeleton12 w172_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_7 : List Int := [-1,-1,6,-1,6,1,-6,-1,-6,-1,6,-1]
private theorem k172_7 : ClosedSkeleton12 w172_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_8 : List Int := [-1,6,-1,6,6,1,-6,-1,-6,-1,6,-1]
private theorem k172_8 : ClosedSkeleton12 w172_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_8 28 (by decide +kernel))
private def w172_9 : List Int := [1,1,6,6,-1,-6,-6,-1,-6,-1,6,-1]
private theorem k172_9 : ClosedSkeleton12 w172_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_10 : List Int := [-1,6,6,1,1,-6,-6,-1,-6,-1,6,-1]
private theorem k172_10 : ClosedSkeleton12 w172_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_11 : List Int := [-6,-6,-6,-6,1,-6,-6,-1,-6,-1,6,-1]
private theorem k172_11 : ClosedSkeleton12 w172_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w172_12 : List Int := [-6,1,6,-1,-6,-6,-6,-1,-6,-1,6,-1]
private theorem k172_12 : ClosedSkeleton12 w172_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w172_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w172_12 28 (by decide +kernel))
private def w172_13 : List Int := [-6,1,6,1,-6,-6,-6,-1,-6,-1,6,-1]
private theorem k172_13 : ClosedSkeleton12 w172_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket172 : List (List Int) := [w172_0,w172_1,w172_2,w172_3,w172_4,w172_5,w172_6,w172_7,w172_8,w172_9,w172_10,w172_11,w172_12,w172_13]
private theorem cov172 : dfaShardWords suffix172 6 = bucket172 := by decide +kernel
theorem close172 (v : List Int) (hv : v ∈ dfaShardWords suffix172 6) : ClosedSkeleton12 v := by
  rw [cov172] at hv
  simp only [bucket172,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k172_0
  · exact hv.symm ▸ k172_1
  · exact hv.symm ▸ k172_2
  · exact hv.symm ▸ k172_3
  · exact hv.symm ▸ k172_4
  · exact hv.symm ▸ k172_5
  · exact hv.symm ▸ k172_6
  · exact hv.symm ▸ k172_7
  · exact hv.symm ▸ k172_8
  · exact hv.symm ▸ k172_9
  · exact hv.symm ▸ k172_10
  · exact hv.symm ▸ k172_11
  · exact hv.symm ▸ k172_12
  · exact hv.symm ▸ k172_13
#print axioms close172
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix173 : List Int := [6,-1,-6,-1,6,-1]
private def w173_0 : List Int := [-1,-6,-1,-1,-1,-1,6,-1,-6,-1,6,-1]
private theorem k173_0 : ClosedSkeleton12 w173_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_1 : List Int := [-1,-1,-1,-6,-1,-1,6,-1,-6,-1,6,-1]
private theorem k173_1 : ClosedSkeleton12 w173_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_1 28 (by decide +kernel))
private def w173_2 : List Int := [1,1,1,-6,-1,-1,6,-1,-6,-1,6,-1]
private theorem k173_2 : ClosedSkeleton12 w173_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_2 28 (by decide +kernel))
private def w173_3 : List Int := [-6,-6,-6,-1,-6,-1,6,-1,-6,-1,6,-1]
private theorem k173_3 : ClosedSkeleton12 w173_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_3 28 (by decide +kernel))
private def w173_4 : List Int := [6,6,6,-1,-6,-1,6,-1,-6,-1,6,-1]
private theorem k173_4 : ClosedSkeleton12 w173_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_4 28 (by decide +kernel))
private def w173_5 : List Int := [-6,-1,-6,-6,-6,-1,6,-1,-6,-1,6,-1]
private theorem k173_5 : ClosedSkeleton12 w173_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_6 : List Int := [-6,-1,6,6,6,-1,6,-1,-6,-1,6,-1]
private theorem k173_6 : ClosedSkeleton12 w173_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_7 : List Int := [6,-1,-1,-1,6,1,6,-1,-6,-1,6,-1]
private theorem k173_7 : ClosedSkeleton12 w173_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_8 : List Int := [6,1,1,1,6,1,6,-1,-6,-1,6,-1]
private theorem k173_8 : ClosedSkeleton12 w173_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_8 28 (by decide +kernel))
private def w173_9 : List Int := [6,-1,-1,-6,-1,6,6,-1,-6,-1,6,-1]
private theorem k173_9 : ClosedSkeleton12 w173_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_10 : List Int := [-6,1,6,-1,6,6,6,-1,-6,-1,6,-1]
private theorem k173_10 : ClosedSkeleton12 w173_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w173_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w173_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w173_10 28 (by decide +kernel))
private def w173_11 : List Int := [-6,1,6,1,6,6,6,-1,-6,-1,6,-1]
private theorem k173_11 : ClosedSkeleton12 w173_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w173_12 : List Int := [6,6,1,6,6,6,6,-1,-6,-1,6,-1]
private theorem k173_12 : ClosedSkeleton12 w173_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket173 : List (List Int) := [w173_0,w173_1,w173_2,w173_3,w173_4,w173_5,w173_6,w173_7,w173_8,w173_9,w173_10,w173_11,w173_12]
private theorem cov173 : dfaShardWords suffix173 6 = bucket173 := by decide +kernel
theorem close173 (v : List Int) (hv : v ∈ dfaShardWords suffix173 6) : ClosedSkeleton12 v := by
  rw [cov173] at hv
  simp only [bucket173,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k173_0
  · exact hv.symm ▸ k173_1
  · exact hv.symm ▸ k173_2
  · exact hv.symm ▸ k173_3
  · exact hv.symm ▸ k173_4
  · exact hv.symm ▸ k173_5
  · exact hv.symm ▸ k173_6
  · exact hv.symm ▸ k173_7
  · exact hv.symm ▸ k173_8
  · exact hv.symm ▸ k173_9
  · exact hv.symm ▸ k173_10
  · exact hv.symm ▸ k173_11
  · exact hv.symm ▸ k173_12
#print axioms close173
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix174 : List Int := [1,1,-6,-1,6,-1]
private def w174_0 : List Int := [-6,-1,-1,6,1,1,1,1,-6,-1,6,-1]
private theorem k174_0 : ClosedSkeleton12 w174_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_1 : List Int := [6,1,-6,-1,-6,1,1,1,-6,-1,6,-1]
private theorem k174_1 : ClosedSkeleton12 w174_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_2 : List Int := [6,6,1,-6,-6,1,1,1,-6,-1,6,-1]
private theorem k174_2 : ClosedSkeleton12 w174_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_3 : List Int := [-1,-6,1,1,6,1,1,1,-6,-1,6,-1]
private theorem k174_3 : ClosedSkeleton12 w174_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_4 : List Int := [1,6,1,6,-1,-6,1,1,-6,-1,6,-1]
private theorem k174_4 : ClosedSkeleton12 w174_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_5 : List Int := [6,1,6,6,-1,-6,1,1,-6,-1,6,-1]
private theorem k174_5 : ClosedSkeleton12 w174_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_6 : List Int := [-1,6,-1,-6,1,-6,1,1,-6,-1,6,-1]
private theorem k174_6 : ClosedSkeleton12 w174_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_7 : List Int := [1,6,-1,6,1,-6,1,1,-6,-1,6,-1]
private theorem k174_7 : ClosedSkeleton12 w174_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_8 : List Int := [6,6,-1,-1,-6,-6,1,1,-6,-1,6,-1]
private theorem k174_8 : ClosedSkeleton12 w174_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_9 : List Int := [-1,6,6,-1,-6,-6,1,1,-6,-1,6,-1]
private theorem k174_9 : ClosedSkeleton12 w174_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w174_10 : List Int := [-6,1,1,1,1,6,1,1,-6,-1,6,-1]
private theorem k174_10 : ClosedSkeleton12 w174_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w174_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w174_10 28 (by decide +kernel))
private def w174_11 : List Int := [1,1,-6,1,1,6,1,1,-6,-1,6,-1]
private theorem k174_11 : ClosedSkeleton12 w174_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket174 : List (List Int) := [w174_0,w174_1,w174_2,w174_3,w174_4,w174_5,w174_6,w174_7,w174_8,w174_9,w174_10,w174_11]
private theorem cov174 : dfaShardWords suffix174 6 = bucket174 := by decide +kernel
theorem close174 (v : List Int) (hv : v ∈ dfaShardWords suffix174 6) : ClosedSkeleton12 v := by
  rw [cov174] at hv
  simp only [bucket174,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k174_0
  · exact hv.symm ▸ k174_1
  · exact hv.symm ▸ k174_2
  · exact hv.symm ▸ k174_3
  · exact hv.symm ▸ k174_4
  · exact hv.symm ▸ k174_5
  · exact hv.symm ▸ k174_6
  · exact hv.symm ▸ k174_7
  · exact hv.symm ▸ k174_8
  · exact hv.symm ▸ k174_9
  · exact hv.symm ▸ k174_10
  · exact hv.symm ▸ k174_11
#print axioms close174
end AK3.Cost13.Batch
