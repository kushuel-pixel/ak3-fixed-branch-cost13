import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix15 : List Int := [-1,-6,-6,-1,-1,-1]
private def w15_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,-6,-1,-1,-1]
private theorem k15_0 : ClosedSkeleton12 w15_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_1 : List Int := [-6,1,6,6,6,-1,-1,-6,-6,-1,-1,-1]
private theorem k15_1 : ClosedSkeleton12 w15_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_2 : List Int := [-6,1,1,6,1,-6,-1,-6,-6,-1,-1,-1]
private theorem k15_2 : ClosedSkeleton12 w15_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,-6,-1,-1,-1]
private theorem k15_3 : ClosedSkeleton12 w15_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,-6,-1,-1,-1]
private theorem k15_4 : ClosedSkeleton12 w15_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_5 : ClosedSkeleton12 w15_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w15_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w15_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w15_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w15_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w15_5 28 (by decide +kernel))
private def w15_6 : List Int := [-6,-6,1,1,1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_6 : ClosedSkeleton12 w15_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_7 : List Int := [6,1,1,-6,1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_7 : ClosedSkeleton12 w15_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_8 : List Int := [6,1,1,6,1,6,-1,-6,-6,-1,-1,-1]
private theorem k15_8 : ClosedSkeleton12 w15_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w15_9 : List Int := [-6,-1,6,1,6,6,-1,-6,-6,-1,-1,-1]
private theorem k15_9 : ClosedSkeleton12 w15_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket15 : List (List Int) := [w15_0,w15_1,w15_2,w15_3,w15_4,w15_5,w15_6,w15_7,w15_8,w15_9]
private theorem cov15 : dfaShardWords suffix15 6 = bucket15 := by decide +kernel
theorem close15 (v : List Int) (hv : v ∈ dfaShardWords suffix15 6) : ClosedSkeleton12 v := by
  rw [cov15] at hv
  simp only [bucket15,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k15_0
  · exact hv.symm ▸ k15_1
  · exact hv.symm ▸ k15_2
  · exact hv.symm ▸ k15_3
  · exact hv.symm ▸ k15_4
  · exact hv.symm ▸ k15_5
  · exact hv.symm ▸ k15_6
  · exact hv.symm ▸ k15_7
  · exact hv.symm ▸ k15_8
  · exact hv.symm ▸ k15_9
#print axioms close15
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix16 : List Int := [1,-6,-6,-1,-1,-1]
private def w16_0 : List Int := [6,-1,-1,-1,6,1,1,-6,-6,-1,-1,-1]
private theorem k16_0 : ClosedSkeleton12 w16_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w16_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w16_0 28 (by decide +kernel))
private def w16_1 : List Int := [6,1,1,1,6,1,1,-6,-6,-1,-1,-1]
private theorem k16_1 : ClosedSkeleton12 w16_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w16_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w16_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w16_1 28 (by decide +kernel))
private def w16_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,-6,-1,-1,-1]
private theorem k16_2 : ClosedSkeleton12 w16_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,-6,-1,-1,-1]
private theorem k16_3 : ClosedSkeleton12 w16_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,-6,-1,-1,-1]
private theorem k16_4 : ClosedSkeleton12 w16_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_5 : List Int := [6,6,1,-6,-6,-6,1,-6,-6,-1,-1,-1]
private theorem k16_5 : ClosedSkeleton12 w16_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,-6,-1,-1,-1]
private theorem k16_6 : ClosedSkeleton12 w16_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_7 : List Int := [-6,1,6,-1,6,6,1,-6,-6,-1,-1,-1]
private theorem k16_7 : ClosedSkeleton12 w16_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_8 : List Int := [-6,1,6,1,6,6,1,-6,-6,-1,-1,-1]
private theorem k16_8 : ClosedSkeleton12 w16_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w16_9 : List Int := [6,6,1,6,6,6,1,-6,-6,-1,-1,-1]
private theorem k16_9 : ClosedSkeleton12 w16_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket16 : List (List Int) := [w16_0,w16_1,w16_2,w16_3,w16_4,w16_5,w16_6,w16_7,w16_8,w16_9]
private theorem cov16 : dfaShardWords suffix16 6 = bucket16 := by decide +kernel
theorem close16 (v : List Int) (hv : v ∈ dfaShardWords suffix16 6) : ClosedSkeleton12 v := by
  rw [cov16] at hv
  simp only [bucket16,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k16_0
  · exact hv.symm ▸ k16_1
  · exact hv.symm ▸ k16_2
  · exact hv.symm ▸ k16_3
  · exact hv.symm ▸ k16_4
  · exact hv.symm ▸ k16_5
  · exact hv.symm ▸ k16_6
  · exact hv.symm ▸ k16_7
  · exact hv.symm ▸ k16_8
  · exact hv.symm ▸ k16_9
#print axioms close16
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix17 : List Int := [-6,-6,-6,-1,-1,-1]
private def w17_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,-6,-1,-1,-1]
private theorem k17_0 : ClosedSkeleton12 w17_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,-6,-1,-1,-1]
private theorem k17_1 : ClosedSkeleton12 w17_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_2 : List Int := [-1,6,6,1,6,-1,-6,-6,-6,-1,-1,-1]
private theorem k17_2 : ClosedSkeleton12 w17_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w17_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_2 28 (by decide +kernel))
private def w17_3 : List Int := [-1,-6,1,6,1,1,-6,-6,-6,-1,-1,-1]
private theorem k17_3 : ClosedSkeleton12 w17_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_4 : ClosedSkeleton12 w17_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_5 : List Int := [1,6,6,-1,6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_5 : ClosedSkeleton12 w17_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w17_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w17_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w17_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w17_5 28 (by decide +kernel))
private def w17_6 : List Int := [1,6,6,1,6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_6 : ClosedSkeleton12 w17_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_7 : List Int := [-1,-1,6,6,6,1,-6,-6,-6,-1,-1,-1]
private theorem k17_7 : ClosedSkeleton12 w17_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,-6,-1,-1,-1]
private theorem k17_8 : ClosedSkeleton12 w17_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w17_9 : List Int := [-1,6,1,1,1,-6,-6,-6,-6,-1,-1,-1]
private theorem k17_9 : ClosedSkeleton12 w17_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket17 : List (List Int) := [w17_0,w17_1,w17_2,w17_3,w17_4,w17_5,w17_6,w17_7,w17_8,w17_9]
private theorem cov17 : dfaShardWords suffix17 6 = bucket17 := by decide +kernel
theorem close17 (v : List Int) (hv : v ∈ dfaShardWords suffix17 6) : ClosedSkeleton12 v := by
  rw [cov17] at hv
  simp only [bucket17,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k17_0
  · exact hv.symm ▸ k17_1
  · exact hv.symm ▸ k17_2
  · exact hv.symm ▸ k17_3
  · exact hv.symm ▸ k17_4
  · exact hv.symm ▸ k17_5
  · exact hv.symm ▸ k17_6
  · exact hv.symm ▸ k17_7
  · exact hv.symm ▸ k17_8
  · exact hv.symm ▸ k17_9
#print axioms close17
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix18 : List Int := [-1,-1,6,-1,-1,-1]
private def w18_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-1,6,-1,-1,-1]
private theorem k18_0 : ClosedSkeleton12 w18_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-1,6,-1,-1,-1]
private theorem k18_1 : ClosedSkeleton12 w18_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_2 : List Int := [-6,1,6,-1,-1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_2 : ClosedSkeleton12 w18_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_3 : List Int := [6,6,1,6,-1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_3 : ClosedSkeleton12 w18_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_4 : List Int := [-6,1,6,1,1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_4 : ClosedSkeleton12 w18_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_5 : List Int := [6,6,1,6,1,-6,-1,-1,6,-1,-1,-1]
private theorem k18_5 : ClosedSkeleton12 w18_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_5 28 (by decide +kernel))
private def w18_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-1,6,-1,-1,-1]
private theorem k18_6 : ClosedSkeleton12 w18_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_6 28 (by decide +kernel))
private def w18_7 : List Int := [-6,-6,1,-6,-1,6,-1,-1,6,-1,-1,-1]
private theorem k18_7 : ClosedSkeleton12 w18_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_8 : List Int := [6,1,-6,1,1,6,-1,-1,6,-1,-1,-1]
private theorem k18_8 : ClosedSkeleton12 w18_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w18_9 : List Int := [-1,-6,-1,6,6,6,-1,-1,6,-1,-1,-1]
private theorem k18_9 : ClosedSkeleton12 w18_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w18_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w18_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w18_9 28 (by decide +kernel))
def bucket18 : List (List Int) := [w18_0,w18_1,w18_2,w18_3,w18_4,w18_5,w18_6,w18_7,w18_8,w18_9]
private theorem cov18 : dfaShardWords suffix18 6 = bucket18 := by decide +kernel
theorem close18 (v : List Int) (hv : v ∈ dfaShardWords suffix18 6) : ClosedSkeleton12 v := by
  rw [cov18] at hv
  simp only [bucket18,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k18_0
  · exact hv.symm ▸ k18_1
  · exact hv.symm ▸ k18_2
  · exact hv.symm ▸ k18_3
  · exact hv.symm ▸ k18_4
  · exact hv.symm ▸ k18_5
  · exact hv.symm ▸ k18_6
  · exact hv.symm ▸ k18_7
  · exact hv.symm ▸ k18_8
  · exact hv.symm ▸ k18_9
#print axioms close18
end AK3.Cost13.Batch
