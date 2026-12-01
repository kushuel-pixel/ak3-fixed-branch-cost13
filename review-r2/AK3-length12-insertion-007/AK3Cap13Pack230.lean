import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix924 : List Int := [-1,6,1,1,6,6]
private def w924_0 : List Int := [6,6,-1,6,6,-1,-1,6,1,1,6,6]
private theorem k924_0 : ClosedSkeleton12 w924_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_1 : List Int := [-1,6,6,6,6,-1,-1,6,1,1,6,6]
private theorem k924_1 : ClosedSkeleton12 w924_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w924_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w924_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_1 28 (by decide +kernel))
private def w924_2 : List Int := [1,-6,-1,-6,-1,-6,-1,6,1,1,6,6]
private theorem k924_2 : ClosedSkeleton12 w924_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_3 : List Int := [1,-6,1,-6,-1,-6,-1,6,1,1,6,6]
private theorem k924_3 : ClosedSkeleton12 w924_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_4 : List Int := [-1,-1,6,1,1,-6,-1,6,1,1,6,6]
private theorem k924_4 : ClosedSkeleton12 w924_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w924_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w924_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_4 28 (by decide +kernel))
private def w924_5 : List Int := [6,1,-6,-6,1,-6,-1,6,1,1,6,6]
private theorem k924_5 : ClosedSkeleton12 w924_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_6 : List Int := [-1,-6,-1,-6,-1,6,-1,6,1,1,6,6]
private theorem k924_6 : ClosedSkeleton12 w924_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_7 : List Int := [-6,1,6,6,-1,6,-1,6,1,1,6,6]
private theorem k924_7 : ClosedSkeleton12 w924_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_8 : List Int := [1,6,1,6,1,6,-1,6,1,1,6,6]
private theorem k924_8 : ClosedSkeleton12 w924_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_9 : List Int := [6,1,6,6,1,6,-1,6,1,1,6,6]
private theorem k924_9 : ClosedSkeleton12 w924_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_10 : List Int := [1,-6,-6,-1,6,6,-1,6,1,1,6,6]
private theorem k924_10 : ClosedSkeleton12 w924_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket924 : List (List Int) := [w924_0,w924_1,w924_2,w924_3,w924_4,w924_5,w924_6,w924_7,w924_8,w924_9,w924_10]
private theorem cov924 : dfaShardWords suffix924 6 = bucket924 := by decide +kernel
theorem close924 (v : List Int) (hv : v ∈ dfaShardWords suffix924 6) : ClosedSkeleton12 v := by
  rw [cov924] at hv
  simp only [bucket924,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k924_0
  · exact hv.symm ▸ k924_1
  · exact hv.symm ▸ k924_2
  · exact hv.symm ▸ k924_3
  · exact hv.symm ▸ k924_4
  · exact hv.symm ▸ k924_5
  · exact hv.symm ▸ k924_6
  · exact hv.symm ▸ k924_7
  · exact hv.symm ▸ k924_8
  · exact hv.symm ▸ k924_9
  · exact hv.symm ▸ k924_10
#print axioms close924
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix925 : List Int := [1,6,1,1,6,6]
private def w925_0 : List Int := [-1,-6,-6,1,1,1,1,6,1,1,6,6]
private theorem k925_0 : ClosedSkeleton12 w925_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w925_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_0 28 (by decide +kernel))
private def w925_1 : List Int := [1,6,1,1,-6,1,1,6,1,1,6,6]
private theorem k925_1 : ClosedSkeleton12 w925_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w925_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 28 (by decide +kernel))
private def w925_2 : List Int := [6,1,6,1,-6,1,1,6,1,1,6,6]
private theorem k925_2 : ClosedSkeleton12 w925_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w925_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_2 28 (by decide +kernel))
private def w925_3 : List Int := [-6,1,-6,-1,6,1,1,6,1,1,6,6]
private theorem k925_3 : ClosedSkeleton12 w925_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_4 : List Int := [6,1,-6,1,6,1,1,6,1,1,6,6]
private theorem k925_4 : ClosedSkeleton12 w925_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_5 : List Int := [-6,-1,-1,-1,-1,-6,1,6,1,1,6,6]
private theorem k925_5 : ClosedSkeleton12 w925_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 28 (by decide +kernel))
private def w925_6 : List Int := [-1,-1,-1,-1,-6,-6,1,6,1,1,6,6]
private theorem k925_6 : ClosedSkeleton12 w925_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_7 : List Int := [-1,-6,1,6,-1,6,1,6,1,1,6,6]
private theorem k925_7 : ClosedSkeleton12 w925_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_8 : List Int := [-6,-6,-6,1,1,6,1,6,1,1,6,6]
private theorem k925_8 : ClosedSkeleton12 w925_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_9 : List Int := [6,6,6,1,1,6,1,6,1,1,6,6]
private theorem k925_9 : ClosedSkeleton12 w925_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_10 : List Int := [1,-6,-1,6,1,6,1,6,1,1,6,6]
private theorem k925_10 : ClosedSkeleton12 w925_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_11 : List Int := [1,-6,1,6,1,6,1,6,1,1,6,6]
private theorem k925_11 : ClosedSkeleton12 w925_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_12 : List Int := [6,6,1,1,6,6,1,6,1,1,6,6]
private theorem k925_12 : ClosedSkeleton12 w925_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_13 : List Int := [1,1,6,6,6,6,1,6,1,1,6,6]
private theorem k925_13 : ClosedSkeleton12 w925_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket925 : List (List Int) := [w925_0,w925_1,w925_2,w925_3,w925_4,w925_5,w925_6,w925_7,w925_8,w925_9,w925_10,w925_11,w925_12,w925_13]
private theorem cov925 : dfaShardWords suffix925 6 = bucket925 := by decide +kernel
theorem close925 (v : List Int) (hv : v ∈ dfaShardWords suffix925 6) : ClosedSkeleton12 v := by
  rw [cov925] at hv
  simp only [bucket925,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k925_0
  · exact hv.symm ▸ k925_1
  · exact hv.symm ▸ k925_2
  · exact hv.symm ▸ k925_3
  · exact hv.symm ▸ k925_4
  · exact hv.symm ▸ k925_5
  · exact hv.symm ▸ k925_6
  · exact hv.symm ▸ k925_7
  · exact hv.symm ▸ k925_8
  · exact hv.symm ▸ k925_9
  · exact hv.symm ▸ k925_10
  · exact hv.symm ▸ k925_11
  · exact hv.symm ▸ k925_12
  · exact hv.symm ▸ k925_13
#print axioms close925
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix926 : List Int := [6,6,1,1,6,6]
private def w926_0 : List Int := [6,6,-1,-6,-1,-1,6,6,1,1,6,6]
private theorem k926_0 : ClosedSkeleton12 w926_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_1 : List Int := [-1,-1,6,-1,-6,-1,6,6,1,1,6,6]
private theorem k926_1 : ClosedSkeleton12 w926_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w926_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_1 28 (by decide +kernel))
private def w926_2 : List Int := [1,6,-1,6,6,-1,6,6,1,1,6,6]
private theorem k926_2 : ClosedSkeleton12 w926_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_3 : List Int := [-1,6,1,1,1,1,6,6,1,1,6,6]
private theorem k926_3 : ClosedSkeleton12 w926_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_4 : List Int := [-6,-6,-6,-1,6,1,6,6,1,1,6,6]
private theorem k926_4 : ClosedSkeleton12 w926_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_5 : List Int := [6,6,6,-1,6,1,6,6,1,1,6,6]
private theorem k926_5 : ClosedSkeleton12 w926_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_5 28 (by decide +kernel))
private def w926_6 : List Int := [-1,-6,-6,-1,-1,6,6,6,1,1,6,6]
private theorem k926_6 : ClosedSkeleton12 w926_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_7 : List Int := [-6,1,1,-6,1,6,6,6,1,1,6,6]
private theorem k926_7 : ClosedSkeleton12 w926_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w926_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w926_7 28 (by decide +kernel))
private def w926_8 : List Int := [1,1,-6,-6,1,6,6,6,1,1,6,6]
private theorem k926_8 : ClosedSkeleton12 w926_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_9 : List Int := [-1,6,-1,-1,6,6,6,6,1,1,6,6]
private theorem k926_9 : ClosedSkeleton12 w926_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w926_10 : List Int := [-6,-1,-6,1,6,6,6,6,1,1,6,6]
private theorem k926_10 : ClosedSkeleton12 w926_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket926 : List (List Int) := [w926_0,w926_1,w926_2,w926_3,w926_4,w926_5,w926_6,w926_7,w926_8,w926_9,w926_10]
private theorem cov926 : dfaShardWords suffix926 6 = bucket926 := by decide +kernel
theorem close926 (v : List Int) (hv : v ∈ dfaShardWords suffix926 6) : ClosedSkeleton12 v := by
  rw [cov926] at hv
  simp only [bucket926,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k926_0
  · exact hv.symm ▸ k926_1
  · exact hv.symm ▸ k926_2
  · exact hv.symm ▸ k926_3
  · exact hv.symm ▸ k926_4
  · exact hv.symm ▸ k926_5
  · exact hv.symm ▸ k926_6
  · exact hv.symm ▸ k926_7
  · exact hv.symm ▸ k926_8
  · exact hv.symm ▸ k926_9
  · exact hv.symm ▸ k926_10
#print axioms close926
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix927 : List Int := [-1,-1,-6,1,6,6]
private def w927_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-1,-6,1,6,6]
private theorem k927_0 : ClosedSkeleton12 w927_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_1 : List Int := [1,-6,1,-6,-1,-1,-1,-1,-6,1,6,6]
private theorem k927_1 : ClosedSkeleton12 w927_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_1 28 (by decide +kernel))
private def w927_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-1,-6,1,6,6]
private theorem k927_2 : ClosedSkeleton12 w927_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-1,-6,1,6,6]
private theorem k927_3 : ClosedSkeleton12 w927_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_4 : List Int := [6,6,1,-6,1,-6,-1,-1,-6,1,6,6]
private theorem k927_4 : ClosedSkeleton12 w927_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_5 : List Int := [1,6,1,-6,-6,-6,-1,-1,-6,1,6,6]
private theorem k927_5 : ClosedSkeleton12 w927_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-1,-6,1,6,6]
private theorem k927_6 : ClosedSkeleton12 w927_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_7 : List Int := [-6,-6,-1,6,-1,6,-1,-1,-6,1,6,6]
private theorem k927_7 : ClosedSkeleton12 w927_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_8 : List Int := [6,-1,-6,1,1,6,-1,-1,-6,1,6,6]
private theorem k927_8 : ClosedSkeleton12 w927_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w927_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_8 28 (by decide +kernel))
private def w927_9 : List Int := [6,-1,6,1,1,6,-1,-1,-6,1,6,6]
private theorem k927_9 : ClosedSkeleton12 w927_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w927_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_9 28 (by decide +kernel))
private def w927_10 : List Int := [-1,-1,-1,6,1,6,-1,-1,-6,1,6,6]
private theorem k927_10 : ClosedSkeleton12 w927_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_11 : List Int := [1,1,1,6,1,6,-1,-1,-6,1,6,6]
private theorem k927_11 : ClosedSkeleton12 w927_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_12 : List Int := [1,6,1,6,6,6,-1,-1,-6,1,6,6]
private theorem k927_12 : ClosedSkeleton12 w927_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w927_13 : List Int := [6,1,6,6,6,6,-1,-1,-6,1,6,6]
private theorem k927_13 : ClosedSkeleton12 w927_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w927_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w927_13 28 (by decide +kernel))
def bucket927 : List (List Int) := [w927_0,w927_1,w927_2,w927_3,w927_4,w927_5,w927_6,w927_7,w927_8,w927_9,w927_10,w927_11,w927_12,w927_13]
private theorem cov927 : dfaShardWords suffix927 6 = bucket927 := by decide +kernel
theorem close927 (v : List Int) (hv : v ∈ dfaShardWords suffix927 6) : ClosedSkeleton12 v := by
  rw [cov927] at hv
  simp only [bucket927,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k927_0
  · exact hv.symm ▸ k927_1
  · exact hv.symm ▸ k927_2
  · exact hv.symm ▸ k927_3
  · exact hv.symm ▸ k927_4
  · exact hv.symm ▸ k927_5
  · exact hv.symm ▸ k927_6
  · exact hv.symm ▸ k927_7
  · exact hv.symm ▸ k927_8
  · exact hv.symm ▸ k927_9
  · exact hv.symm ▸ k927_10
  · exact hv.symm ▸ k927_11
  · exact hv.symm ▸ k927_12
  · exact hv.symm ▸ k927_13
#print axioms close927
end AK3.Cost13.Batch
