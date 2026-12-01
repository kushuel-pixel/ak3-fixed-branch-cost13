import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix423 : List Int := [-1,-1,6,-1,6,1]
private def w423_0 : List Int := [6,-1,-1,6,-1,-1,-1,-1,6,-1,6,1]
private theorem k423_0 : ClosedSkeleton12 w423_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_1 : List Int := [1,-6,-1,-1,-6,-1,-1,-1,6,-1,6,1]
private theorem k423_1 : ClosedSkeleton12 w423_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_2 : List Int := [1,-6,1,1,-6,-1,-1,-1,6,-1,6,1]
private theorem k423_2 : ClosedSkeleton12 w423_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_2 28 (by decide +kernel))
private def w423_3 : List Int := [-6,-1,6,-1,6,-1,-1,-1,6,-1,6,1]
private theorem k423_3 : ClosedSkeleton12 w423_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_4 : List Int := [1,6,6,6,6,-1,-1,-1,6,-1,6,1]
private theorem k423_4 : ClosedSkeleton12 w423_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_4 28 (by decide +kernel))
private def w423_5 : List Int := [-1,-6,-1,-6,-1,-6,-1,-1,6,-1,6,1]
private theorem k423_5 : ClosedSkeleton12 w423_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_5 28 (by decide +kernel))
private def w423_6 : List Int := [-6,1,6,6,-1,-6,-1,-1,6,-1,6,1]
private theorem k423_6 : ClosedSkeleton12 w423_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_7 : List Int := [1,6,1,6,1,-6,-1,-1,6,-1,6,1]
private theorem k423_7 : ClosedSkeleton12 w423_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_7 28 (by decide +kernel))
private def w423_8 : List Int := [6,1,6,6,1,-6,-1,-1,6,-1,6,1]
private theorem k423_8 : ClosedSkeleton12 w423_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_9 : List Int := [-1,-6,-6,-1,-6,-6,-1,-1,6,-1,6,1]
private theorem k423_9 : ClosedSkeleton12 w423_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_9 28 (by decide +kernel))
private def w423_10 : List Int := [-6,-1,6,6,-1,6,-1,-1,6,-1,6,1]
private theorem k423_10 : ClosedSkeleton12 w423_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_10 28 (by decide +kernel))
private def w423_11 : List Int := [1,1,6,1,1,6,-1,-1,6,-1,6,1]
private theorem k423_11 : ClosedSkeleton12 w423_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_12 : List Int := [-1,6,1,-6,1,6,-1,-1,6,-1,6,1]
private theorem k423_12 : ClosedSkeleton12 w423_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w423_13 : List Int := [-1,6,1,6,1,6,-1,-1,6,-1,6,1]
private theorem k423_13 : ClosedSkeleton12 w423_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w423_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w423_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w423_13 28 (by decide +kernel))
def bucket423 : List (List Int) := [w423_0,w423_1,w423_2,w423_3,w423_4,w423_5,w423_6,w423_7,w423_8,w423_9,w423_10,w423_11,w423_12,w423_13]
private theorem cov423 : dfaShardWords suffix423 6 = bucket423 := by decide +kernel
theorem close423 (v : List Int) (hv : v ∈ dfaShardWords suffix423 6) : ClosedSkeleton12 v := by
  rw [cov423] at hv
  simp only [bucket423,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k423_0
  · exact hv.symm ▸ k423_1
  · exact hv.symm ▸ k423_2
  · exact hv.symm ▸ k423_3
  · exact hv.symm ▸ k423_4
  · exact hv.symm ▸ k423_5
  · exact hv.symm ▸ k423_6
  · exact hv.symm ▸ k423_7
  · exact hv.symm ▸ k423_8
  · exact hv.symm ▸ k423_9
  · exact hv.symm ▸ k423_10
  · exact hv.symm ▸ k423_11
  · exact hv.symm ▸ k423_12
  · exact hv.symm ▸ k423_13
#print axioms close423
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix424 : List Int := [-6,-1,6,-1,6,1]
private def w424_0 : List Int := [6,1,-6,-1,-1,-1,-6,-1,6,-1,6,1]
private theorem k424_0 : ClosedSkeleton12 w424_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_1 : List Int := [6,6,1,-6,-1,-1,-6,-1,6,-1,6,1]
private theorem k424_1 : ClosedSkeleton12 w424_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w424_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_1 28 (by decide +kernel))
private def w424_2 : List Int := [1,1,6,-1,-6,-1,-6,-1,6,-1,6,1]
private theorem k424_2 : ClosedSkeleton12 w424_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_3 : List Int := [1,6,-1,-6,-6,-1,-6,-1,6,-1,6,1]
private theorem k424_3 : ClosedSkeleton12 w424_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_4 : List Int := [-1,-1,6,-1,6,-1,-6,-1,6,-1,6,1]
private theorem k424_4 : ClosedSkeleton12 w424_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_4 28 (by decide +kernel))
private def w424_5 : List Int := [-1,6,-1,6,6,-1,-6,-1,6,-1,6,1]
private theorem k424_5 : ClosedSkeleton12 w424_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_6 : List Int := [6,1,-6,1,1,1,-6,-1,6,-1,6,1]
private theorem k424_6 : ClosedSkeleton12 w424_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_7 : List Int := [1,1,-6,-1,-6,1,-6,-1,6,-1,6,1]
private theorem k424_7 : ClosedSkeleton12 w424_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_8 : List Int := [-1,-6,-1,6,6,1,-6,-1,6,-1,6,1]
private theorem k424_8 : ClosedSkeleton12 w424_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w424_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_8 28 (by decide +kernel))
private def w424_9 : List Int := [6,1,1,-6,-1,-6,-6,-1,6,-1,6,1]
private theorem k424_9 : ClosedSkeleton12 w424_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_10 : List Int := [6,1,1,6,-1,-6,-6,-1,6,-1,6,1]
private theorem k424_10 : ClosedSkeleton12 w424_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_11 : List Int := [6,6,6,6,1,-6,-6,-1,6,-1,6,1]
private theorem k424_11 : ClosedSkeleton12 w424_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w424_12 : List Int := [1,6,-1,-1,-6,-6,-6,-1,6,-1,6,1]
private theorem k424_12 : ClosedSkeleton12 w424_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w424_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w424_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w424_12 28 (by decide +kernel))
def bucket424 : List (List Int) := [w424_0,w424_1,w424_2,w424_3,w424_4,w424_5,w424_6,w424_7,w424_8,w424_9,w424_10,w424_11,w424_12]
private theorem cov424 : dfaShardWords suffix424 6 = bucket424 := by decide +kernel
theorem close424 (v : List Int) (hv : v ∈ dfaShardWords suffix424 6) : ClosedSkeleton12 v := by
  rw [cov424] at hv
  simp only [bucket424,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k424_0
  · exact hv.symm ▸ k424_1
  · exact hv.symm ▸ k424_2
  · exact hv.symm ▸ k424_3
  · exact hv.symm ▸ k424_4
  · exact hv.symm ▸ k424_5
  · exact hv.symm ▸ k424_6
  · exact hv.symm ▸ k424_7
  · exact hv.symm ▸ k424_8
  · exact hv.symm ▸ k424_9
  · exact hv.symm ▸ k424_10
  · exact hv.symm ▸ k424_11
  · exact hv.symm ▸ k424_12
#print axioms close424
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix425 : List Int := [6,-1,6,-1,6,1]
private def w425_0 : List Int := [-1,-1,-1,6,-1,-1,6,-1,6,-1,6,1]
private theorem k425_0 : ClosedSkeleton12 w425_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_1 : List Int := [1,1,1,6,-1,-1,6,-1,6,-1,6,1]
private theorem k425_1 : ClosedSkeleton12 w425_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_2 : List Int := [6,-1,-6,-6,-6,-1,6,-1,6,-1,6,1]
private theorem k425_2 : ClosedSkeleton12 w425_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_3 : List Int := [6,-1,6,6,6,-1,6,-1,6,-1,6,1]
private theorem k425_3 : ClosedSkeleton12 w425_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_4 : List Int := [-6,-6,-1,-6,1,1,6,-1,6,-1,6,1]
private theorem k425_4 : ClosedSkeleton12 w425_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_5 : List Int := [-6,-6,-1,6,1,1,6,-1,6,-1,6,1]
private theorem k425_5 : ClosedSkeleton12 w425_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_6 : List Int := [-6,-1,-1,-1,-6,1,6,-1,6,-1,6,1]
private theorem k425_6 : ClosedSkeleton12 w425_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w425_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_6 28 (by decide +kernel))
private def w425_7 : List Int := [-6,1,1,1,-6,1,6,-1,6,-1,6,1]
private theorem k425_7 : ClosedSkeleton12 w425_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_8 : List Int := [1,1,-6,1,-6,1,6,-1,6,-1,6,1]
private theorem k425_8 : ClosedSkeleton12 w425_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_9 : List Int := [-1,-6,1,6,6,1,6,-1,6,-1,6,1]
private theorem k425_9 : ClosedSkeleton12 w425_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w425_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w425_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w425_9 28 (by decide +kernel))
private def w425_10 : List Int := [-6,-1,-1,-6,1,6,6,-1,6,-1,6,1]
private theorem k425_10 : ClosedSkeleton12 w425_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_11 : List Int := [1,6,-1,-1,6,6,6,-1,6,-1,6,1]
private theorem k425_11 : ClosedSkeleton12 w425_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w425_12 : List Int := [-6,-6,1,6,6,6,6,-1,6,-1,6,1]
private theorem k425_12 : ClosedSkeleton12 w425_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket425 : List (List Int) := [w425_0,w425_1,w425_2,w425_3,w425_4,w425_5,w425_6,w425_7,w425_8,w425_9,w425_10,w425_11,w425_12]
private theorem cov425 : dfaShardWords suffix425 6 = bucket425 := by decide +kernel
theorem close425 (v : List Int) (hv : v ∈ dfaShardWords suffix425 6) : ClosedSkeleton12 v := by
  rw [cov425] at hv
  simp only [bucket425,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k425_0
  · exact hv.symm ▸ k425_1
  · exact hv.symm ▸ k425_2
  · exact hv.symm ▸ k425_3
  · exact hv.symm ▸ k425_4
  · exact hv.symm ▸ k425_5
  · exact hv.symm ▸ k425_6
  · exact hv.symm ▸ k425_7
  · exact hv.symm ▸ k425_8
  · exact hv.symm ▸ k425_9
  · exact hv.symm ▸ k425_10
  · exact hv.symm ▸ k425_11
  · exact hv.symm ▸ k425_12
#print axioms close425
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix426 : List Int := [1,1,6,-1,6,1]
private def w426_0 : List Int := [1,-6,-1,-1,-6,1,1,1,6,-1,6,1]
private theorem k426_0 : ClosedSkeleton12 w426_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_1 : List Int := [1,-6,1,1,-6,1,1,1,6,-1,6,1]
private theorem k426_1 : ClosedSkeleton12 w426_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_2 : List Int := [-6,-1,6,-1,6,1,1,1,6,-1,6,1]
private theorem k426_2 : ClosedSkeleton12 w426_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_3 : List Int := [1,6,6,6,6,1,1,1,6,-1,6,1]
private theorem k426_3 : ClosedSkeleton12 w426_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_3 28 (by decide +kernel))
private def w426_4 : List Int := [-1,6,-1,-6,-1,-6,1,1,6,-1,6,1]
private theorem k426_4 : ClosedSkeleton12 w426_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_5 : List Int := [1,6,-1,6,-1,-6,1,1,6,-1,6,1]
private theorem k426_5 : ClosedSkeleton12 w426_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_6 : List Int := [-1,-6,-1,-6,1,-6,1,1,6,-1,6,1]
private theorem k426_6 : ClosedSkeleton12 w426_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_7 : List Int := [-6,1,6,6,1,-6,1,1,6,-1,6,1]
private theorem k426_7 : ClosedSkeleton12 w426_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w426_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_7 28 (by decide +kernel))
private def w426_8 : List Int := [-6,-6,-1,-1,-6,-6,1,1,6,-1,6,1]
private theorem k426_8 : ClosedSkeleton12 w426_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_9 : List Int := [6,-1,-6,-6,-1,6,1,1,6,-1,6,1]
private theorem k426_9 : ClosedSkeleton12 w426_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_10 : List Int := [6,-1,6,6,-1,6,1,1,6,-1,6,1]
private theorem k426_10 : ClosedSkeleton12 w426_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w426_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w426_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w426_10 28 (by decide +kernel))
private def w426_11 : List Int := [6,1,1,1,1,6,1,1,6,-1,6,1]
private theorem k426_11 : ClosedSkeleton12 w426_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w426_12 : List Int := [-1,-6,1,-6,1,6,1,1,6,-1,6,1]
private theorem k426_12 : ClosedSkeleton12 w426_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket426 : List (List Int) := [w426_0,w426_1,w426_2,w426_3,w426_4,w426_5,w426_6,w426_7,w426_8,w426_9,w426_10,w426_11,w426_12]
private theorem cov426 : dfaShardWords suffix426 6 = bucket426 := by decide +kernel
theorem close426 (v : List Int) (hv : v ∈ dfaShardWords suffix426 6) : ClosedSkeleton12 v := by
  rw [cov426] at hv
  simp only [bucket426,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k426_0
  · exact hv.symm ▸ k426_1
  · exact hv.symm ▸ k426_2
  · exact hv.symm ▸ k426_3
  · exact hv.symm ▸ k426_4
  · exact hv.symm ▸ k426_5
  · exact hv.symm ▸ k426_6
  · exact hv.symm ▸ k426_7
  · exact hv.symm ▸ k426_8
  · exact hv.symm ▸ k426_9
  · exact hv.symm ▸ k426_10
  · exact hv.symm ▸ k426_11
  · exact hv.symm ▸ k426_12
#print axioms close426
end AK3.Cost13.Batch
