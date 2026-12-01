import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix583 : List Int := [1,-6,-6,1,1,-6]
private def w583_0 : List Int := [-1,-6,-6,1,1,1,1,-6,-6,1,1,-6]
private theorem k583_0 : ClosedSkeleton12 w583_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_1 : List Int := [1,6,1,1,-6,1,1,-6,-6,1,1,-6]
private theorem k583_1 : ClosedSkeleton12 w583_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w583_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_1 28 (by decide +kernel))
private def w583_2 : List Int := [6,1,6,1,-6,1,1,-6,-6,1,1,-6]
private theorem k583_2 : ClosedSkeleton12 w583_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_3 : List Int := [-6,1,-6,-1,6,1,1,-6,-6,1,1,-6]
private theorem k583_3 : ClosedSkeleton12 w583_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_4 : List Int := [6,1,-6,1,6,1,1,-6,-6,1,1,-6]
private theorem k583_4 : ClosedSkeleton12 w583_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_5 : List Int := [-6,-1,-1,-1,-1,-6,1,-6,-6,1,1,-6]
private theorem k583_5 : ClosedSkeleton12 w583_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_5 28 (by decide +kernel))
private def w583_6 : List Int := [-1,-1,-1,-1,-6,-6,1,-6,-6,1,1,-6]
private theorem k583_6 : ClosedSkeleton12 w583_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_7 : List Int := [-1,-6,1,6,-1,6,1,-6,-6,1,1,-6]
private theorem k583_7 : ClosedSkeleton12 w583_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w583_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_7 28 (by decide +kernel))
private def w583_8 : List Int := [-6,-6,-6,1,1,6,1,-6,-6,1,1,-6]
private theorem k583_8 : ClosedSkeleton12 w583_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w583_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w583_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w583_8 28 (by decide +kernel))
private def w583_9 : List Int := [6,6,6,1,1,6,1,-6,-6,1,1,-6]
private theorem k583_9 : ClosedSkeleton12 w583_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_10 : List Int := [1,-6,-1,6,1,6,1,-6,-6,1,1,-6]
private theorem k583_10 : ClosedSkeleton12 w583_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_11 : List Int := [1,-6,1,6,1,6,1,-6,-6,1,1,-6]
private theorem k583_11 : ClosedSkeleton12 w583_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_12 : List Int := [6,6,1,1,6,6,1,-6,-6,1,1,-6]
private theorem k583_12 : ClosedSkeleton12 w583_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w583_13 : List Int := [1,1,6,6,6,6,1,-6,-6,1,1,-6]
private theorem k583_13 : ClosedSkeleton12 w583_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket583 : List (List Int) := [w583_0,w583_1,w583_2,w583_3,w583_4,w583_5,w583_6,w583_7,w583_8,w583_9,w583_10,w583_11,w583_12,w583_13]
private theorem cov583 : dfaShardWords suffix583 6 = bucket583 := by decide +kernel
theorem close583 (v : List Int) (hv : v ∈ dfaShardWords suffix583 6) : ClosedSkeleton12 v := by
  rw [cov583] at hv
  simp only [bucket583,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k583_0
  · exact hv.symm ▸ k583_1
  · exact hv.symm ▸ k583_2
  · exact hv.symm ▸ k583_3
  · exact hv.symm ▸ k583_4
  · exact hv.symm ▸ k583_5
  · exact hv.symm ▸ k583_6
  · exact hv.symm ▸ k583_7
  · exact hv.symm ▸ k583_8
  · exact hv.symm ▸ k583_9
  · exact hv.symm ▸ k583_10
  · exact hv.symm ▸ k583_11
  · exact hv.symm ▸ k583_12
  · exact hv.symm ▸ k583_13
#print axioms close583
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix584 : List Int := [-6,-6,-6,1,1,-6]
private def w584_0 : List Int := [6,6,-1,-6,-1,-1,-6,-6,-6,1,1,-6]
private theorem k584_0 : ClosedSkeleton12 w584_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-6,-6,1,1,-6]
private theorem k584_1 : ClosedSkeleton12 w584_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_1 28 (by decide +kernel))
private def w584_2 : List Int := [1,6,-1,6,6,-1,-6,-6,-6,1,1,-6]
private theorem k584_2 : ClosedSkeleton12 w584_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_2 28 (by decide +kernel))
private def w584_3 : List Int := [-1,6,1,1,1,1,-6,-6,-6,1,1,-6]
private theorem k584_3 : ClosedSkeleton12 w584_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w584_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w584_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w584_3 28 (by decide +kernel))
private def w584_4 : List Int := [-6,-6,-6,-1,6,1,-6,-6,-6,1,1,-6]
private theorem k584_4 : ClosedSkeleton12 w584_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_5 : List Int := [6,6,6,-1,6,1,-6,-6,-6,1,1,-6]
private theorem k584_5 : ClosedSkeleton12 w584_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-6,-6,1,1,-6]
private theorem k584_6 : ClosedSkeleton12 w584_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_7 : List Int := [-6,1,1,-6,1,-6,-6,-6,-6,1,1,-6]
private theorem k584_7 : ClosedSkeleton12 w584_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_8 : List Int := [1,1,-6,-6,1,-6,-6,-6,-6,1,1,-6]
private theorem k584_8 : ClosedSkeleton12 w584_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-6,-6,1,1,-6]
private theorem k584_9 : ClosedSkeleton12 w584_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w584_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-6,-6,1,1,-6]
private theorem k584_10 : ClosedSkeleton12 w584_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket584 : List (List Int) := [w584_0,w584_1,w584_2,w584_3,w584_4,w584_5,w584_6,w584_7,w584_8,w584_9,w584_10]
private theorem cov584 : dfaShardWords suffix584 6 = bucket584 := by decide +kernel
theorem close584 (v : List Int) (hv : v ∈ dfaShardWords suffix584 6) : ClosedSkeleton12 v := by
  rw [cov584] at hv
  simp only [bucket584,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k584_0
  · exact hv.symm ▸ k584_1
  · exact hv.symm ▸ k584_2
  · exact hv.symm ▸ k584_3
  · exact hv.symm ▸ k584_4
  · exact hv.symm ▸ k584_5
  · exact hv.symm ▸ k584_6
  · exact hv.symm ▸ k584_7
  · exact hv.symm ▸ k584_8
  · exact hv.symm ▸ k584_9
  · exact hv.symm ▸ k584_10
#print axioms close584
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix585 : List Int := [-1,-1,6,1,1,-6]
private def w585_0 : List Int := [-6,-1,-6,-1,-1,-1,-1,-1,6,1,1,-6]
private theorem k585_0 : ClosedSkeleton12 w585_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_1 : List Int := [1,1,6,1,-6,-1,-1,-1,6,1,1,-6]
private theorem k585_1 : ClosedSkeleton12 w585_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w585_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w585_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w585_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w585_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w585_1 28 (by decide +kernel))
private def w585_2 : List Int := [-1,6,1,-6,-6,-1,-1,-1,6,1,1,-6]
private theorem k585_2 : ClosedSkeleton12 w585_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_3 : List Int := [1,1,6,1,6,-1,-1,-1,6,1,1,-6]
private theorem k585_3 : ClosedSkeleton12 w585_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_4 : List Int := [-1,6,1,6,6,-1,-1,-1,6,1,1,-6]
private theorem k585_4 : ClosedSkeleton12 w585_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_5 : List Int := [-6,-6,-6,-6,-1,-6,-1,-1,6,1,1,-6]
private theorem k585_5 : ClosedSkeleton12 w585_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_6 : List Int := [-1,-6,-6,-6,-6,-6,-1,-1,6,1,1,-6]
private theorem k585_6 : ClosedSkeleton12 w585_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w585_7 : List Int := [1,1,1,1,1,6,-1,-1,6,1,1,-6]
private theorem k585_7 : ClosedSkeleton12 w585_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket585 : List (List Int) := [w585_0,w585_1,w585_2,w585_3,w585_4,w585_5,w585_6,w585_7]
private theorem cov585 : dfaShardWords suffix585 6 = bucket585 := by decide +kernel
theorem close585 (v : List Int) (hv : v ∈ dfaShardWords suffix585 6) : ClosedSkeleton12 v := by
  rw [cov585] at hv
  simp only [bucket585,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k585_0
  · exact hv.symm ▸ k585_1
  · exact hv.symm ▸ k585_2
  · exact hv.symm ▸ k585_3
  · exact hv.symm ▸ k585_4
  · exact hv.symm ▸ k585_5
  · exact hv.symm ▸ k585_6
  · exact hv.symm ▸ k585_7
#print axioms close585
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix586 : List Int := [-6,-1,6,1,1,-6]
private def w586_0 : List Int := [6,1,-6,-6,-1,-1,-6,-1,6,1,1,-6]
private theorem k586_0 : ClosedSkeleton12 w586_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_0 28 (by decide +kernel))
private def w586_1 : List Int := [1,6,6,-1,-6,-1,-6,-1,6,1,1,-6]
private theorem k586_1 : ClosedSkeleton12 w586_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w586_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_1 28 (by decide +kernel))
private def w586_2 : List Int := [1,6,6,1,-6,-1,-6,-1,6,1,1,-6]
private theorem k586_2 : ClosedSkeleton12 w586_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_3 : List Int := [1,1,1,1,6,-1,-6,-1,6,1,1,-6]
private theorem k586_3 : ClosedSkeleton12 w586_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_3 28 (by decide +kernel))
private def w586_4 : List Int := [1,-6,-1,-6,1,1,-6,-1,6,1,1,-6]
private theorem k586_4 : ClosedSkeleton12 w586_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_5 : List Int := [1,-6,1,-6,1,1,-6,-1,6,1,1,-6]
private theorem k586_5 : ClosedSkeleton12 w586_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_6 : List Int := [6,-1,-1,-6,-6,1,-6,-1,6,1,1,-6]
private theorem k586_6 : ClosedSkeleton12 w586_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w586_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w586_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w586_6 28 (by decide +kernel))
private def w586_7 : List Int := [-6,-6,-1,-1,6,1,-6,-1,6,1,1,-6]
private theorem k586_7 : ClosedSkeleton12 w586_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_8 : List Int := [6,1,-6,-1,-1,-6,-6,-1,6,1,1,-6]
private theorem k586_8 : ClosedSkeleton12 w586_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_9 : List Int := [6,6,1,-6,-1,-6,-6,-1,6,1,1,-6]
private theorem k586_9 : ClosedSkeleton12 w586_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_10 : List Int := [-6,1,-6,1,1,-6,-6,-1,6,1,1,-6]
private theorem k586_10 : ClosedSkeleton12 w586_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_11 : List Int := [-6,-6,1,-6,1,-6,-6,-1,6,1,1,-6]
private theorem k586_11 : ClosedSkeleton12 w586_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_12 : List Int := [1,1,6,-1,-6,-6,-6,-1,6,1,1,-6]
private theorem k586_12 : ClosedSkeleton12 w586_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w586_13 : List Int := [1,6,-1,-6,-6,-6,-6,-1,6,1,1,-6]
private theorem k586_13 : ClosedSkeleton12 w586_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket586 : List (List Int) := [w586_0,w586_1,w586_2,w586_3,w586_4,w586_5,w586_6,w586_7,w586_8,w586_9,w586_10,w586_11,w586_12,w586_13]
private theorem cov586 : dfaShardWords suffix586 6 = bucket586 := by decide +kernel
theorem close586 (v : List Int) (hv : v ∈ dfaShardWords suffix586 6) : ClosedSkeleton12 v := by
  rw [cov586] at hv
  simp only [bucket586,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k586_0
  · exact hv.symm ▸ k586_1
  · exact hv.symm ▸ k586_2
  · exact hv.symm ▸ k586_3
  · exact hv.symm ▸ k586_4
  · exact hv.symm ▸ k586_5
  · exact hv.symm ▸ k586_6
  · exact hv.symm ▸ k586_7
  · exact hv.symm ▸ k586_8
  · exact hv.symm ▸ k586_9
  · exact hv.symm ▸ k586_10
  · exact hv.symm ▸ k586_11
  · exact hv.symm ▸ k586_12
  · exact hv.symm ▸ k586_13
#print axioms close586
end AK3.Cost13.Batch
